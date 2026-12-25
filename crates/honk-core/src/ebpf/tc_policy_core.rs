#![forbid(unsafe_code)]
//! Pure Safe Rust, lock-free Mealy transducer for TC interface watcher scheduling
//! and churn-only bounded exponential backoff.
//!
//! Design properties (for formal verification via `cargo anneal verify`):
//! - Deterministic total function `TcPolicyState::step(self, TcPolicyInput) -> (Self, TcPolicyOutput)`.
//! - Zero I/O, zero locks, zero heap allocation, zero panics/unwraps/expects.
//! - Finite fast-retry budget (`K_MAX = 5`) with backoff ladder `10ms -> 50ms -> 200ms -> 1s`,
//!   falling back to `60s` steady reconcile once saturated.
//! - `LinkLifecycle::Absent` is strictly quiescent (`0` fast retries).
//! - `NetlinkLinkEvent` (`RTM_NEWLINK` / `RTM_DELLINK` / overrun) always schedules
//!   `BatchOrder::ReconcileFirstThenUpdateNetworkState`, and `pending_network_changed`
//!   is monotonically preserved until explicitly delivered (`NotificationSent`) or closed.

/// Maximum number of fast backoff retries allowed during a single churn burst.
pub const K_MAX: u8 = 5;

/// Steady-state periodic reconcile interval in milliseconds (60 seconds).
pub const STEADY_RECONCILE_MS: u64 = 60_000;

/// Scalar backoff ladder rungs in milliseconds (`10ms -> 50ms -> 200ms -> 1s`),
/// avoiding redundant array-indexing bounds checks in MIR (Representation Shift).
pub const BACKOFF_RUNG_0_MS: u64 = 10;
pub const BACKOFF_RUNG_1_MS: u64 = 50;
pub const BACKOFF_RUNG_2_MS: u64 = 200;
pub const BACKOFF_RUNG_3_MS: u64 = 1_000;

/// Bounded exponential backoff ladder in milliseconds: `10ms -> 50ms -> 200ms -> 1s`.
pub const BACKOFF_LADDER_MS: [u64; 4] = [
    BACKOFF_RUNG_0_MS,
    BACKOFF_RUNG_1_MS,
    BACKOFF_RUNG_2_MS,
    BACKOFF_RUNG_3_MS,
];

/// Lifecycle state of the watched TC interfaces as observed by the last reconcile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LinkLifecycle {
    /// Interface is absent; watcher must remain quiescent (zero fast retries).
    Absent,
    /// Interface is present and converged.
    Present,
    /// Topology changed mid-apply (churn burst in progress).
    Churning,
}

/// Execution order for a watcher batch triggered by an event.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BatchOrder {
    /// No reconcile batch should be executed for this transition.
    NoBatch,
    /// Reconcile TCX bindings BEFORE refreshing `NetworkState` so `RTM_NEWLINK`
    /// attaches hooks immediately without dropping `ControlCommand::NetworkChanged`.
    ReconcileFirstThenUpdateNetworkState,
    /// Refresh `NetworkState` then reconcile TCX bindings.
    UpdateNetworkStateThenReconcile,
    /// Reconcile TCX bindings only (e.g., delayed sysctl follow-up).
    ReconcileOnly,
}

/// Next retry / wakeup schedule emitted by the transducer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetrySchedule {
    /// No fast retry scheduled (quiescent; rely on netlink events or steady ticker).
    Quiescent,
    /// Schedule a churn-only fast retry after the given delay in milliseconds.
    FastBackoffMs(u64),
    /// Fast retry budget exhausted (`K_MAX` reached); fall back to steady reconcile.
    SteadyReconcileMs(u64),
}

/// Input alphabet of the TC watcher Mealy transducer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TcPolicyInput {
    /// Netlink link event (`RTM_NEWLINK` / `RTM_DELLINK`) or socket overrun.
    NetlinkLinkEvent { verify: bool },
    /// Netlink address/route event without a link event.
    NetlinkNonLinkEvent,
    /// Periodic 60-second steady reconcile tick.
    SteadyTick,
    /// Scheduled fast-backoff retry timer fired.
    FastRetryDue,
    /// Late-device sysctl follow-up timer fired.
    SysctlDue,
    /// Outcome reported after a reconcile pass completes.
    ReconcileOutcome {
        link_state: LinkLifecycle,
        topology_churn: bool,
        bindings_changed: bool,
        failed: bool,
    },
    /// Result of refreshing userspace `NetworkState`.
    NetworkStateObserved { changed: bool },
    /// `ControlCommand::NetworkChanged` was delivered to the control plane.
    NotificationSent,
    /// Control-plane command channel closed.
    ControlPlaneClosed,
}

/// Output alphabet of the TC watcher Mealy transducer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TcPolicyOutput {
    /// Which batch order (if any) the async shell must execute.
    pub batch_order: BatchOrder,
    /// Whether the reconcile pass must re-verify retained TCX links.
    pub verify: bool,
    /// Retry schedule to arm after this transition.
    pub retry_schedule: RetrySchedule,
    /// Whether the async shell should attempt to send `ControlCommand::NetworkChanged`.
    pub should_notify: bool,
}

/// State of the deterministic TC watcher Mealy transducer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TcPolicyState {
    pub link_state: LinkLifecycle,
    pub fast_retries_used: u8,
    pub pending_network_changed: bool,
}

/// Pure lookup of the backoff delay for retry index `retry_index` (`0..K_MAX`).
/// Saturates at the final ladder rung (`1_000ms`) for indices within `0..K_MAX`,
/// and returns `STEADY_RECONCILE_MS` once `retry_index >= K_MAX`.
pub const fn backoff_delay_ms(retry_index: u8) -> u64 {
    if retry_index >= K_MAX {
        return STEADY_RECONCILE_MS;
    }
    match retry_index {
        0 => BACKOFF_RUNG_0_MS,
        1 => BACKOFF_RUNG_1_MS,
        2 => BACKOFF_RUNG_2_MS,
        _ => BACKOFF_RUNG_3_MS,
    }
}

impl TcPolicyState {
    /// Initial transducer state at watcher startup.
    /// Starts with `pending_network_changed = true` so startup state is always published.
    pub const fn initial() -> Self {
        Self {
            link_state: LinkLifecycle::Absent,
            fast_retries_used: 0,
            pending_network_changed: true,
        }
    }

    /// Deterministic Mealy transition `(state, input) -> (next_state, output)`.
    pub const fn step(self, input: TcPolicyInput) -> (Self, TcPolicyOutput) {
        let clamped_retries = if self.fast_retries_used > K_MAX {
            K_MAX
        } else {
            self.fast_retries_used
        };

        match input {
            TcPolicyInput::NetlinkLinkEvent { verify } => {
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: self.pending_network_changed,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::ReconcileFirstThenUpdateNetworkState,
                    verify,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: next.pending_network_changed,
                };
                (next, out)
            }
            TcPolicyInput::NetlinkNonLinkEvent => {
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: self.pending_network_changed,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::UpdateNetworkStateThenReconcile,
                    verify: false,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: next.pending_network_changed,
                };
                (next, out)
            }
            TcPolicyInput::SteadyTick => {
                // Steady tick resets the churn burst retry budget so a future burst
                // starts fresh from 10ms.
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: 0,
                    pending_network_changed: self.pending_network_changed,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::ReconcileFirstThenUpdateNetworkState,
                    verify: true,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: next.pending_network_changed,
                };
                (next, out)
            }
            TcPolicyInput::FastRetryDue => {
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: self.pending_network_changed,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::ReconcileFirstThenUpdateNetworkState,
                    verify: true,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: next.pending_network_changed,
                };
                (next, out)
            }
            TcPolicyInput::SysctlDue => {
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: self.pending_network_changed,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::ReconcileOnly,
                    verify: false,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: next.pending_network_changed,
                };
                (next, out)
            }
            TcPolicyInput::ReconcileOutcome {
                link_state,
                topology_churn,
                bindings_changed,
                failed,
            } => {
                let pending = self.pending_network_changed || bindings_changed || failed;
                match link_state {
                    LinkLifecycle::Absent => {
                        // Absent interfaces are strictly quiescent: 0 fast retries.
                        let next = Self {
                            link_state: LinkLifecycle::Absent,
                            fast_retries_used: 0,
                            pending_network_changed: pending,
                        };
                        let out = TcPolicyOutput {
                            batch_order: BatchOrder::NoBatch,
                            verify: false,
                            retry_schedule: RetrySchedule::Quiescent,
                            should_notify: pending,
                        };
                        (next, out)
                    }
                    LinkLifecycle::Present => {
                        if topology_churn {
                            if clamped_retries < K_MAX {
                                let delay = backoff_delay_ms(clamped_retries);
                                let next_retries = clamped_retries.saturating_add(1);
                                let next = Self {
                                    link_state: LinkLifecycle::Churning,
                                    fast_retries_used: next_retries,
                                    pending_network_changed: pending,
                                };
                                let out = TcPolicyOutput {
                                    batch_order: BatchOrder::NoBatch,
                                    verify: false,
                                    retry_schedule: RetrySchedule::FastBackoffMs(delay),
                                    should_notify: pending,
                                };
                                (next, out)
                            } else {
                                let next = Self {
                                    link_state: LinkLifecycle::Churning,
                                    fast_retries_used: K_MAX,
                                    pending_network_changed: pending,
                                };
                                let out = TcPolicyOutput {
                                    batch_order: BatchOrder::NoBatch,
                                    verify: false,
                                    retry_schedule: RetrySchedule::SteadyReconcileMs(
                                        STEADY_RECONCILE_MS,
                                    ),
                                    should_notify: pending,
                                };
                                (next, out)
                            }
                        } else {
                            let next = Self {
                                link_state: LinkLifecycle::Present,
                                fast_retries_used: 0,
                                pending_network_changed: pending,
                            };
                            let out = TcPolicyOutput {
                                batch_order: BatchOrder::NoBatch,
                                verify: false,
                                retry_schedule: RetrySchedule::Quiescent,
                                should_notify: pending,
                            };
                            (next, out)
                        }
                    }
                    LinkLifecycle::Churning => {
                        if topology_churn {
                            if clamped_retries < K_MAX {
                                let delay = backoff_delay_ms(clamped_retries);
                                let next_retries = clamped_retries.saturating_add(1);
                                let next = Self {
                                    link_state: LinkLifecycle::Churning,
                                    fast_retries_used: next_retries,
                                    pending_network_changed: pending,
                                };
                                let out = TcPolicyOutput {
                                    batch_order: BatchOrder::NoBatch,
                                    verify: false,
                                    retry_schedule: RetrySchedule::FastBackoffMs(delay),
                                    should_notify: pending,
                                };
                                (next, out)
                            } else {
                                let next = Self {
                                    link_state: LinkLifecycle::Churning,
                                    fast_retries_used: K_MAX,
                                    pending_network_changed: pending,
                                };
                                let out = TcPolicyOutput {
                                    batch_order: BatchOrder::NoBatch,
                                    verify: false,
                                    retry_schedule: RetrySchedule::SteadyReconcileMs(
                                        STEADY_RECONCILE_MS,
                                    ),
                                    should_notify: pending,
                                };
                                (next, out)
                            }
                        } else {
                            let next = Self {
                                link_state: LinkLifecycle::Present,
                                fast_retries_used: 0,
                                pending_network_changed: pending,
                            };
                            let out = TcPolicyOutput {
                                batch_order: BatchOrder::NoBatch,
                                verify: false,
                                retry_schedule: RetrySchedule::Quiescent,
                                should_notify: pending,
                            };
                            (next, out)
                        }
                    }
                }
            }
            TcPolicyInput::NetworkStateObserved { changed } => {
                let pending = self.pending_network_changed || changed;
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: pending,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::NoBatch,
                    verify: false,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: pending,
                };
                (next, out)
            }
            TcPolicyInput::NotificationSent | TcPolicyInput::ControlPlaneClosed => {
                let next = Self {
                    link_state: self.link_state,
                    fast_retries_used: clamped_retries,
                    pending_network_changed: false,
                };
                let out = TcPolicyOutput {
                    batch_order: BatchOrder::NoBatch,
                    verify: false,
                    retry_schedule: RetrySchedule::Quiescent,
                    should_notify: false,
                };
                (next, out)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flap_burst_follows_bounded_exponential_backoff_and_saturates_at_k_max() {
        let mut state = TcPolicyState::initial();
        let (next, out) = state.step(TcPolicyInput::NotificationSent);
        state = next;
        assert!(!out.should_notify);

        let expected_delays = [
            RetrySchedule::FastBackoffMs(10),
            RetrySchedule::FastBackoffMs(50),
            RetrySchedule::FastBackoffMs(200),
            RetrySchedule::FastBackoffMs(1_000),
            RetrySchedule::FastBackoffMs(1_000),
        ];

        for (idx, expected) in expected_delays.iter().enumerate() {
            let (next, out) = state.step(TcPolicyInput::ReconcileOutcome {
                link_state: LinkLifecycle::Churning,
                topology_churn: true,
                bindings_changed: false,
                failed: false,
            });
            assert_eq!(out.retry_schedule, *expected, "step {idx}");
            assert_eq!(next.fast_retries_used, (idx as u8) + 1);
            assert_eq!(next.link_state, LinkLifecycle::Churning);
            state = next;
        }

        // Past K_MAX: strictly saturated at 60s steady reconcile, retry counter stays capped.
        for _ in 0..3 {
            let (next, out) = state.step(TcPolicyInput::ReconcileOutcome {
                link_state: LinkLifecycle::Churning,
                topology_churn: true,
                bindings_changed: false,
                failed: false,
            });
            assert_eq!(
                out.retry_schedule,
                RetrySchedule::SteadyReconcileMs(STEADY_RECONCILE_MS)
            );
            assert_eq!(next.fast_retries_used, K_MAX);
            state = next;
        }

        // Steady tick resets the burst budget.
        let (next, out) = state.step(TcPolicyInput::SteadyTick);
        assert_eq!(next.fast_retries_used, 0);
        assert_eq!(
            out.batch_order,
            BatchOrder::ReconcileFirstThenUpdateNetworkState
        );
        assert!(out.verify);
    }

    #[test]
    fn absent_state_is_strictly_quiescent_with_zero_fast_retries() {
        let mut state = TcPolicyState {
            link_state: LinkLifecycle::Churning,
            fast_retries_used: 3,
            pending_network_changed: false,
        };

        for topology_churn in [false, true] {
            for failed in [false, true] {
                let (next, out) = state.step(TcPolicyInput::ReconcileOutcome {
                    link_state: LinkLifecycle::Absent,
                    topology_churn,
                    bindings_changed: false,
                    failed,
                });
                assert_eq!(next.link_state, LinkLifecycle::Absent);
                assert_eq!(next.fast_retries_used, 0);
                assert_eq!(out.retry_schedule, RetrySchedule::Quiescent);
                assert_eq!(out.should_notify, failed);
                state = TcPolicyState {
                    link_state: LinkLifecycle::Churning,
                    fast_retries_used: 3,
                    pending_network_changed: false,
                };
            }
        }
    }

    #[test]
    fn rtm_newlink_reconciles_first_and_never_drops_network_changed() {
        let state = TcPolicyState {
            link_state: LinkLifecycle::Present,
            fast_retries_used: 0,
            pending_network_changed: false,
        };

        // 1. RTM_NEWLINK schedules ReconcileFirst BEFORE UpdateNetworkState.
        let (state, out) = state.step(TcPolicyInput::NetlinkLinkEvent { verify: true });
        assert_eq!(
            out.batch_order,
            BatchOrder::ReconcileFirstThenUpdateNetworkState
        );
        assert!(out.verify);

        // 2. Reconcile succeeds without binding changes, then network state changes:
        //    NetworkChanged MUST be preserved.
        let (state, out) = state.step(TcPolicyInput::ReconcileOutcome {
            link_state: LinkLifecycle::Present,
            topology_churn: false,
            bindings_changed: false,
            failed: false,
        });
        assert!(!out.should_notify);
        let (state, out) = state.step(TcPolicyInput::NetworkStateObserved { changed: true });
        assert!(state.pending_network_changed);
        assert!(out.should_notify);

        // 3. Subsequent no-op outcomes never drop pending_network_changed.
        let (state, out) = state.step(TcPolicyInput::ReconcileOutcome {
            link_state: LinkLifecycle::Present,
            topology_churn: false,
            bindings_changed: false,
            failed: false,
        });
        assert!(state.pending_network_changed);
        assert!(out.should_notify);

        let (state, out) = state.step(TcPolicyInput::NetworkStateObserved { changed: false });
        assert!(state.pending_network_changed);
        assert!(out.should_notify);

        // 4. Only explicit NotificationSent clears pending_network_changed.
        let (state, out) = state.step(TcPolicyInput::NotificationSent);
        assert!(!state.pending_network_changed);
        assert!(!out.should_notify);
    }

    #[test]
    fn convergence_resets_backoff_and_clamps_out_of_range_retry_counter() {
        let saturated = TcPolicyState {
            link_state: LinkLifecycle::Churning,
            fast_retries_used: u8::MAX,
            pending_network_changed: false,
        };
        let (still_churning, out) = saturated.step(TcPolicyInput::ReconcileOutcome {
            link_state: LinkLifecycle::Churning,
            topology_churn: true,
            bindings_changed: false,
            failed: false,
        });
        assert_eq!(still_churning.fast_retries_used, K_MAX);
        assert_eq!(
            out.retry_schedule,
            RetrySchedule::SteadyReconcileMs(STEADY_RECONCILE_MS)
        );

        let (converged, out) = still_churning.step(TcPolicyInput::ReconcileOutcome {
            link_state: LinkLifecycle::Present,
            topology_churn: false,
            bindings_changed: true,
            failed: false,
        });
        assert_eq!(converged.link_state, LinkLifecycle::Present);
        assert_eq!(converged.fast_retries_used, 0);
        assert_eq!(out.retry_schedule, RetrySchedule::Quiescent);
        assert!(converged.pending_network_changed);
        assert!(out.should_notify);
    }
}
