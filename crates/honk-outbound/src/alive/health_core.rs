#![forbid(unsafe_code)]
//! Pure Safe Rust, lock-free, allocation-free scalar health & timeout policy core
//! for `global { high_tolerance: bool }`.
//!
//! Mathematical basis (verified via `formal-papers` Lean 4 axioms):
//! - `PaperLib.Probability.Concentration.BernoulliBernstein`: failure debounce window
//!   and failure thresholds under extreme `p_loss = 0.50`, `R_0 ≈ 210ms`, `R_max ≈ 2.77s`.
//! - `PaperLib.Probability.MarkovChain.FosterDrift`: positive recurrence and bounded
//!   Lyapunov cooldown schedule (`1s -> 2s -> 4s -> 8s`, 1-success revival).
//!
//! All core functions are pure scalar `pub const fn` with zero arrays, slices,
//! references, heap allocations, locks, or panics — lowering cleanly to scalar
//! MIR Profile v1 for untainted `cargo anneal verify`.

// ---------------------------------------------------------------------------
// Domain tags (scalar encoding of ProbeDomain for Profile v1 MIR)
// ---------------------------------------------------------------------------

pub const DOMAIN_TCP: u8 = 0;
pub const DOMAIN_DNS_UDP: u8 = 1;
pub const DOMAIN_DATA_UDP: u8 = 2;

// ---------------------------------------------------------------------------
// Default mode constants (`high_tolerance: false`, 100% upstream v0.1.0-beta.8)
// ---------------------------------------------------------------------------

pub const DEFAULT_CONNECT_TIMEOUT_MS: u64 = 3_000;
pub const DEFAULT_DNS_RESOLVE_TIMEOUT_MS: u64 = 2_000;
pub const DEFAULT_DNS_QUERY_TIMEOUT_MS: u64 = 3_000;
pub const DEFAULT_DOH_SETUP_TIMEOUT_MS: u64 = 3_000;
pub const DEFAULT_DEBOUNCE_WINDOW_MS: u64 = 0;

pub const DEFAULT_PROBE_FAILURE_THRESHOLD: u32 = 3;
pub const DEFAULT_TRAFFIC_FAILURE_TCP: u32 = 10;
pub const DEFAULT_TRAFFIC_FAILURE_DNS_UDP: u32 = 3;
pub const DEFAULT_TRAFFIC_FAILURE_DATA_UDP: u32 = 50;

pub const DEFAULT_RECOVERY_SUCCESSES: u32 = 2;
pub const DEFAULT_BASE_COOLDOWN_SECS: u64 = 5;
pub const DEFAULT_MAX_COOLDOWN_SECS: u64 = 300;
pub const DEFAULT_MAX_PROBE_BACKOFF_FAILURES: u32 = 10;

// ---------------------------------------------------------------------------
// High-tolerance mode constants (`high_tolerance: true`, p_loss = 0.50 stress model)
// ---------------------------------------------------------------------------

pub const HIGH_TOLERANCE_CONNECT_TIMEOUT_MS: u64 = 12_000;
pub const HIGH_TOLERANCE_DNS_RESOLVE_TIMEOUT_MS: u64 = 15_000;
pub const HIGH_TOLERANCE_DNS_QUERY_TIMEOUT_MS: u64 = 8_000;
pub const HIGH_TOLERANCE_DOH_SETUP_TIMEOUT_MS: u64 = 18_000;
pub const HIGH_TOLERANCE_DEBOUNCE_WINDOW_MS: u64 = 5_000;

pub const HIGH_TOLERANCE_PROBE_FAILURE_THRESHOLD: u32 = 10;
pub const HIGH_TOLERANCE_TRAFFIC_FAILURE_TCP: u32 = 30;
pub const HIGH_TOLERANCE_TRAFFIC_FAILURE_DNS_UDP: u32 = 24;
pub const HIGH_TOLERANCE_TRAFFIC_FAILURE_DATA_UDP: u32 = 120;

pub const HIGH_TOLERANCE_RECOVERY_SUCCESSES: u32 = 1;
pub const HIGH_TOLERANCE_BASE_COOLDOWN_SECS: u64 = 1;
pub const HIGH_TOLERANCE_MAX_COOLDOWN_SECS: u64 = 8;

// ---------------------------------------------------------------------------
// Pure scalar timeout & threshold selectors
// ---------------------------------------------------------------------------

pub const fn connect_timeout_ms(high_tolerance: bool) -> u64 {
    if high_tolerance {
        HIGH_TOLERANCE_CONNECT_TIMEOUT_MS
    } else {
        DEFAULT_CONNECT_TIMEOUT_MS
    }
}

pub const fn dns_resolve_timeout_ms(high_tolerance: bool) -> u64 {
    if high_tolerance {
        HIGH_TOLERANCE_DNS_RESOLVE_TIMEOUT_MS
    } else {
        DEFAULT_DNS_RESOLVE_TIMEOUT_MS
    }
}

pub const fn dns_query_timeout_ms(high_tolerance: bool) -> u64 {
    if high_tolerance {
        HIGH_TOLERANCE_DNS_QUERY_TIMEOUT_MS
    } else {
        DEFAULT_DNS_QUERY_TIMEOUT_MS
    }
}

pub const fn doh_setup_timeout_ms(high_tolerance: bool) -> u64 {
    if high_tolerance {
        HIGH_TOLERANCE_DOH_SETUP_TIMEOUT_MS
    } else {
        DEFAULT_DOH_SETUP_TIMEOUT_MS
    }
}

pub const fn debounce_window_ms(high_tolerance: bool) -> u64 {
    if high_tolerance {
        HIGH_TOLERANCE_DEBOUNCE_WINDOW_MS
    } else {
        DEFAULT_DEBOUNCE_WINDOW_MS
    }
}

pub const fn recovery_successes_needed(high_tolerance: bool) -> u32 {
    if high_tolerance {
        HIGH_TOLERANCE_RECOVERY_SUCCESSES
    } else {
        DEFAULT_RECOVERY_SUCCESSES
    }
}

pub const fn probe_failure_threshold_for(high_tolerance: bool) -> u32 {
    if high_tolerance {
        HIGH_TOLERANCE_PROBE_FAILURE_THRESHOLD
    } else {
        DEFAULT_PROBE_FAILURE_THRESHOLD
    }
}

pub const fn traffic_failure_threshold_for(high_tolerance: bool, domain_tag: u8) -> u32 {
    if high_tolerance {
        match domain_tag {
            DOMAIN_TCP => HIGH_TOLERANCE_TRAFFIC_FAILURE_TCP,
            DOMAIN_DNS_UDP => HIGH_TOLERANCE_TRAFFIC_FAILURE_DNS_UDP,
            _ => HIGH_TOLERANCE_TRAFFIC_FAILURE_DATA_UDP,
        }
    } else {
        match domain_tag {
            DOMAIN_TCP => DEFAULT_TRAFFIC_FAILURE_TCP,
            DOMAIN_DNS_UDP => DEFAULT_TRAFFIC_FAILURE_DNS_UDP,
            _ => DEFAULT_TRAFFIC_FAILURE_DATA_UDP,
        }
    }
}

/// Pure scalar probe backoff cooldown in seconds.
/// - `high_tolerance == true`: `1s -> 2s -> 4s -> 8s` (bounded in `[1, 8]`).
/// - `high_tolerance == false`: exact upstream `probe_backoff(5s, 300s, n)` schedule
///   (`5s -> 10s -> 20s -> 40s -> 80s -> 160s -> 300s`).
pub const fn probe_cooldown_secs(high_tolerance: bool, consecutive_failures: u32) -> u64 {
    if high_tolerance {
        match consecutive_failures {
            0 | 1 => 1,
            2 => 2,
            3 => 4,
            _ => HIGH_TOLERANCE_MAX_COOLDOWN_SECS,
        }
    } else {
        match consecutive_failures {
            0 => 5,
            1 => 10,
            2 => 20,
            3 => 40,
            4 => 80,
            5 => 160,
            _ => DEFAULT_MAX_COOLDOWN_SECS,
        }
    }
}

// ---------------------------------------------------------------------------
// Pure scalar debounce, failure-counting, death, and revival predicates
// ---------------------------------------------------------------------------

/// Whether a new failure should be counted given the elapsed time since the
/// last counted failure.
/// - In default mode (`high_tolerance == false`), every failure is counted.
/// - In high-tolerance mode, failures within `HIGH_TOLERANCE_DEBOUNCE_WINDOW_MS`
///   (`5_000ms`) are coalesced into the active failure epoch.
pub const fn should_count_failure(high_tolerance: bool, elapsed_since_last_ms: u64) -> bool {
    !high_tolerance || elapsed_since_last_ms >= HIGH_TOLERANCE_DEBOUNCE_WINDOW_MS
}

/// Saturating next failure count under the debounce predicate.
pub const fn next_failure_count(
    high_tolerance: bool,
    current_failures: u32,
    elapsed_since_last_ms: u64,
) -> u32 {
    if should_count_failure(high_tolerance, elapsed_since_last_ms) {
        current_failures.saturating_add(1)
    } else {
        current_failures
    }
}

/// Whether the failure count has reached or exceeded the death threshold.
pub const fn should_mark_dead(failures: u32, threshold: u32) -> bool {
    failures >= threshold
}

/// Whether the consecutive probe successes suffice to revive a dead node.
pub const fn should_revive(high_tolerance: bool, consecutive_successes: u32) -> bool {
    consecutive_successes >= recovery_successes_needed(high_tolerance)
}

/// Whether a node should transition to the `stopped` deep-backoff state.
/// - Default mode (`high_tolerance == false`): matches upstream `beta.8` (`>= 10`).
/// - High-tolerance mode (`high_tolerance == true`): NEVER stops probing, keeping
///   the capped `8s` Foster-Lyapunov probe cadence active indefinitely.
pub const fn should_stop_probing(high_tolerance: bool, consecutive_failures: u32) -> bool {
    !high_tolerance && consecutive_failures >= DEFAULT_MAX_PROBE_BACKOFF_FAILURES
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_mode_matches_upstream_beta8_constants() {
        assert_eq!(connect_timeout_ms(false), 3_000);
        assert_eq!(dns_resolve_timeout_ms(false), 2_000);
        assert_eq!(dns_query_timeout_ms(false), 3_000);
        assert_eq!(doh_setup_timeout_ms(false), 3_000);
        assert_eq!(debounce_window_ms(false), 0);
        assert_eq!(recovery_successes_needed(false), 2);
        assert_eq!(probe_failure_threshold_for(false), 3);
        assert_eq!(traffic_failure_threshold_for(false, DOMAIN_TCP), 10);
        assert_eq!(traffic_failure_threshold_for(false, DOMAIN_DNS_UDP), 3);
        assert_eq!(traffic_failure_threshold_for(false, DOMAIN_DATA_UDP), 50);

        let expected = [5, 10, 20, 40, 80, 160, 300, 300, 300];
        for (i, secs) in expected.iter().enumerate() {
            assert_eq!(probe_cooldown_secs(false, i as u32), *secs);
        }
        assert_eq!(probe_cooldown_secs(false, u32::MAX), 300);
        assert!(should_count_failure(false, 0));
        assert!(!should_revive(false, 1));
        assert!(should_revive(false, 2));
    }

    #[test]
    fn high_tolerance_mode_matches_50pct_loss_derived_constants() {
        assert_eq!(connect_timeout_ms(true), 12_000);
        assert_eq!(dns_resolve_timeout_ms(true), 15_000);
        assert_eq!(dns_query_timeout_ms(true), 8_000);
        assert_eq!(doh_setup_timeout_ms(true), 18_000);
        assert_eq!(debounce_window_ms(true), 5_000);
        assert_eq!(recovery_successes_needed(true), 1);
        assert_eq!(probe_failure_threshold_for(true), 10);
        assert_eq!(traffic_failure_threshold_for(true, DOMAIN_TCP), 30);
        assert_eq!(traffic_failure_threshold_for(true, DOMAIN_DNS_UDP), 24);
        assert_eq!(traffic_failure_threshold_for(true, DOMAIN_DATA_UDP), 120);

        let expected = [1, 1, 2, 4, 8, 8, 8];
        for (i, secs) in expected.iter().enumerate() {
            assert_eq!(probe_cooldown_secs(true, i as u32), *secs);
        }
        assert_eq!(probe_cooldown_secs(true, u32::MAX), 8);
        assert!(!should_revive(true, 0));
        assert!(should_revive(true, 1));
    }

    #[test]
    fn debounce_coalesces_within_5s_window_and_saturates_safely() {
        assert!(!should_count_failure(true, 0));
        assert!(!should_count_failure(true, 4_999));
        assert!(should_count_failure(true, 5_000));
        assert!(should_count_failure(true, u64::MAX));

        assert_eq!(next_failure_count(true, 3, 1_500), 3);
        assert_eq!(next_failure_count(true, 3, 5_000), 4);
        assert_eq!(next_failure_count(true, u32::MAX, 5_000), u32::MAX);
        assert_eq!(next_failure_count(false, 3, 0), 4);
        assert_eq!(next_failure_count(false, u32::MAX, 0), u32::MAX);

        assert!(!should_mark_dead(9, 10));
        assert!(should_mark_dead(10, 10));
    }

    #[test]
    fn should_stop_probing_respects_mode_and_never_stops_in_high_tolerance() {
        for failures in 0..DEFAULT_MAX_PROBE_BACKOFF_FAILURES {
            assert!(!should_stop_probing(false, failures));
            assert!(!should_stop_probing(true, failures));
        }
        assert!(should_stop_probing(false, DEFAULT_MAX_PROBE_BACKOFF_FAILURES));
        assert!(should_stop_probing(false, 100));
        assert!(should_stop_probing(false, u32::MAX));

        assert!(!should_stop_probing(true, DEFAULT_MAX_PROBE_BACKOFF_FAILURES));
        assert!(!should_stop_probing(true, 100));
        assert!(!should_stop_probing(true, u32::MAX));
    }
}
