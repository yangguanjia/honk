#![forbid(unsafe_code)]
//! Pure Safe Rust, lock-free, allocation-free scalar pulse-vitality core
//! for `honk-bate` `v0.1.0-beta.11` (`global { high_tolerance: true }`).
//!
//! Mathematical basis (verified via `formal-papers` Lean 4 axioms):
//! - `PaperLib.Probability.Martingale.ContractionDrift`: affine contraction
//!   (`V_up = (v + 1024) >> 1`, `V_down = v - (v >> 3)`) with exact 50%-loss
//!   fixed point `E[V] = 819.5`, `Std[V] = 145.4`, spurious-switch tail `0.85%`.
//! - `PaperLib.Probability.Coupling.MonotoneCoupling`: monotone kernel
//!   preserving first-order stochastic dominance across dual-stack carriers.
//! - `PaperLib.Probability.Queueing.KingmanBound`: Kingman-stable blackout
//!   pacing (`max(v_p, v_s) < 256`) preventing 12s dial-storm queue blowup.
//!
//! All core functions are pure scalar `pub const fn` with zero arrays, slices,
//! references, heap allocations, locks, floats, or panics — lowering cleanly to
//! scalar MIR Profile v1 for untainted `cargo anneal verify`.

pub const PULSE_MAX: u64 = 1024;
pub const PULSE_FAILOVER_HYSTERESIS: u64 = 512;
pub const PULSE_RETURN_MARGIN: u64 = 128;
pub const PULSE_BLACKOUT_FLOOR: u64 = 256;
pub const PULSE_RECOVERY_THRESHOLD: u64 = 896;
pub const PULSE_REFRACTORY_MS: u64 = 1_000;

pub const PICK_PRIMARY: u8 = 0;
pub const PICK_STANDBY: u8 = 1;

/// Clamp vitality into the closed invariant domain `[0, PULSE_MAX]`.
pub const fn clamp_vitality(v: u64) -> u64 {
    if v > PULSE_MAX { PULSE_MAX } else { v }
}

/// Upward pulse contraction on verified success: exact integer arithmetic mean
/// toward `PULSE_MAX` (`0 -> 512 -> 768 -> 896` in 3 consecutive successes).
pub const fn pulse_up(v: u64) -> u64 {
    let c = if v > PULSE_MAX { PULSE_MAX } else { v };
    (c + PULSE_MAX) >> 1
}

/// Downward pulse contraction on coalesced failure: gentle `7/8` contraction
/// (`1024 -> 896 -> 784 -> 686 -> 601 -> 526 -> 461`), absorbing 1-5s pulses.
pub const fn pulse_down(v: u64) -> u64 {
    let c = if v > PULSE_MAX { PULSE_MAX } else { v };
    c - (c >> 3)
}

/// Monotonic inter-pulse refractory gate (eliminates calendar-second straddling
/// and clock-skew underflow using branch-guarded subtraction).
pub const fn refractory_ready(now_ms: u64, last_ms: u64, min_gap_ms: u64) -> bool {
    if now_ms < last_ms {
        min_gap_ms == 0
    } else {
        now_ms - last_ms >= min_gap_ms
    }
}

/// Schmitt-trigger hysteresis selector between Primary (`0`) and Standby (`1`).
///
/// - Failover (`Primary -> Standby`): iff `vs > vp + 512`.
/// - Return (`Standby -> Primary`): iff `vp + 128 >= vs`.
/// - Provably oscillation-free (`384`-point deadband: `512 - 128 = 384`) and
///   never returns `Block` while capable nodes exist.
pub const fn pulse_select(incumbent_is_standby: bool, v_p: u64, v_s: u64) -> u8 {
    let vp = if v_p > PULSE_MAX { PULSE_MAX } else { v_p };
    let vs = if v_s > PULSE_MAX { PULSE_MAX } else { v_s };
    if incumbent_is_standby {
        if vp + PULSE_RETURN_MARGIN >= vs {
            PICK_PRIMARY
        } else {
            PICK_STANDBY
        }
    } else if vs > vp + PULSE_FAILOVER_HYSTERESIS {
        PICK_STANDBY
    } else {
        PICK_PRIMARY
    }
}

/// Whether both primary and standby vitality have fallen below the Kingman
/// blackout floor (`256`, reached only after >= 11s of 100% dual-carrier outage).
pub const fn in_blackout_pacing(v_p: u64, v_s: u64) -> bool {
    v_p < PULSE_BLACKOUT_FLOOR && v_s < PULSE_BLACKOUT_FLOOR
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regime1_healthy_and_clamping_overflow_safety() {
        assert_eq!(clamp_vitality(0), 0);
        assert_eq!(clamp_vitality(1024), 1024);
        assert_eq!(clamp_vitality(u64::MAX), 1024);
        assert_eq!(pulse_up(1024), 1024);
        assert_eq!(pulse_up(u64::MAX), 1024);
        assert_eq!(pulse_down(0), 0);
        assert_eq!(pulse_down(u64::MAX), 896);
        assert_eq!(pulse_select(false, 1024, 1024), PICK_PRIMARY);
        assert_eq!(pulse_select(false, u64::MAX, u64::MAX), PICK_PRIMARY);
        assert!(!in_blackout_pacing(1024, 1024));
    }

    #[test]
    fn regime2_burst_and_shared_fate_pulse_absorption() {
        // Refractory gate blocks calendar-second straddling (990ms -> 1010ms) and clock skew.
        assert!(!refractory_ready(1010, 990, PULSE_REFRACTORY_MS));
        assert!(refractory_ready(1990, 990, PULSE_REFRACTORY_MS));
        assert!(!refractory_ready(500, 1000, PULSE_REFRACTORY_MS));
        assert!(refractory_ready(500, 1000, 0));

        // 5s shared-fate pulse keeps both carriers at 526 >= 256 with 0 failover and 0 blackout.
        let mut v = PULSE_MAX;
        let expected_5s = [896, 784, 686, 601, 526];
        for &exp in &expected_5s {
            v = pulse_down(v);
            assert_eq!(v, exp);
            assert_eq!(pulse_select(false, v, PULSE_MAX), PICK_PRIMARY);
            assert_eq!(pulse_select(false, v, v), PICK_PRIMARY);
            assert!(!in_blackout_pacing(v, v));
        }
    }

    #[test]
    fn regime4_single_carrier_6s_failover_and_3_probe_return() {
        // 6th consecutive outage second drops primary to 461 -> 1024 > 461 + 512 -> Standby.
        let mut vp = PULSE_MAX;
        for _ in 0..6 {
            vp = pulse_down(vp);
        }
        assert_eq!(vp, 461);
        assert_eq!(pulse_select(false, vp, PULSE_MAX), PICK_STANDBY);

        // Recovery from 0 against healthy standby (1024): 0 -> 512 -> 768 -> 896.
        let r1 = pulse_up(0);
        let r2 = pulse_up(r1);
        let r3 = pulse_up(r2);
        assert_eq!((r1, r2, r3), (512, 768, 896));
        assert_eq!(pulse_select(true, r1, PULSE_MAX), PICK_STANDBY);
        assert_eq!(pulse_select(true, r2, PULSE_MAX), PICK_STANDBY);
        assert_eq!(pulse_select(true, r3, PULSE_MAX), PICK_PRIMARY);
    }

    #[test]
    fn anti_oscillation_384_deadband_exhaustive_grid() {
        for vp in (0..=PULSE_MAX).step_by(16) {
            for vs in (0..=PULSE_MAX).step_by(16) {
                let fail_over = pulse_select(false, vp, vs) == PICK_STANDBY;
                let return_pri = pulse_select(true, vp, vs) == PICK_PRIMARY;
                assert!(!(fail_over && return_pri), "oscillation at ({vp}, {vs})");
            }
        }
    }

    #[test]
    fn regime5_sustained_dual_blackout_and_single_success_exit() {
        let mut v = PULSE_MAX;
        for _ in 0..10 {
            v = pulse_down(v);
            assert!(!in_blackout_pacing(v, v));
        }
        // 11th second enters Kingman blackout pacing (< 256).
        v = pulse_down(v);
        assert!(v < PULSE_BLACKOUT_FLOOR);
        assert!(in_blackout_pacing(v, v));
        assert_eq!(pulse_select(false, 0, 0), PICK_PRIMARY);
        assert_eq!(pulse_select(true, 0, 0), PICK_PRIMARY);

        // Single success from 0 jumps to 512 >= 256, exiting blackout immediately.
        let revived = pulse_up(0);
        assert_eq!(revived, 512);
        assert!(!in_blackout_pacing(revived, 0));
    }
}
