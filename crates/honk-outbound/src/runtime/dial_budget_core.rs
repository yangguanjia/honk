#![forbid(unsafe_code)]

//! Pure, lock-free, zero-allocation priority-partitioned dial admission core.
//!
//! Mathematical anchors (`formal-papers`):
//! - `PaperLib.Probability.Queueing.PollaczekKhinchin` (`mg1MeanWaitFormula`, `mg1MeanResponseTime`)
//! - `PaperLib.Probability.Queueing.AgeOfInformation` (`mm1AverageAoI`, `mm1NormOptLoad_bounds`)
//!
//! Under high packet loss (up to 50%), bulk TCP relay handshakes inflate service
//! time and saturate a shared FIFO dial semaphore, starving critical health probes
//! and remote DNS dials. Partitioning the budget into a bulk cap `B = C - R` and
//! a reserved critical slice `R = min(12, C / 4)` algebraically guarantees zero
//! starvation for critical paths while never underflowing low-`nofile` SBCs.

/// Maximum reserved concurrent dial slots for critical paths (health probes + remote DNS).
pub const CRITICAL_DIAL_RESERVE_MAX: u32 = 12;

/// Computes the reserved critical dial slots: `min(12, total_dials / 4)`.
///
/// Naturally degrades to `0` when `total_dials < 4` so low-`nofile` SBCs never
/// underflow bulk capacity.
#[inline]
pub const fn reserved_critical_dials(total_dials: u32) -> u32 {
    let quarter = total_dials / 4;
    if quarter < CRITICAL_DIAL_RESERVE_MAX {
        quarter
    } else {
        CRITICAL_DIAL_RESERVE_MAX
    }
}

/// Computes the bulk dial capacity `total_cap.saturating_sub(reserved_critical)`.
#[inline]
pub const fn bulk_dial_capacity(total_cap: u32) -> u32 {
    total_cap.saturating_sub(reserved_critical_dials(total_cap))
}

/// Pure scalar dial admission decision verified by `google/anneal`.
///
/// Invariants:
/// 1. Hard cap: returns `true` only if `active_bulk + active_critical < total_cap`.
/// 2. Critical zero-starvation: when `reserved_critical <= total_cap`,
///    `active_critical < reserved_critical`, and `active_bulk <= total_cap - reserved_critical`,
///    a critical dial is always admitted.
/// 3. Bulk containment: a bulk dial is admitted only if
///    `active_bulk < total_cap.saturating_sub(reserved_critical)`.
#[inline]
pub const fn can_admit_dial(
    is_critical: bool,
    active_bulk: u32,
    active_critical: u32,
    total_cap: u32,
    reserved_critical: u32,
) -> bool {
    if active_bulk >= total_cap {
        return false;
    }
    if active_critical >= total_cap - active_bulk {
        return false;
    }
    if is_critical {
        true
    } else if reserved_critical >= total_cap {
        false
    } else {
        active_bulk < total_cap - reserved_critical
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserve_scales_and_caps() {
        assert_eq!(reserved_critical_dials(0), 0);
        assert_eq!(reserved_critical_dials(3), 0);
        assert_eq!(reserved_critical_dials(4), 1);
        assert_eq!(reserved_critical_dials(16), 4);
        assert_eq!(reserved_critical_dials(48), 12);
        assert_eq!(reserved_critical_dials(64), 12);
        assert_eq!(reserved_critical_dials(1024), 12);
    }

    #[test]
    fn admission_witnesses_and_isolation() {
        // Non-vacuity witnesses matching proof/dial_budget_core/Spec.lean
        assert!(can_admit_dial(true, 52, 0, 64, 12));
        assert!(!can_admit_dial(false, 52, 0, 64, 12));
        assert!(can_admit_dial(false, 51, 0, 64, 12));
        assert!(!can_admit_dial(true, 52, 12, 64, 12));
        // Saturation guard on u32::MAX overflow
        assert!(!can_admit_dial(true, u32::MAX, 1, u32::MAX, 12));
        assert!(!can_admit_dial(false, 0, 0, 0, 0));
    }
}
