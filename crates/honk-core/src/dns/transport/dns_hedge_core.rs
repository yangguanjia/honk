#![forbid(unsafe_code)]

//! Pure, lock-free, zero-allocation staggered bounded `k`-shot UDP DNS hedging core.
//!
//! Mathematical anchor (`formal-papers`):
//! - `PaperLib.InformationTheory.ChannelCapacity.BinaryErasure`
//!   (`binaryErasureChannel`, `toReal_binaryErasureChannel_apply_none`, `map_erasureVec_becNoisePMF`)
//!
//! Under bidirectional packet loss `p = 0.50`, a single-shot UDP DNS query fails
//! with probability `0.50`. Staggering up to `k = 3` identical wire transmissions
//! at `0ms -> 250ms -> 500ms` reduces erasure probability to `0.50^3 = 0.125`
//! while imposing zero extra packets in normal ~210ms RTT conditions (the first
//! reply immediately cancels pending hedge timers). Default mode (`high_tolerance == false`)
//! stays strictly single-shot (`k = 1`, `delay = 0`).

/// Maximum bounded UDP DNS transmissions under `high_tolerance: true`.
pub const HEDGE_MAX_ATTEMPTS: u8 = 3;

/// Returns the maximum bounded attempts for one UDP DNS exchange.
///
/// - `high_tolerance == false`: `1` (100% upstream parity)
/// - `high_tolerance == true`: `3` (`0ms -> 250ms -> 500ms`)
#[inline]
pub const fn dns_hedge_max_attempts(high_tolerance: bool) -> u8 {
    if high_tolerance {
        HEDGE_MAX_ATTEMPTS
    } else {
        1
    }
}

/// Returns the staggered delay in milliseconds before sending retry `attempt`
/// (1-indexed: attempt 0 is sent immediately; attempt 1 waits 250ms; attempt 2 waits 500ms).
///
/// Pure scalar decision verified by `google/anneal`.
#[inline]
pub const fn dns_hedge_delay_ms(high_tolerance: bool, attempt: u8) -> u64 {
    if !high_tolerance {
        return 0;
    }
    match attempt {
        1 => 250,
        2 => 500,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_mode_is_single_shot() {
        assert_eq!(dns_hedge_max_attempts(false), 1);
        for attempt in 0..=10 {
            assert_eq!(dns_hedge_delay_ms(false, attempt), 0);
        }
    }

    #[test]
    fn high_tolerance_schedule_is_strictly_staggered_and_bounded() {
        assert_eq!(dns_hedge_max_attempts(true), 3);
        assert_eq!(dns_hedge_delay_ms(true, 0), 0);
        assert_eq!(dns_hedge_delay_ms(true, 1), 250);
        assert_eq!(dns_hedge_delay_ms(true, 2), 500);
        assert_eq!(dns_hedge_delay_ms(true, 3), 0);
        assert_eq!(dns_hedge_delay_ms(true, u8::MAX), 0);
    }
}
