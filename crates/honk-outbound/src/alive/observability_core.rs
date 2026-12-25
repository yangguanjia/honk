#![forbid(unsafe_code)]

//! Pure, lock-free, zero-allocation full-5-level (`ERROR`/`WARN`/`INFO`/`DEBUG`/`TRACE`)
//! non-suicidal observability gate for `high_tolerance` mode.
//!
//! Mathematical anchors (`formal-papers`):
//! - `Mathlib.Order.Lattice` (linear order on log severities `0..=4`)
//! - `Cslib.Foundations.Semantics.LTS.Termination` (`Bounded.toTerminating`, `Acyclic.toBoundedUpTo`)
//!
//! Guarantees:
//! 1. Default mode (`high_tolerance == false`) emits zero extra logs (100% upstream parity).
//! 2. Invalid severity codes (`> 4`) fail closed (`false`).
//! 3. All 5 levels (`ERROR`, `WARN`, `INFO`, `DEBUG`, `TRACE`) strictly respect
//!    `GlobalConfig::log_level` (`event_level <= configured_max_level`).
//! 4. State transitions (`is_state_transition == true`, e.g. `alive <-> dead`, `dae0` reuse,
//!    TCX rebind) are NEVER dropped by rate limiting.
//! 5. Continuous jitter storm events (`is_state_transition == false`) are rate-limited by
//!    `min_interval_ms > 0 && elapsed_since_last_ms >= min_interval_ms` to prevent log floods.

pub const LOG_LEVEL_ERROR: u8 = 0;
pub const LOG_LEVEL_WARN: u8 = 1;
pub const LOG_LEVEL_INFO: u8 = 2;
pub const LOG_LEVEL_DEBUG: u8 = 3;
pub const LOG_LEVEL_TRACE: u8 = 4;

/// Maps a `GlobalConfig::log_level` string to its scalar severity code (`0..=4`).
pub fn parse_log_level_code(level: &str) -> u8 {
    match level.trim().to_ascii_lowercase().as_str() {
        "error" => LOG_LEVEL_ERROR,
        "warn" | "warning" => LOG_LEVEL_WARN,
        "info" => LOG_LEVEL_INFO,
        "debug" => LOG_LEVEL_DEBUG,
        "trace" => LOG_LEVEL_TRACE,
        _ => LOG_LEVEL_INFO,
    }
}

/// Pure scalar observability gate verified by `google/anneal`.
#[inline]
pub const fn should_emit_ht_log(
    high_tolerance: bool,
    event_level: u8,
    configured_max_level: u8,
    is_state_transition: bool,
    elapsed_since_last_ms: u64,
    min_interval_ms: u64,
) -> bool {
    if !high_tolerance {
        return false;
    }
    if event_level > LOG_LEVEL_TRACE || configured_max_level > LOG_LEVEL_TRACE {
        return false;
    }
    if event_level > configured_max_level {
        return false;
    }
    if is_state_transition {
        true
    } else {
        min_interval_ms > 0 && elapsed_since_last_ms >= min_interval_ms
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn observability_witnesses_all_five_levels() {
        // Default mode emits 0 extra logs
        assert!(!should_emit_ht_log(false, LOG_LEVEL_ERROR, LOG_LEVEL_TRACE, true, 60_000, 30_000));
        // ERROR state transition emitted immediately even at log_level=error
        assert!(should_emit_ht_log(true, LOG_LEVEL_ERROR, LOG_LEVEL_ERROR, true, 0, 30_000));
        // WARN storm event emitted once interval elapses
        assert!(!should_emit_ht_log(true, LOG_LEVEL_WARN, LOG_LEVEL_WARN, false, 29_999, 30_000));
        assert!(should_emit_ht_log(true, LOG_LEVEL_WARN, LOG_LEVEL_WARN, false, 30_000, 30_000));
        // INFO filtered when configured max is WARN
        assert!(!should_emit_ht_log(true, LOG_LEVEL_INFO, LOG_LEVEL_WARN, true, 60_000, 30_000));
        // DEBUG & TRACE respect configured level and anti-flood bound
        assert!(should_emit_ht_log(true, LOG_LEVEL_DEBUG, LOG_LEVEL_DEBUG, true, 0, 10_000));
        assert!(!should_emit_ht_log(true, LOG_LEVEL_TRACE, LOG_LEVEL_TRACE, false, 5_000, 10_000));
        assert!(should_emit_ht_log(true, LOG_LEVEL_TRACE, LOG_LEVEL_TRACE, false, 10_000, 10_000));
        // Invalid severity codes fail closed
        assert!(!should_emit_ht_log(true, 5, 4, true, 60_000, 30_000));
        assert!(!should_emit_ht_log(true, 0, 5, true, 60_000, 30_000));
    }
}
