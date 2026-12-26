#![forbid(unsafe_code)]

//! Pure, lock-free, zero-allocation `skb->mark` bypass predicate core.
//!
//! Mathematical anchor (`formal-papers`):
//! - `Mathlib.Order.Lattice` (bitwise mask sublattice)
//!
//! Fail-closed invariant: a zero `bypass_mask` NEVER matches any packet (`false`).
//! Non-zero masks match iff `(skb_mark & bypass_mask) == (bypass_mark & bypass_mask)`.

/// Pure scalar mark bypass predicate verified by `google/anneal`.
#[inline]
pub const fn should_bypass_mark(skb_mark: u32, bypass_mark: u32, bypass_mask: u32) -> bool {
    bypass_mask != 0 && (skb_mark & bypass_mask) == (bypass_mark & bypass_mask)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mark_bypass_witnesses() {
        assert!(should_bypass_mark(0x1234, 0x1234, 0xffff_ffff));
        assert!(!should_bypass_mark(0x1234, 0, 0));
        assert!(!should_bypass_mark(0x1235, 0x1234, 0xffff_ffff));
        assert!(should_bypass_mark(0x1234, 0x0234, 0x0000_0fff));
    }
}
