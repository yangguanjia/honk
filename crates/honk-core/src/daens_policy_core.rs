#![forbid(unsafe_code)]
//! Pure Safe Rust, lock-free, allocation-free scalar lifecycle decision core
//! for persistent `dae0` / `daens` reuse across `honk-core` restarts.
//!
//! Preserving `dae0`'s kernel `ifindex` across restarts keeps external firewall
//! rules (such as `warp-svc`'s static `iif/oif "dae0"` in `table inet cloudflare-warp`)
//! valid without nftables shims or restarting outer tunnel daemons, while
//! failing closed to a clean recreate whenever any persisted invariant is missing.
//!
//! All functions are pure scalar `pub const fn` over `bool`/`u8` (zero arrays,
//! slices, references, heap allocations, locks, or panics) for scalar MIR Profile v1
//! verification via `cargo anneal verify`.

/// Reuse the existing persisted `dae0 ↔ dae0peer` pair and `daens` namespace,
/// preserving `dae0`'s exact kernel `ifindex`.
pub const DAE0_ACTION_REUSE: u8 = 0;

/// Tear down any stale/corrupted state and create a fresh `daens` + `dae0 ↔ dae0peer` pair.
pub const DAE0_ACTION_RECREATE: u8 = 1;

/// Decide whether startup may safely reuse an existing `dae0` + `daens` pair or
/// must fail closed to a clean recreate.
///
/// Reuses ONLY when persistence is enabled AND every kernel invariant holds:
/// 1. `persist_enabled`: persistent `dae0` mode is active.
/// 2. `host_dae0_exists`: `dae0` exists in the host netns with non-zero `ifindex`.
/// 3. `host_dae0_is_veth_or_netkit`: host `dae0` link kind is `veth` or `netkit`.
/// 4. `daens_mount_valid`: `/var/run/netns/daens` is a valid openable netns mountpoint.
/// 5. `peer_in_daens_valid`: `dae0peer` exists inside `daens` with non-zero `ifindex`.
/// 6. `peer_mac_nonzero`: `dae0peer` has a valid non-zero Ethernet MAC address.
#[must_use]
pub const fn decide_dae0_action(
    persist_enabled: bool,
    host_dae0_exists: bool,
    host_dae0_is_veth_or_netkit: bool,
    daens_mount_valid: bool,
    peer_in_daens_valid: bool,
    peer_mac_nonzero: bool,
) -> u8 {
    if persist_enabled
        && host_dae0_exists
        && host_dae0_is_veth_or_netkit
        && daens_mount_valid
        && peer_in_daens_valid
        && peer_mac_nonzero
    {
        DAE0_ACTION_REUSE
    } else {
        DAE0_ACTION_RECREATE
    }
}

/// Decide whether `Drop for Dae0Guard` should delete `dae0` + unmount `daens`
/// (`true`) or preserve `dae0` with `LINK DOWN` (`false`).
///
/// Preserves `dae0` ONLY when both `persist_enabled` and `setup_complete` are true;
/// non-persistent runs (including tests) and failed partial startups always clean up.
#[must_use]
pub const fn should_delete_dae0_on_drop(persist_enabled: bool, setup_complete: bool) -> bool {
    !(persist_enabled && setup_complete)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decide_dae0_action_exhaustive_64_case_truth_table() {
        let mut reuse_count = 0u32;
        let mut recreate_count = 0u32;

        for mask in 0u8..64 {
            let persist_enabled = (mask & 1) != 0;
            let host_dae0_exists = (mask & 2) != 0;
            let host_dae0_is_veth_or_netkit = (mask & 4) != 0;
            let daens_mount_valid = (mask & 8) != 0;
            let peer_in_daens_valid = (mask & 16) != 0;
            let peer_mac_nonzero = (mask & 32) != 0;

            let action = decide_dae0_action(
                persist_enabled,
                host_dae0_exists,
                host_dae0_is_veth_or_netkit,
                daens_mount_valid,
                peer_in_daens_valid,
                peer_mac_nonzero,
            );

            if mask == 63 {
                assert_eq!(action, DAE0_ACTION_REUSE);
                reuse_count += 1;
            } else {
                assert_eq!(action, DAE0_ACTION_RECREATE, "mask={mask:#08b}");
                recreate_count += 1;
            }
        }

        assert_eq!(reuse_count, 1);
        assert_eq!(recreate_count, 63);
    }

    #[test]
    fn should_delete_dae0_on_drop_exhaustive_truth_table() {
        assert!(should_delete_dae0_on_drop(false, false));
        assert!(should_delete_dae0_on_drop(false, true));
        assert!(should_delete_dae0_on_drop(true, false));
        assert!(!should_delete_dae0_on_drop(true, true));
    }
}
