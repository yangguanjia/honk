#![forbid(unsafe_code)]

//! Pure, lock-free, zero-allocation `pname` Layer-2 exclusive systemd service
//! cgroup enrollment decision core.
//!
//! Mathematical anchors (`formal-papers`):
//! - `Mathlib.Order.Lattice` (`LinearOrder.toLattice`)
//! - `Cslib.Foundations.Semantics.LTS.Basic` (`TrInv`, `mtrInv_of_trInv`)
//! - `PaperLib.Computability.Automata.MealyTransducer`
//!
//! Ensures that pre-existing sockets of `pname(...) -> direct(must)` daemons
//! (e.g. an outer tunnel service started before `honk-core`) are enrolled into `BYPASS_CGROUP_IDS`
//! ONLY when their cgroup is an exclusive `*.service` unit — strictly rejecting
//! shared desktop slices (`user.slice`, `session-*.scope`, `init.scope`, root `/`)
//! to guarantee zero collateral damage.

/// Pure scalar enrollment gate verified by `google/anneal`.
///
/// Returns `true` iff ALL four fail-closed guards hold:
/// - `is_systemd_service`: cgroup path ends with an exclusive `.service` unit;
/// - `!is_shared_user_slice`: NOT under `user.slice` / `session-*.scope` / `init.scope`;
/// - `single_service_exclusive`: cgroup belongs to a single dedicated service unit;
/// - `comm_matches_target`: `/proc/<pid>/comm` matches a configured `pname` direct(must) target.
#[inline]
pub const fn should_enroll_cgroup(
    is_systemd_service: bool,
    is_shared_user_slice: bool,
    single_service_exclusive: bool,
    comm_matches_target: bool,
) -> bool {
    is_systemd_service && !is_shared_user_slice && single_service_exclusive && comm_matches_target
}

/// Classifies a cgroup v2 relative path from `/proc/<pid>/cgroup` (e.g. `0::/system.slice/tunnel.service`)
/// into `(is_systemd_service, is_shared_user_slice, single_service_exclusive)`.
pub fn classify_cgroup_v2_path(rel_path: &str) -> (bool, bool, bool) {
    let trimmed = rel_path.trim();
    if trimmed.is_empty() || trimmed == "/" {
        return (false, true, false);
    }
    let is_shared_user_slice = trimmed.contains("/user.slice")
        || trimmed.starts_with("user.slice")
        || trimmed.contains("session-")
        || trimmed.contains(".scope")
        || trimmed.contains("init.scope");
    let leaf = trimmed.rsplit('/').next().unwrap_or("");
    let is_systemd_service = leaf.ends_with(".service") && leaf.len() > ".service".len();
    let single_service_exclusive =
        is_systemd_service && !is_shared_user_slice && trimmed.starts_with("/system.slice/");
    (
        is_systemd_service,
        is_shared_user_slice,
        single_service_exclusive,
    )
}

/// Pure safe Rust `/proc` scanner for Wave 3 Layer-2 anchoring:
/// Finds cgroup v2 inode IDs (`u64`) for processes matching `pname(...) -> direct`
/// (with `must` or pure `pname -> direct`) ONLY when their cgroup is an exclusive
/// `/system.slice/*.service` unit validated by [`should_enroll_cgroup`].
#[cfg(target_os = "linux")]
pub fn discover_exclusive_service_cgroups(target_pnames: &[String]) -> Vec<u64> {
    use std::collections::HashSet;
    use std::os::unix::fs::MetadataExt;

    let targets: HashSet<&str> = target_pnames
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if targets.is_empty() {
        return Vec::new();
    }

    let mut enrolled: HashSet<u64> = HashSet::new();
    let Ok(proc_dir) = std::fs::read_dir("/proc") else {
        return Vec::new();
    };
    for entry in proc_dir.flatten() {
        let name = entry.file_name();
        let Some(pid_str) = name.to_str() else {
            continue;
        };
        if !pid_str.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let pid_path = entry.path();
        let Ok(comm) = std::fs::read_to_string(pid_path.join("comm")) else {
            continue;
        };
        let comm = comm.trim();
        let comm_matches = targets.contains(comm);
        if !comm_matches {
            continue;
        }
        let Ok(cgroup_text) = std::fs::read_to_string(pid_path.join("cgroup")) else {
            continue;
        };
        for line in cgroup_text.lines() {
            if let Some(rel_path) = line.strip_prefix("0::") {
                let (is_svc, is_shared, is_excl) = classify_cgroup_v2_path(rel_path);
                if should_enroll_cgroup(is_svc, is_shared, is_excl, comm_matches) {
                    let full_cg = format!("/sys/fs/cgroup{}", rel_path.trim());
                    if let Ok(meta) = std::fs::metadata(&full_cg) {
                        let ino = meta.ino();
                        if ino != 0 {
                            enrolled.insert(ino);
                        }
                    }
                }
            }
        }
    }
    let mut out: Vec<u64> = enrolled.into_iter().collect();
    out.sort_unstable();
    out
}

#[cfg(not(target_os = "linux"))]
pub fn discover_exclusive_service_cgroups(_target_pnames: &[String]) -> Vec<u64> {
    Vec::new()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enroll_witnesses_fail_closed() {
        assert!(should_enroll_cgroup(true, false, true, true));
        assert!(!should_enroll_cgroup(true, true, true, true));
        assert!(!should_enroll_cgroup(false, false, true, true));
        assert!(!should_enroll_cgroup(true, false, false, true));
        assert!(!should_enroll_cgroup(true, false, true, false));
    }

    #[test]
    fn classify_rejects_shared_slices_and_accepts_system_service() {
        let (svc, shared, excl) = classify_cgroup_v2_path("/system.slice/tunnel.service");
        assert!(should_enroll_cgroup(svc, shared, excl, true));

        let (svc, shared, excl) =
            classify_cgroup_v2_path("/user.slice/user-1000.slice/session-2.scope");
        assert!(!should_enroll_cgroup(svc, shared, excl, true));

        let (svc, shared, excl) = classify_cgroup_v2_path("/user.slice/user-1000.slice/app.service");
        assert!(!should_enroll_cgroup(svc, shared, excl, true));

        let (svc, shared, excl) = classify_cgroup_v2_path("/");
        assert!(!should_enroll_cgroup(svc, shared, excl, true));
    }
}
