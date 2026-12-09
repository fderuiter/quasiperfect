use crate::types::{Uint, UintExt};

/// Hot-path 128-bit starvation pruning predicate (TCB; differentially cross-checked against
/// Lean 4 export `ualbf_check_starvation_kill` and `UALBF.QPN.AbundancyBound.is_starved_bound`).
pub fn check_starvation_kill(s_l: u128, n_l: u128, best_num: u128, best_den: u128) -> bool {
    let lhs = s_l * best_num;
    let rhs = 2 * n_l * best_den;
    lhs < rhs
}

/// Hot-path 128-bit CDG forced pruning predicate (TCB; differentially cross-checked against
/// Lean 4 export `ualbf_check_cdg_forced_kill` and `UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion`).
pub fn check_cdg_forced_kill(
    s_l: u128,
    n_l: u128,
    forced_num: u128,
    forced_den: u128,
    target_num: u128,
    target_den: u128,
) -> bool {
    let lhs = (s_l * forced_num) * target_den;
    let rhs = (n_l * forced_den) * target_num;
    lhs > rhs
}

/// Centralized modular dispatch wrapper for starvation checks.
/// Executes overflow-guarded 128-bit fast paths when values safely fit,
/// and falls back to exact 512-bit mathematical checks to prevent silent skipped evaluations.
pub fn dispatch_starvation_check(
    s_l: Uint,
    n_l: Uint,
    best_remaining: u128,
    target_num: u64,
    target_den: u64,
) -> bool {
    let s_l_128_opt: Option<u128> = s_l.try_into().ok();
    let n_l_128_opt: Option<u128> = n_l.try_into().ok();

    if let (Some(s_l_128), Some(n_l_128)) = (s_l_128_opt, n_l_128_opt) {
        if n_l_128 <= u128::MAX / 2 {
            let best_num_opt = (best_remaining).checked_mul(target_den as u128);
            let best_den_opt = (1u128 << 63).checked_mul(target_num as u128);

            if let (Some(best_num), Some(best_den)) = (best_num_opt, best_den_opt) {
                if s_l_128 > 0
                    && n_l_128 > 0
                    && best_num > 0
                    && best_den > 0
                    && s_l_128 <= u128::MAX / best_num
                    && n_l_128 <= u128::MAX / 2
                    && (n_l_128 * 2) <= u128::MAX / best_den
                {
                    return check_starvation_kill(s_l_128, n_l_128, best_num, best_den);
                }
            }
        }
    }

    // Fallback to exact 512-bit mathematical check
    let best_remaining_u512 = Uint::from_u128(best_remaining);
    let target_num_u512 = Uint::from_u64(target_num);
    let target_den_u512 = Uint::from_u64(target_den);

    if let (Some(l), Some(r)) = (
        s_l.checked_mul(best_remaining_u512)
            .and_then(|x| x.checked_mul(target_den_u512)),
        n_l.checked_mul(target_num_u512)
            .and_then(|x| x.checked_shl(64)),
    ) {
        l < r
    } else {
        false
    }
}

/// Centralized modular dispatch wrapper for CDG forced pruning checks.
/// Executes overflow-guarded 128-bit fast paths when values safely fit,
/// and falls back to exact 512-bit mathematical checks to prevent silent skipped evaluations.
pub fn dispatch_cdg_forced_check(
    s_l: Uint,
    n_l: Uint,
    forced_num: Uint,
    forced_den: Uint,
    target_num: u64,
    target_den: u64,
) -> bool {
    let s_l_128_opt: Option<u128> = s_l.try_into().ok();
    let n_l_128_opt: Option<u128> = n_l.try_into().ok();
    let f_num_128_opt: Option<u128> = forced_num.try_into().ok();
    let f_den_128_opt: Option<u128> = forced_den.try_into().ok();

    if let (Some(s_l_128), Some(n_l_128), Some(f_num_128), Some(f_den_128)) =
        (s_l_128_opt, n_l_128_opt, f_num_128_opt, f_den_128_opt)
    {
        let t_num_val = target_num as u128;
        let t_den_val = target_den as u128;

        if s_l_128 > 0 && n_l_128 > 0 && f_num_128 > 0 && f_den_128 > 0 {
            let lhs_ok = s_l_128
                .checked_mul(f_num_128)
                .and_then(|x| x.checked_mul(t_den_val))
                .is_some();
            let rhs_ok = n_l_128
                .checked_mul(f_den_128)
                .and_then(|x| x.checked_mul(t_num_val))
                .is_some();

            if lhs_ok && rhs_ok {
                let pruned = check_cdg_forced_kill(
                    s_l_128, n_l_128, f_num_128, f_den_128, t_num_val, t_den_val,
                );
                if pruned {
                    return true;
                }
            }
        }
    }

    // Fallback to exact 512-bit mathematical check
    crate::universal_bounds::cpu_check_cdg_forced(
        &s_l,
        &n_l,
        &forced_num,
        &forced_den,
        target_num,
        target_den,
    )
}

/// Centralized Touchard mod-24 global obstruction check dispatch wrapper.
/// Prunes ONLY when `sigma(N_L)` shares a forbidden divisor with 24 (specifically an even factor)
/// that no odd suffix `N_R` (with odd `sigma(N_R)`) can ever undo to reach `3` or `19 (mod 24)`.
/// Returns `true` if the branch is globally obstructed mod 24 and should be pruned; `false` otherwise.
pub fn dispatch_touchard_reachability_check(
    sigma_mod24: u32,
    active_mask: &[u64],
    start_idx: usize,
    components: &[crate::types::PrimePower],
) -> bool {
    dispatch_touchard_reachability_check_internal(
        sigma_mod24,
        active_mask,
        start_idx,
        components,
        true, // UALBF.Engine.TouchardBridge.reachability_soundness proves sigma(N) % 24 in {3, 19}
    )
}

/// Internal helper for global Touchard mod-24 obstruction dispatch supporting explicit verification flag testing.
///
/// For any odd square suffix `N_R`, `sigma(N_R)` is odd. Over all odd residues `m in Z/24Z`,
/// there exists `m` with `(r * m) % 24 in {3, 19}` if and only if `r % 2 != 0`
/// (since `gcd(3, 24) = 3` and `gcd(19, 24) = 1`, neither target is even, while every odd residue
/// `r` has `gcd(r, 24) in {1, 3}` which divides `3`). Thus pruning is universe-sound iff `r` is even.
pub fn dispatch_touchard_reachability_check_internal(
    sigma_mod24: u32,
    _active_mask: &[u64],
    _start_idx: usize,
    _components: &[crate::types::PrimePower],
    is_verified: bool,
) -> bool {
    let r = sigma_mod24 % 24;
    let is_globally_obstructed = r.is_multiple_of(2);
    if !is_globally_obstructed {
        return false;
    }

    // In pure proof mode, unproven reachability calculations must never execute hard branch elimination.
    if crate::policy::get_proof_mode() == "pure" && !is_verified {
        return false;
    }

    true
}

#[cfg(test)]
#[path = "pruning_dispatch_tests.rs"]
mod tests;
