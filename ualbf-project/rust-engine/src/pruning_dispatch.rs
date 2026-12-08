use crate::types::{Uint, UintExt};

/// Hot-path 128-bit starvation pruning predicate (TCB; differentially cross-checked against
/// Lean 4 export `ualbf_check_starvation_kill` and `UALBF.QPN.AbundancyBound.is_starved_bound`).
pub fn check_starvation_kill(s_l: u128, n_l: u128, best_num: u128, best_den: u128) -> bool {
    let lhs = s_l * best_num;
    let rhs = 2 * n_l * best_den;
    lhs < rhs
}

/// Hot-path 128-bit CDG forced pruning predicate (TCB; differentially cross-checked against
/// Lean 4 export `ualbf_check_cdg_forced_kill` and `UALBF.Engine.CyclotomicGraph.forced_inclusion`).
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
mod tests {
    use super::*;

    #[test]
    fn test_starvation_under_128bit_bounds() {
        // Values that fit inside 128-bit bounds and trigger the fast path correctly.
        let s_l = Uint::from_u64(10);
        let n_l = Uint::from_u64(10);
        let best_remaining = 1u128 << 63; // ratio of 0.5
        let target_num = 2u64;
        let target_den = 1u64;

        // lhs ratio s_l/n_l * best_remaining/2^64 = 1 * 0.5 = 0.5
        // target ratio * 2 = 2 * 2 = 4
        // 0.5 < 4, so it should prune.
        let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
        assert!(result, "Should prune under 128-bit bounds");
    }

    #[test]
    fn test_starvation_overflow_fallback() {
        // s_l = 1 << 130, n_l = 1 << 130 (overflows u128)
        let s_l = Uint::one() << 130;
        let n_l = Uint::one() << 130;
        // best_remaining = 3 << 63
        let best_remaining = 3u128 << 63;
        let target_num = 2u64;
        let target_den = 1u64;

        // This should trigger the 512-bit fallback (since s_l and n_l overflow 128 bits)
        // and return true (prune) because lhs < rhs.
        let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
        assert!(result, "Should prune using 512-bit fallback");
    }

    #[test]
    fn test_starvation_overflow_fallback_no_prune() {
        // s_l = 1 << 130, n_l = 1 << 130
        let s_l = Uint::one() << 130;
        let n_l = Uint::one() << 130;
        // best_remaining = 5 << 63
        let best_remaining = 5u128 << 63;
        let target_num = 2u64;
        let target_den = 1u64;

        // s_l * best_remaining * target_den = 5 * (1 << 193)
        // (n_l * target_num) << 64 = 4 * (1 << 193)
        // lhs > rhs, so it should NOT prune.
        let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
        assert!(!result, "Should not prune using 512-bit fallback");
    }

    #[test]
    fn test_starvation_intermediate_overflow_fallback() {
        // s_l = 1 << 100, n_l = 1 << 100 (both fit in u128)
        let s_l = Uint::from_u128(1u128 << 100);
        let n_l = Uint::from_u128(1u128 << 100);
        // best_remaining = 1 << 63 (fits in u128)
        // best_num = (1 << 63) * 1
        // s_l * best_num = (1 << 100) * (1 << 63) = 1 << 163 (overflows u128!)
        let best_remaining = 1u128 << 63;
        let target_num = 2u64;
        let target_den = 1u64;

        // Intermediate multiplication overflows u128, so 128-bit fast path bounds check fails.
        // It must fallback directly to exact 512-bit check without mutating terms.
        // s_l * best_remaining * target_den = (1 << 100) * (1 << 63) * 1 = 1 << 163
        // n_l * target_num * (1 << 64) = (1 << 100) * 2 * (1 << 64) = 1 << 165
        // lhs < rhs (1 << 163 < 1 << 165), so it should prune.
        let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
        assert!(
            result,
            "Should prune using 512-bit fallback when intermediate product overflows u128"
        );
    }

    #[test]
    fn test_cdg_forced_overflow_fallback() {
        // s_l = 1 << 130, n_l = 1 << 130
        let s_l = Uint::one() << 130;
        let n_l = Uint::one() << 130;
        // forced_num = 3 << 64, forced_den = 1 << 64
        let forced_num = Uint::from_u128(3u128 << 64);
        let forced_den = Uint::from_u128(1u128 << 64);
        let target_num = 2u64;
        let target_den = 1u64;

        // lhs = s_l * forced_num * target_den = (1 << 130) * (3 << 64) * 1 = 3 * (1 << 194)
        // rhs = n_l * forced_den * target_num = (1 << 130) * (1 << 64) * 2 = 2 * (1 << 194)
        // lhs > rhs, so it should prune (returns true)
        let result =
            dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
        assert!(result, "Should prune in CDG forced fallback");
    }

    #[test]
    fn test_cdg_forced_overflow_fallback_no_prune() {
        // s_l = 1 << 130, n_l = 1 << 130
        let s_l = Uint::one() << 130;
        let n_l = Uint::one() << 130;
        // forced_num = 1 << 64, forced_den = 1 << 64
        let forced_num = Uint::from_u128(1u128 << 64);
        let forced_den = Uint::from_u128(1u128 << 64);
        let target_num = 2u64;
        let target_den = 1u64;

        // lhs = 1 * (1 << 194)
        // rhs = 2 * (1 << 194)
        // lhs < rhs, so it should NOT prune
        let result =
            dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
        assert!(!result, "Should not prune in CDG forced fallback");
    }

    #[test]
    fn test_cdg_forced_512bit_lhs_overflow() {
        let s_l = Uint::MAX;
        let n_l = Uint::from_u64(10);
        let forced_num = Uint::from_u64(2);
        let forced_den = Uint::from_u64(1);
        let target_num = 2u64;
        let target_den = 1u64;

        let result =
            dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
        assert!(!result, "Should return false on 512-bit lhs overflow");
    }

    #[test]
    fn test_cdg_forced_512bit_rhs_overflow() {
        let s_l = Uint::from_u64(10);
        let n_l = Uint::MAX;
        let forced_num = Uint::from_u64(2);
        let forced_den = Uint::from_u64(1);
        let target_num = 2u64;
        let target_den = 1u64;

        let result =
            dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
        assert!(!result, "Should return false on 512-bit rhs overflow");
    }

    #[test]
    fn test_cdg_forced_512bit_both_overflow() {
        let s_l = Uint::MAX;
        let n_l = Uint::MAX;
        let forced_num = Uint::from_u64(2);
        let forced_den = Uint::from_u64(1);
        let target_num = 2u64;
        let target_den = 1u64;

        let result =
            dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
        assert!(!result, "Should return false on 512-bit both overflow");
    }

    #[test]
    fn test_touchard_reachability_dispatch_reachable() {
        let active_mask = vec![1u64];
        let components = vec![];
        // sigma_mod24 = 3 is in {3, 19}, so reachable
        let result = dispatch_touchard_reachability_check(3, &active_mask, 0, &components);
        assert!(!result, "Reachable residue 3 must not be pruned");
    }

    #[test]
    fn test_touchard_reachability_dispatch_unreachable_pruned() {
        let active_mask = vec![1u64];
        // Component with sigma % 24 = 2.
        // Starting at sigma_mod24 = 2, multiplying by 2 yields 4, 8, 16, 8... None in {3, 19}.
        let comp = crate::types::PrimePower {
            p: 2,
            two_e: 2,
            val: Uint::from_u64(4),
            sigma: Uint::from_u64(2),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let components = vec![comp];
        let result = dispatch_touchard_reachability_check(2, &active_mask, 0, &components);
        assert!(
            result,
            "Unreachable mod-24 state should be pruned when verified"
        );
    }

    #[test]
    fn test_touchard_reachability_dispatch_pure_unverified_fallback() {
        let active_mask = vec![1u64];
        let comp = crate::types::PrimePower {
            p: 2,
            two_e: 2,
            val: Uint::from_u64(4),
            sigma: Uint::from_u64(2),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let components = vec![comp];

        let result_unverified =
            dispatch_touchard_reachability_check_internal(2, &active_mask, 0, &components, false);

        if crate::policy::get_proof_mode() == "pure" {
            assert!(
                !result_unverified,
                "Unverified reachability in pure proof mode must fall back (not prune)"
            );
        } else {
            assert!(
                result_unverified,
                "Axiomatic mode allows pruning even if unverified"
            );
        }
    }

    #[test]
    fn test_touchard_universe_sound_global_mod24() {
        // Even with an empty truncated component list, every odd sigma_mod24 residue
        // can still be multiplied by an omitted odd prime power q^(2e) to reach 3 or 19 mod 24,
        // so it must NEVER be pruned. Every even residue is permanently obstructed and MUST prune.
        let active_mask = vec![0u64];
        let empty_components: Vec<crate::types::PrimePower> = vec![];
        for r in 0u32..24 {
            let pruned =
                dispatch_touchard_reachability_check(r, &active_mask, 0, &empty_components);
            if r % 2 == 0 {
                assert!(
                    pruned,
                    "Even residue {} mod 24 must be pruned (permanently obstructed)",
                    r
                );
            } else {
                assert!(
                    !pruned,
                    "Odd residue {} mod 24 must NOT be pruned over empty/truncated components",
                    r
                );
            }
        }
    }
}
