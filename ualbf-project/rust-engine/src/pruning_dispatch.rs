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
    if !is_verified && crate::policy::is_pure_proof_mode() {
        return false;
    }

    true
}

/// Partition-conditioned mod-72 / mod-24 reachability check for active DFS.
///
/// - When `3 | N` (`DivisibleBy3` with `3` committed, or terminal with no omitted primes),
///   `qpn_mod_9_eq_1` + `reachability_soundness` imply `σ(N) ≡ 19 (mod 72)`.
///   Globally obstructed whenever `2 | σ(N_L)` or `3 | σ(N_L)`; when `!omitted_prime_fits`,
///   uses a zero-allocation `u128` residue bitmask over active components to test reachability of `19 (mod 72)`.
/// - When `3 ∤ N` (`CoprimeTo3`), `σ(N) ≡ 3 (mod 24)`.
///   Globally obstructed when `2 | σ(N_L)`; when `!omitted_prime_fits`, uses a `u32` residue
///   bitmask over active components to test reachability of `3 (mod 24)`.
#[allow(clippy::too_many_arguments)]
pub fn dispatch_conditioned_mod72_reachability_check(
    sigma_mod72: u8,
    partition: crate::obstruction::Mod3Partition,
    div_by_3_committed: bool,
    omitted_prime_fits: bool,
    active_mask: &crate::state::BitSet,
    start_idx: usize,
    sigma_mod72_table: &[u8],
    sigma_mod24_table: &[u8],
) -> bool {
    let r72 = sigma_mod72 % 72;
    match partition {
        crate::obstruction::Mod3Partition::DivisibleBy3 => {
            if r72.is_multiple_of(2) {
                return true;
            }
            if div_by_3_committed && r72.is_multiple_of(3) {
                return true;
            }
            if !omitted_prime_fits && div_by_3_committed {
                let mut reachable: u128 = 1u128 << r72;
                let mut idx = start_idx;
                while let Some(next_i) = active_mask.next_set_bit(idx) {
                    if next_i >= sigma_mod72_table.len() {
                        break;
                    }
                    let c_mod72 = sigma_mod72_table[next_i];
                    if c_mod72 != 1 {
                        let mut next_mask = reachable;
                        let mut bits = reachable;
                        while bits != 0 {
                            let res = bits.trailing_zeros() as u16;
                            bits &= bits - 1;
                            let prod = (res * c_mod72 as u16) % 72;
                            next_mask |= 1u128 << prod;
                        }
                        reachable = next_mask;
                    }
                    idx = next_i + 1;
                }
                if (reachable & (1u128 << 19)) == 0 {
                    return true;
                }
            }
            false
        }
        crate::obstruction::Mod3Partition::CoprimeTo3 => {
            let r24 = r72 % 24;
            if r24.is_multiple_of(2) {
                return true;
            }
            if !omitted_prime_fits {
                let mut reachable: u32 = 1u32 << r24;
                let mut idx = start_idx;
                while let Some(next_i) = active_mask.next_set_bit(idx) {
                    if next_i >= sigma_mod24_table.len() {
                        break;
                    }
                    let c_mod24 = sigma_mod24_table[next_i] as u32;
                    if c_mod24 != 1 {
                        let mut next_mask = reachable;
                        let mut bits = reachable;
                        while bits != 0 {
                            let res = bits.trailing_zeros();
                            bits &= bits - 1;
                            let prod = (res * c_mod24) % 24;
                            next_mask |= 1u32 << prod;
                        }
                        reachable = next_mask;
                    }
                    idx = next_i + 1;
                }
                if (reachable & (1u32 << 3)) == 0 {
                    return true;
                }
            }
            false
        }
    }
}

/// Mod-5 reachability check backed by `qpn_mod_5_eq_1` and `qpn_mod_5_neq`.
///
/// - Always prunes when `σ(N_L) % 5 == 0` (since `5 ∤ σ(N)` for all QPNs).
/// - When `!omitted_prime_fits`, uses a 5-bit mask over remaining active components
///   with target `{1}` if `5 | N_L` and `{1, 3, 4}` otherwise.
pub fn dispatch_mod5_reachability_check(
    sigma_mod5: u8,
    div_by_5_committed: bool,
    omitted_prime_fits: bool,
    active_mask: &crate::state::BitSet,
    start_idx: usize,
    sigma_mod5_table: &[u8],
) -> bool {
    let r5 = sigma_mod5 % 5;
    if r5 == 0 {
        return true;
    }
    if omitted_prime_fits {
        return false;
    }
    let target_mask: u8 = if div_by_5_committed {
        1u8 << 1
    } else {
        (1u8 << 1) | (1u8 << 3) | (1u8 << 4)
    };
    let mut reachable: u8 = 1u8 << r5;
    let mut idx = start_idx;
    while let Some(next_i) = active_mask.next_set_bit(idx) {
        if next_i >= sigma_mod5_table.len() {
            break;
        }
        let c_mod5 = sigma_mod5_table[next_i];
        if c_mod5 != 1 {
            let mut next_mask = reachable;
            let mut bits = reachable;
            while bits != 0 {
                let res = bits.trailing_zeros() as u16;
                bits &= bits - 1;
                let prod = ((res * c_mod5 as u16) % 5) as u8;
                next_mask |= 1u8 << prod;
            }
            reachable = next_mask;
        }
        idx = next_i + 1;
    }
    (reachable & target_mask) == 0
}

/// Maps `x mod 16 ∈ {1, 3, 9, 11}` onto `ℤ/4ℤ` (`1 ↦ 0, 3 ↦ 1, 9 ↦ 2, 11 ↦ 3`).
/// Returns `None` if `mod16` is outside the subgroup `{1, 3, 9, 11} ⊂ (ℤ/16ℤ)*`.
#[inline]
pub const fn chi16_of_mod16(mod16: u8) -> Option<u8> {
    match mod16 {
        1 => Some(0),
        3 => Some(1),
        9 => Some(2),
        11 => Some(3),
        _ => None,
    }
}

/// Computes `χ₁₆(σ)` for an arbitrary `Uint` divisor sum `σ`.
#[inline]
pub fn chi16_of_sigma(sigma: crate::types::Uint) -> Option<u8> {
    use crate::types::UintExt;
    let mod16 = (sigma % crate::types::Uint::from_u64(16)).as_u32() as u8;
    chi16_of_mod16(mod16)
}

/// ℤ/4ℤ mod-16 conservation check backed by `qpn_mod16_conservation` and `qpn_mod_16_eq_3`.
///
/// Tracks a 4-bit reachability mask over `ℤ/4ℤ` starting from `sigma_chi16 & 3`.
/// - If an omitted prime `q ≡ 1 (mod 4)` fits below `target_bound`, all 4 residues are
///   reachable so we cannot prune.
/// - If only omitted primes `q ≡ 3 (mod 4)` fit (`omitted_prime_fits && !omitted_mod4_eq1_fits`),
///   every even power of `q` satisfies `σ(q^(2e)) ≡ 1 (mod 4)`, contributing an even shift
///   (`0` or `2` mod 4) in `ℤ/4ℤ`.
/// - Each remaining active component `comp` shifts reachable residues by `χ₁₆(comp.sigma)`.
///
/// Prunes when target residue `1` (corresponding to `σ(N) ≡ 3 (mod 16)`) is unreachable.
pub fn dispatch_mod16_conservation_check(
    sigma_chi16: u8,
    omitted_prime_fits: bool,
    omitted_mod4_eq1_fits: bool,
    active_mask: &crate::state::BitSet,
    start_idx: usize,
    components: &[crate::types::PrimePower],
) -> bool {
    if omitted_mod4_eq1_fits {
        return false;
    }
    let mut reachable: u8 = 1u8 << (sigma_chi16 & 3);
    if omitted_prime_fits {
        reachable |= ((reachable << 2) | (reachable >> 2)) & 0x0F;
    }
    if (reachable & (1u8 << 1)) != 0 {
        return false;
    }
    let mut idx = start_idx;
    while let Some(next_i) = active_mask.next_set_bit(idx) {
        if next_i >= components.len() {
            break;
        }
        let comp = &components[next_i];
        if let Some(c) = chi16_of_sigma(comp.sigma) {
            if c != 0 {
                reachable |= ((reachable << c) | (reachable >> (4 - c))) & 0x0F;
                if (reachable & (1u8 << 1)) != 0 {
                    return false;
                }
            }
        }
        idx = next_i + 1;
    }
    (reachable & (1u8 << 1)) == 0
}

#[cfg(test)]
#[path = "pruning_dispatch_tests.rs"]
mod tests;
