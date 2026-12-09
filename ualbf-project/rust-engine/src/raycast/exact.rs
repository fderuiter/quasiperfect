use crate::biguint_verify::CandidateCheckOutcome;
use crate::math_utils::{composite_tonelli_shanks, sigma_cached_checked, SigmaCache};
use crate::schema_generated::Prefix;
use crate::types::{Int, IntExt, Uint, UintExt};
use num_integer::Integer;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::isqrt_uint;
use super::stride_sieve::{
    is_rejected_direct, prepare_prime_stride_sieve, prepare_prime_stride_sieve_le,
    prepare_stride_sieve, sieve_chunk_with_primes, sieve_chunk_with_strides,
    CANDIDATES_TO_FACTOR_POOL, COPRIME_PRIME_ENTRIES_POOL, COPRIME_SKIP_BITSET_POOL,
    FALLBACK_VALUATIONS_POOL, REJECTED_BITSET_POOL, STRIDE_ENTRIES_POOL, STRIDE_SIEVE_THRESHOLD,
    SUFFIX_PRIME_ENTRIES_POOL, SUFFIX_REJECTED_BITSET_POOL,
};

/// Searches residue classes z = r + c*s_l derived from `prefix` for quasiperfect numbers and reports any discoveries.
///
/// The function scans each root progression, optionally uses a GPU raycast sieve for large chunks, applies CPU-side
/// "illegal valuation" sieves, enforces coprimality with `prefix.factors`, checks big-integer congruence and range
/// constraints, factors candidate z values, assembles the sigma-product s_r from prime powers, and reports a match
/// when s_r equals the required s_r derived from 2*n + 1. `pruned_count` is incremented for values removed by either
/// GPU or CPU sieves.
///
/// # Parameters
///
/// - `prefix`: residue-class and factorization context (provides `n_l`, `s_l`, `factors`, and `sigma_factors`).
/// - `target_min`, `target_max`: inclusive Uint bounds used to derive the search range for z via integer square roots.
/// - `illegal_z_valuations`: list of prime-power pairs `(pe, pe1)` used to quickly reject z values by modular checks.
/// - `pruned_count`: atomic counter that is incremented (Relaxed) for each z rejected by sieving.
/// - `sigma_cache`: cache consulted by `sigma_cached` when computing sigma(p^{2k}) during s_r assembly.
/// - `reporter`: optional channel sender to which a formatted discovery message is sent (send errors are ignored).
///
/// # Examples
///
/// ```no_run
/// # use std::sync::atomic::AtomicUsize;
/// # use some_crate::{phase4_exact_ray_casting, SigmaCache, Uint};
/// // Build suitable arguments for your application; this example is illustrative.
/// let prefix: Prefix = /* construct prefix with n_l, s_l, factors, sigma_factors */ unimplemented!();
/// let target_min = Uint::zero();
/// let target_max = Uint::zero();
/// let illegal_z_valuations = Vec::new();
/// let pruned_count = AtomicUsize::new(0);
/// let sigma_cache: SigmaCache = Default::default();
/// phase4_exact_ray_casting(&prefix, &target_min, &target_max, &illegal_z_valuations, &pruned_count, &sigma_cache, None);
/// ```
///
/// NOTE: The unsound cofactor bounds fallback logic has been fully removed
/// to ensure absolute correctness and strict mathematical soundness.
/// Returns a tri-state `CandidateCheckOutcome`:
/// - `Match` when `sigma(z_tiered^2) == required_s_r` is proven,
/// - `ProvenNonMatch` when `sigma(z_tiered^2) != required_s_r` is proven,
/// - `Unresolved` when factorization is partial/failed or primality could not be certified,
///   routing the candidate to the extended sidecar post-pass.
///
/// The 512-bit hot path is allocation-free; `BigUint` is only invoked if a checked 512-bit
/// arithmetic operation returns `None`.
const SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER: &[u64] = &[
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
];

#[inline]
fn has_prime_factor_in_slice(z: Uint, primes: &[u64]) -> bool {
    if primes.is_empty() {
        return false;
    }
    if let Some(z64) = z.try_as_u64() {
        for &p in primes {
            if p != 0 && z64 % p == 0 {
                return true;
            }
        }
        return false;
    }
    if let Some(z128) = z.try_as_u128() {
        for &p in primes {
            if p != 0 && z128 % (p as u128) == 0 {
                return true;
            }
        }
        return false;
    }
    for &p in primes {
        if p != 0 && z % Uint::from_u64(p) == Uint::zero() {
            return true;
        }
    }
    false
}

#[inline]
fn has_small_prime_factor_le(z: Uint, min_suffix_prime: u64) -> bool {
    if z <= Uint::from_u64(min_suffix_prime) {
        return true;
    }
    if let Some(z64) = z.try_as_u64() {
        for &p in SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER {
            if p > min_suffix_prime {
                break;
            }
            if z64 % p == 0 {
                return true;
            }
        }
        return false;
    }
    if let Some(z128) = z.try_as_u128() {
        for &p in SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER {
            if p > min_suffix_prime {
                break;
            }
            if z128 % (p as u128) == 0 {
                return true;
            }
        }
        return false;
    }
    for &p in SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER {
        if p > min_suffix_prime {
            break;
        }
        if z % Uint::from_u64(p) == Uint::zero() {
            return true;
        }
    }
    false
}

fn biguint_has_prime_factor_le(z: &num_bigint::BigUint, min_suffix_prime: u64) -> bool {
    use num_traits::Zero;
    if *z <= num_bigint::BigUint::from(min_suffix_prime) {
        return true;
    }
    for p in primal::Primes::all().skip(1) {
        let p_u64 = p as u64;
        if p_u64 > min_suffix_prime {
            break;
        }
        if (z % p_u64).is_zero() {
            return true;
        }
    }
    false
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn verify_candidate_cpu_only(
    z_tiered: Uint,
    required_s_r: Uint,
    sigma_cache: &SigmaCache,
) -> CandidateCheckOutcome {
    verify_candidate_cpu_only_filtered(z_tiered, required_s_r, sigma_cache, None).0
}

pub(crate) fn verify_candidate_cpu_only_filtered(
    z_tiered: Uint,
    required_s_r: Uint,
    sigma_cache: &SigmaCache,
    min_suffix_prime: Option<u64>,
) -> (CandidateCheckOutcome, bool) {
    if z_tiered == Uint::zero() {
        return (CandidateCheckOutcome::ProvenNonMatch, false);
    }
    if let Some(min_p) = min_suffix_prime {
        if z_tiered <= Uint::from_u64(min_p) {
            return (CandidateCheckOutcome::ProvenNonMatch, true);
        }
    }
    if z_tiered == Uint::one() {
        return if required_s_r == Uint::one() {
            (CandidateCheckOutcome::Match, false)
        } else {
            (CandidateCheckOutcome::ProvenNonMatch, false)
        };
    }
    let z_fact = crate::math_utils::quick_factor_u256(z_tiered);
    let z_factors = z_fact.factors();
    // In debug builds, verify the pre-sorted invariant required for direct slice traversal and
    // sequential multiplicity grouping without dynamic heap memory allocation.
    debug_assert!(
        z_factors.windows(2).all(|w| w[0] <= w[1]),
        "Candidate factor slice must arrive strictly pre-sorted upon generation"
    );

    if let Some(min_p) = min_suffix_prime {
        let min_p_u = Uint::from_u64(min_p);
        if z_factors.iter().any(|&f| f <= min_p_u) {
            return (CandidateCheckOutcome::ProvenNonMatch, true);
        }
    }

    let outcome = match z_fact {
        crate::math_utils::FactorizationResult::Complete(ref factors) => {
            if factors.is_empty() {
                return (CandidateCheckOutcome::ProvenNonMatch, false);
            }
            let mut s_r = Uint::from_u128(1_u128);
            let mut current_p = Uint::zero();
            let mut count: u32 = 0;
            let mut s_r_overflowed = false;

            for &f in factors.as_slice() {
                if f == current_p {
                    count += 1;
                } else {
                    if current_p != Uint::zero() {
                        match sigma_cached_checked(sigma_cache, current_p, 2 * count)
                            .and_then(|sig| s_r.checked_mul(sig))
                        {
                            Some(v) => s_r = v,
                            None => {
                                s_r_overflowed = true;
                                break;
                            }
                        }
                    }
                    current_p = f;
                    count = 1;
                }
            }
            if !s_r_overflowed && current_p != Uint::zero() {
                match sigma_cached_checked(sigma_cache, current_p, 2 * count)
                    .and_then(|sig| s_r.checked_mul(sig))
                {
                    Some(v) => s_r = v,
                    None => {
                        s_r_overflowed = true;
                    }
                }
            }

            if s_r_overflowed {
                // Cold-path BigUint exact check (never silently drop on 512-bit sigma overflow).
                let z_big = crate::biguint_verify::uint_to_biguint(z_tiered);
                let req_big = crate::biguint_verify::uint_to_biguint(required_s_r);
                return (
                    crate::biguint_verify::verify_candidate_biguint(
                        &z_big,
                        &req_big,
                        Some(factors.as_slice()),
                    ),
                    false,
                );
            }

            if s_r == required_s_r {
                CandidateCheckOutcome::Match
            } else {
                CandidateCheckOutcome::ProvenNonMatch
            }
        }
        crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
            CandidateCheckOutcome::Unresolved {
                z: z_tiered.to_string(),
                required_s_r: required_s_r.to_string(),
                reason: format!("partial_factorization:remaining={}", remaining),
            }
        }
        crate::math_utils::FactorizationResult::Failure(u) => CandidateCheckOutcome::Unresolved {
            z: z_tiered.to_string(),
            required_s_r: required_s_r.to_string(),
            reason: format!("factorization_failure:cofactor={}", u),
        },
    };
    (outcome, false)
}

/// Status returned by exact ray casting indicating whether the exact check completed
/// or encountered a mathematical interruption requiring search fallback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RaycastOutcome {
    /// Ray casting completed all candidate checks for this prefix.
    Handled,
    /// Ray casting was interrupted by math bounds/verification, requiring conservative DFS search fallback.
    Inconclusive,
}

/// Phase 4 Ray Casting (Exact Modular Check)
///
/// This phase executes an exact modular arithmetic test on candidate numbers that survive
/// the earlier approximate abundance pruning heuristics (such as the 2.0 threshold).
/// While the DFS phase uses rapid floating-point and bit-shift approximations to bound
/// the abundancy ratio, the ray-casting phase reconstructs the exact required value of the
/// missing prime component $q$ to satisfy $\sigma(N) = 2N + 1$. It then checks if $q$ is
/// an integer and a prime. This exact modular check acts as the final, rigorous filter,
/// complementing the early-pruning heuristic to ensure no false positives slip through.
#[allow(clippy::too_many_arguments)]
pub fn phase4_exact_ray_casting(
    prefix: &Prefix,
    target_min: &Uint,
    target_max: &Uint,
    illegal_z_valuations: &[(Int, Int)],
    pruned_count: &AtomicUsize,
    math_interruptions: &std::sync::atomic::AtomicUsize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    _max_idx_3: usize,
    _max_idx_5: usize,
    _components_len: usize,
    min_suffix_prime: Option<u64>,
) -> RaycastOutcome {
    let _config = crate::policy::get_safe_config();

    let s_l_int = prefix.s_l.as_int();
    if prefix.s_l.is_zero() || s_l_int <= Int::zero() {
        math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return RaycastOutcome::Inconclusive;
    }

    let s_l_uint = prefix.s_l;

    let (x_l_uint, mut roots_opt, single_root) = if s_l_uint == Uint::one() {
        // When s_l = 1 (empty root prefix n_l = 1, s_l = 1), 2 * n_l * z^2 + 1 ≡ 0 (mod 1)
        // holds for every integer z, corresponding to the single residue class r_i = 0 (mod 1).
        (Uint::zero(), None, Some(Int::zero()))
    } else {
        // Overflow-free modular reduction for a = (2 * n_L) mod s_L
        let r = prefix.n_l % s_l_uint;
        let s_minus_r = s_l_uint - r;
        let a_uint = if r < s_minus_r { r + r } else { r - s_minus_r };
        let a = a_uint.as_int();

        let Some(x_l_inv) = crate::math_utils::mod_inverse_big(a, s_l_int) else {
            return RaycastOutcome::Handled;
        };

        // x_l is mathematically the negated inverse
        let x_l = -x_l_inv;

        let n_l_uint = prefix.n_l;

        let x_l_is_neg = x_l < Int::zero();
        let x_l_abs = if x_l_is_neg { -x_l } else { x_l };
        let x_l_abs_uint = x_l_abs.as_uint();

        if !crate::lean_ffi::verify_identity_lean(&n_l_uint, &x_l_abs_uint, x_l_is_neg, &s_l_uint) {
            // The prefix is not searched, so record it as a coverage gap.
            math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return RaycastOutcome::Inconclusive;
        }

        // Normalize safely after formal verification
        let x_l = crate::math_utils::mod_negate_big(x_l_inv, s_l_int);
        let x_l_uint = x_l.as_uint();

        let roots = composite_tonelli_shanks(x_l, &prefix.sigma_factors);
        if roots.math_interruption {
            math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return RaycastOutcome::Inconclusive;
        }
        (x_l_uint, Some(roots), None)
    };

    let n_l_big = prefix.n_l;
    let z_max_big = if *target_max > n_l_big {
        isqrt_uint(*target_max / n_l_big)
    } else {
        Uint::zero()
    };
    let z_min_big = if *target_min > n_l_big {
        isqrt_uint(*target_min / n_l_big)
    } else {
        Uint::zero()
    };

    if z_max_big > Int::MAX.as_uint() || z_min_big > Int::MAX.as_uint() {
        // Out of range for the ray-casting arithmetic: record as a coverage gap.
        math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return RaycastOutcome::Inconclusive;
    }

    let z_max = z_max_big.as_int();
    let c_max = z_max_big / s_l_uint;

    let s_l_is_multiple_1155 = s_l_int % Int::from_u32(1155) == Int::zero();
    let max_chunk_size = crate::lean_ffi::get_raycast_chunk_size().max(1);
    let max_chunk_minus_1 = Uint::from_usize(max_chunk_size - 1);
    let s_l_is_odd = s_l_uint.bit(0);
    let can_double_s_l = s_l_is_odd && s_l_uint <= (Int::MAX.as_uint() >> 1);
    let step_z = if can_double_s_l {
        (s_l_uint + s_l_uint).as_int()
    } else {
        s_l_int
    };
    let min_suffix_prime_uint = min_suffix_prime.map(Uint::from_u64);

    STRIDE_ENTRIES_POOL.with(|stride_cell| {
        FALLBACK_VALUATIONS_POOL.with(|fallback_cell| {
            COPRIME_PRIME_ENTRIES_POOL.with(|coprime_entries_cell| {
                SUFFIX_PRIME_ENTRIES_POOL.with(|suffix_entries_cell| {
                    let mut stride_entries = stride_cell.borrow_mut();
                    let mut fallback_valuations = fallback_cell.borrow_mut();
                    let mut coprime_prime_entries = coprime_entries_cell.borrow_mut();
                    let mut suffix_prime_entries = suffix_entries_cell.borrow_mut();
                    let mut valuation_table_ready = false;
                    let mut coprime_table_ready = false;
                    let mut suffix_table_ready = false;

                    for r_i in single_root
                        .into_iter()
                        .chain(roots_opt.iter_mut().flat_map(|r| r.by_ref()))
                    {
                        if z_max < r_i {
                            continue;
                        }

                        let r_i_uint = r_i.as_uint();
                        let c_hi = ((z_max_big - r_i_uint) / s_l_uint).min(c_max);

                        let c_min = if z_min_big > r_i_uint {
                            ((z_min_big - r_i_uint - Uint::one()) / s_l_uint) + Uint::one()
                        } else {
                            Uint::zero()
                        };

                        if c_min > c_hi {
                            continue;
                        }

                        let (c_start_odd, k_hi) = if s_l_is_odd {
                            let z_at_c_min = r_i_uint + c_min * s_l_uint;
                            let c_odd = if !z_at_c_min.bit(0) {
                                c_min + Uint::one()
                            } else {
                                c_min
                            };
                            if c_odd > c_hi {
                                continue;
                            }
                            (c_odd, (c_hi - c_odd) >> 1)
                        } else {
                            // Even s_l preserves the parity of r_i for every c.
                            if !r_i_uint.bit(0) {
                                continue;
                            }
                            (c_min, c_hi - c_min)
                        };

                        let mut k_current = Uint::zero();

                        while k_current <= k_hi {
                            let diff = k_hi - k_current;
                            let chunk_size = if diff >= max_chunk_minus_1 {
                                max_chunk_size
                            } else {
                                diff.as_usize() + 1
                            };
                            let k_end = k_current + Uint::from_usize(chunk_size - 1);
                            let c_chunk_start = if s_l_is_odd {
                                c_start_odd + (k_current << 1)
                            } else {
                                c_start_odd + k_current
                            };
                            let z_start = (r_i_uint + c_chunk_start * s_l_uint).as_int();

                            let use_chunk_sieve = chunk_size >= STRIDE_SIEVE_THRESHOLD;
                            let use_valuation_sieve =
                                use_chunk_sieve && !illegal_z_valuations.is_empty();
                            let use_coprime_sieve = use_chunk_sieve && !prefix.factors.is_empty();
                            let use_suffix_sieve = use_chunk_sieve && min_suffix_prime.is_some();

                            if use_valuation_sieve && !valuation_table_ready {
                                prepare_stride_sieve(
                                    step_z,
                                    illegal_z_valuations,
                                    &mut stride_entries,
                                    &mut fallback_valuations,
                                );
                                valuation_table_ready = true;
                            }
                            if use_coprime_sieve && !coprime_table_ready {
                                prepare_prime_stride_sieve(
                                    step_z,
                                    &prefix.factors,
                                    &mut coprime_prime_entries,
                                );
                                coprime_table_ready = true;
                            }
                            if use_suffix_sieve && !suffix_table_ready {
                                if let Some(min_p) = min_suffix_prime {
                                    prepare_prime_stride_sieve_le(
                                        step_z,
                                        SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER,
                                        min_p,
                                        &mut suffix_prime_entries,
                                    );
                                }
                                suffix_table_ready = true;
                            }

                            CANDIDATES_TO_FACTOR_POOL.with(|factor_cell| {
                                REJECTED_BITSET_POOL.with(|bitset_cell| {
                                    COPRIME_SKIP_BITSET_POOL.with(|coprime_bitset_cell| {
                                        SUFFIX_REJECTED_BITSET_POOL.with(|suffix_bitset_cell| {
                                            let mut candidates_to_factor = factor_cell.borrow_mut();
                                            candidates_to_factor.clear();

                                            let mut rejected_bits = bitset_cell.borrow_mut();
                                            if use_valuation_sieve {
                                                sieve_chunk_with_strides(
                                                    z_start,
                                                    chunk_size,
                                                    &stride_entries,
                                                    &mut rejected_bits,
                                                );
                                            }

                                            let mut coprime_skip_bits =
                                                coprime_bitset_cell.borrow_mut();
                                            if use_coprime_sieve {
                                                sieve_chunk_with_primes(
                                                    z_start,
                                                    chunk_size,
                                                    &coprime_prime_entries,
                                                    &mut coprime_skip_bits,
                                                );
                                            }

                                            let mut suffix_rejected_bits =
                                                suffix_bitset_cell.borrow_mut();
                                            if use_suffix_sieve {
                                                sieve_chunk_with_primes(
                                                    z_start,
                                                    chunk_size,
                                                    &suffix_prime_entries,
                                                    &mut suffix_rejected_bits,
                                                );
                                            }

                                            let mut local_pruned: usize = 0;
                                            let mut z = z_start;

                                            for offset in 0..chunk_size {
                                                if offset > 0 {
                                                    z += step_z;
                                                }

                                                debug_assert!(
                                                    (z.to_le_bytes()[0] & 1) == 1 && z <= z_max,
                                                    "Odd-only progression invariant violated: z={}, z_max={}",
                                                    z,
                                                    z_max
                                                );

                                                let rejected_by_valuations = if use_valuation_sieve {
                                                    let bit_rejected = (rejected_bits[offset >> 6]
                                                        & (1u64 << (offset & 63)))
                                                        != 0;
                                                    bit_rejected
                                                        || (!fallback_valuations.is_empty()
                                                            && is_rejected_direct(
                                                                z,
                                                                &fallback_valuations,
                                                            ))
                                                } else {
                                                    !illegal_z_valuations.is_empty()
                                                        && is_rejected_direct(
                                                            z,
                                                            illegal_z_valuations,
                                                        )
                                                };

                                                if rejected_by_valuations {
                                                    local_pruned += 1;
                                                    continue;
                                                }

                                                let z_tiered = z.as_uint();

                                                if s_l_is_multiple_1155
                                                    && !crate::lean_ffi::check_crt_1155(
                                                        &z_tiered, &x_l_uint,
                                                    )
                                                {
                                                    local_pruned += 1;
                                                    continue;
                                                }

                                                let not_coprime = if use_coprime_sieve {
                                                    (coprime_skip_bits[offset >> 6]
                                                        & (1u64 << (offset & 63)))
                                                        != 0
                                                } else {
                                                    has_prime_factor_in_slice(
                                                        z_tiered,
                                                        &prefix.factors,
                                                    )
                                                };
                                                if not_coprime {
                                                    continue;
                                                }

                                                if let Some(min_p) = min_suffix_prime {
                                                    let rejected_by_suffix = if use_suffix_sieve {
                                                        z_tiered <= min_suffix_prime_uint.unwrap()
                                                            || (suffix_rejected_bits[offset >> 6]
                                                                & (1u64 << (offset & 63)))
                                                                != 0
                                                    } else {
                                                        has_small_prime_factor_le(z_tiered, min_p)
                                                    };
                                                    if rejected_by_suffix {
                                                        local_pruned += 1;
                                                        continue;
                                                    }
                                                }
                                                let n_l_tiered = prefix.n_l;
                                                let s_l_tiered = prefix.s_l;

                                                let n_r_opt = z_tiered.checked_mul(z_tiered);
                                                let total_n_opt = n_r_opt
                                                    .and_then(|nr| n_l_tiered.checked_mul(nr));
                                                let two_n_plus_one_opt = total_n_opt
                                                    .and_then(|tn| tn.checked_mul(Uint::from_u32(2)))
                                                    .and_then(|v| v.checked_add(Uint::one()));

                                                if let (Some(n_r), Some(two_n_plus_one)) =
                                                    (n_r_opt, two_n_plus_one_opt)
                                                {
                                                    let (required_s_r, rem) =
                                                        two_n_plus_one.div_rem(&s_l_tiered);
                                                    if !rem.is_zero() {
                                                        continue;
                                                    }

                                                    if required_s_r <= n_r {
                                                        continue;
                                                    }

                                                    if let Some(upper) =
                                                        n_r.checked_mul(Uint::from_u32(3))
                                                    {
                                                        if required_s_r > upper {
                                                            continue;
                                                        }
                                                    }

                                                    if !required_s_r.bit(0) {
                                                        continue;
                                                    }

                                                    candidates_to_factor
                                                        .push((z_tiered, required_s_r));
                                                } else {
                                                    // Cold-path BigUint evaluation: resolves >512-bit
                                                    // intermediates without silently dropping candidates.
                                                    let n_l_big =
                                                        crate::biguint_verify::uint_to_biguint(
                                                            n_l_tiered,
                                                        );
                                                    let s_l_big =
                                                        crate::biguint_verify::uint_to_biguint(
                                                            s_l_tiered,
                                                        );
                                                    let z_big =
                                                        crate::biguint_verify::uint_to_biguint(
                                                            z_tiered,
                                                        );
                                                    if let Some(min_p) = min_suffix_prime {
                                                        if biguint_has_prime_factor_le(
                                                            &z_big, min_p,
                                                        ) {
                                                            local_pruned += 1;
                                                            continue;
                                                        }
                                                    }
                                                    match crate::biguint_verify::evaluate_raycast_candidate_biguint(
                                                        &n_l_big, &s_l_big, &z_big,
                                                    ) {
                                                        CandidateCheckOutcome::Match => {
                                                            let total_n_big =
                                                                &n_l_big * &z_big * &z_big;
                                                            let event =
                                                                crate::events::SearchEvent::Candidate {
                                                                    len: 0,
                                                                    factors_str: total_n_big
                                                                        .to_string(),
                                                                    rem_str: String::new(),
                                                                };
                                                            if let Some(r) = reporter {
                                                                crate::events::send_event(r, event);
                                                            }
                                                        }
                                                        CandidateCheckOutcome::ProvenNonMatch => {}
                                                        CandidateCheckOutcome::Unresolved {
                                                            z,
                                                            required_s_r,
                                                            reason,
                                                        } => {
                                                            crate::sidecar_resolver::record_unresolved_candidate(
                                                                crate::sidecar_resolver::UnresolvedCandidateRecord {
                                                                    n_l: n_l_tiered.to_string(),
                                                                    z,
                                                                    required_s_r,
                                                                    reason,
                                                                },
                                                            );
                                                        }
                                                    }
                                                }
                                            }

                                            if !candidates_to_factor.is_empty() {
                                                for &(z_tiered, required_s_r) in
                                                    candidates_to_factor.iter()
                                                {
                                                    let (outcome, skipped_by_min_prime) =
                                                        verify_candidate_cpu_only_filtered(
                                                            z_tiered,
                                                            required_s_r,
                                                            sigma_cache,
                                                            min_suffix_prime,
                                                        );
                                                    if skipped_by_min_prime {
                                                        local_pruned += 1;
                                                        continue;
                                                    }
                                                    match outcome {
                                                        CandidateCheckOutcome::Match => {
                                                            let total_n_str = match z_tiered
                                                                .checked_mul(z_tiered)
                                                                .and_then(|nr| {
                                                                    prefix.n_l.checked_mul(nr)
                                                                }) {
                                                                Some(tn) => tn.to_string(),
                                                                None => {
                                                                    let n_l_big =
                                                                        crate::biguint_verify::uint_to_biguint(
                                                                            prefix.n_l,
                                                                        );
                                                                    let z_big =
                                                                        crate::biguint_verify::uint_to_biguint(
                                                                            z_tiered,
                                                                        );
                                                                    (&n_l_big * &z_big * &z_big)
                                                                        .to_string()
                                                                }
                                                            };
                                                            let event =
                                                                crate::events::SearchEvent::Candidate {
                                                                    len: 0,
                                                                    factors_str: total_n_str,
                                                                    rem_str: "".to_string(),
                                                                };
                                                            if let Some(r) = reporter {
                                                                crate::events::send_event(r, event);
                                                            }
                                                        }
                                                        CandidateCheckOutcome::ProvenNonMatch => {}
                                                        CandidateCheckOutcome::Unresolved {
                                                            z,
                                                            required_s_r,
                                                            reason,
                                                        } => {
                                                            crate::sidecar_resolver::record_unresolved_candidate(
                                                                crate::sidecar_resolver::UnresolvedCandidateRecord {
                                                                    n_l: prefix.n_l.to_string(),
                                                                    z,
                                                                    required_s_r,
                                                                    reason,
                                                                },
                                                            );
                                                        }
                                                    }
                                                }
                                            }

                                            if local_pruned > 0 {
                                                pruned_count
                                                    .fetch_add(local_pruned, Ordering::Relaxed);
                                            }
                                        });
                                    });
                                });
                            });

                            if k_end == k_hi {
                                break;
                            }
                            k_current = k_end + Uint::one();
                        }
                    }
                });
            });
        });
    });

    if roots_opt.as_ref().is_some_and(|r| r.math_interruption) {
        math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return RaycastOutcome::Inconclusive;
    }

    RaycastOutcome::Handled
}
