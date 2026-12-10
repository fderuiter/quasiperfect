use crate::biguint_verify::CandidateCheckOutcome;
use crate::math_utils::{composite_tonelli_shanks, sigma_cached_checked, SigmaCache};
use crate::schema_generated::Prefix;
use crate::types::{Int, IntExt, Uint, UintExt};
use num_integer::Integer;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::isqrt_uint;
use super::stride_sieve::{
    cap_candidates_pool_capacity, init_prime_stride_cursors, init_stride_sieve_cursors,
    is_rejected_direct, prepare_prime_stride_sieve, prepare_prime_stride_sieve_le,
    prepare_stride_sieve, sieve_tile_with_prime_cursors, sieve_tile_with_stride_cursors,
    CANDIDATES_TO_FACTOR_POOL, COPRIME_PRIME_CURSORS_POOL, COPRIME_PRIME_ENTRIES_POOL,
    COPRIME_SKIP_BITSET_POOL, FALLBACK_VALUATIONS_POOL, RAYCAST_TILE_SIZE, REJECTED_BITSET_POOL,
    STRIDE_CURSORS_POOL, STRIDE_ENTRIES_POOL, STRIDE_SIEVE_THRESHOLD, SUFFIX_PRIME_CURSORS_POOL,
    SUFFIX_PRIME_ENTRIES_POOL, SUFFIX_REJECTED_BITSET_POOL,
};

#[cfg(test)]
thread_local! {
    static INNER_SURVIVOR_DIV_REM_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static CRT_1155_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_raycast_perf_counters() {
    INNER_SURVIVOR_DIV_REM_CALLS.with(|c| c.set(0));
    CRT_1155_CALLS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn inner_survivor_div_rem_calls() -> usize {
    INNER_SURVIVOR_DIV_REM_CALLS.with(|c| c.get())
}

#[cfg(test)]
pub(crate) fn crt_1155_calls() -> usize {
    CRT_1155_CALLS.with(|c| c.get())
}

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
    verify_candidate_cpu_only_filtered(
        z_tiered,
        required_s_r,
        sigma_cache,
        None,
        crate::math::factorization::shared_trial_sieve(),
    )
    .0
}

pub(crate) fn verify_candidate_cpu_only_filtered(
    z_tiered: Uint,
    required_s_r: Uint,
    sigma_cache: &SigmaCache,
    min_suffix_prime: Option<u64>,
    trial: &crate::math_utils::TrialSieve,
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

    // Soundness: UALBF.Pure.Arithmetic.sigma_sq_ge_sq_add_self_add_one &
    // UALBF.Engine.SieveSoundness.raycast_prime_fast_path_sound.
    // For z > 1, sigma(z^2) >= z^2 + z + 1 with equality iff z is prime.
    if let Some(prime_sigma) = z_tiered
        .checked_mul(z_tiered)
        .and_then(|z2| z2.checked_add(z_tiered))
        .and_then(|v| v.checked_add(Uint::one()))
    {
        if required_s_r < prime_sigma && min_suffix_prime.is_none() {
            return (CandidateCheckOutcome::ProvenNonMatch, false);
        }
        if required_s_r == prime_sigma {
            if crate::math_utils::verified_is_prime(z_tiered) {
                return (CandidateCheckOutcome::Match, false);
            }
            // For z < 2^64, verified_is_prime is exact deterministic, so z is proven composite.
            // When z >= 2^64 or min_suffix_prime is set, fall through to factorization to preserve
            // Unresolved (uncertifiable huge prime) and skipped_by_min_prime semantics.
            if min_suffix_prime.is_none() && z_tiered.try_as_u64().is_some() {
                return (CandidateCheckOutcome::ProvenNonMatch, false);
            }
        }
    }

    let z_fact = crate::math_utils::quick_factor_u256_with_sieve(z_tiered, trial);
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

#[derive(Clone, Copy)]
#[allow(clippy::large_enum_variant)]
enum RootQuotientRecurrence {
    /// `(2 * n_l * z_0^2 + 1) % s_l != 0`: by `UALBF.Engine.SieveSoundness.raycast_remainder_invariant_sound`,
    /// no offset along this progression divides evenly by `s_l`.
    NeverDivisible,
    /// Exact 512-bit quadratic quotient state at the current base `z_base`:
    /// `Q(k) = q_base + k * b_base + k^2 * a_step`, where `b_base = 4 * n_l * m * z_base`,
    /// `a_step = 2 * n_l * m^2 * s_l`, and `two_a_step = 4 * n_l * m^2 * s_l`.
    /// Soundness: `UALBF.Pure.Arithmetic.raycast_quotient_closed_form` &
    /// `UALBF.Engine.SieveSoundness.raycast_quotient_recurrence_sound`.
    Active {
        q_base: Uint,
        b_base: Uint,
        a_step: Uint,
        two_a_step: Uint,
    },
    /// Checked 512-bit arithmetic overflowed; route surviving candidates to `evaluate_raycast_candidate_biguint`.
    OverflowFallback,
}

impl RootQuotientRecurrence {
    #[inline]
    fn advance(&mut self, step_len: usize) {
        if step_len == 0 {
            return;
        }
        if let RootQuotientRecurrence::Active {
            q_base,
            b_base,
            a_step,
            two_a_step,
        } = *self
        {
            let k = Uint::from_usize(step_len);
            let next_q = k.checked_mul(k).and_then(|k_sq| {
                b_base
                    .checked_mul(k)
                    .and_then(|kb| q_base.checked_add(kb))
                    .and_then(|q1| a_step.checked_mul(k_sq).and_then(|ka| q1.checked_add(ka)))
            });
            let next_b = two_a_step
                .checked_mul(k)
                .and_then(|tb| b_base.checked_add(tb));
            if let (Some(nq), Some(nb)) = (next_q, next_b) {
                *self = RootQuotientRecurrence::Active {
                    q_base: nq,
                    b_base: nb,
                    a_step,
                    two_a_step,
                };
            } else {
                *self = RootQuotientRecurrence::OverflowFallback;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn evaluate_overflow_candidate_biguint(
    n_l_tiered: Uint,
    s_l_tiered: Uint,
    z_tiered: Uint,
    min_suffix_prime: Option<u64>,
    local_pruned: &mut usize,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
) {
    let n_l_big = crate::biguint_verify::uint_to_biguint(n_l_tiered);
    let s_l_big = crate::biguint_verify::uint_to_biguint(s_l_tiered);
    let z_big = crate::biguint_verify::uint_to_biguint(z_tiered);
    if let Some(min_p) = min_suffix_prime {
        if biguint_has_prime_factor_le(&z_big, min_p) {
            *local_pruned += 1;
            return;
        }
    }
    match crate::biguint_verify::evaluate_raycast_candidate_biguint(&n_l_big, &s_l_big, &z_big) {
        CandidateCheckOutcome::Match => {
            let total_n_big = &n_l_big * &z_big * &z_big;
            let event = crate::events::SearchEvent::Candidate {
                len: 0,
                factors_str: total_n_big.to_string(),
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

#[allow(clippy::too_many_arguments)]
#[inline]
fn evaluate_survivor_candidate(
    root_rec: RootQuotientRecurrence,
    offset: usize,
    z_tiered: Uint,
    n_l_tiered: Uint,
    s_l_tiered: Uint,
    min_suffix_prime: Option<u64>,
    local_pruned: &mut usize,
    candidates_to_factor: &mut Vec<(Uint, Uint)>,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
) {
    match root_rec {
        RootQuotientRecurrence::NeverDivisible => {}
        RootQuotientRecurrence::Active {
            q_base,
            b_base,
            a_step,
            ..
        } => {
            let k = offset as u64;
            let k_sq = k * k;
            let req_opt = b_base
                .checked_mul(Uint::from_u64(k))
                .and_then(|kb| q_base.checked_add(kb))
                .and_then(|q1| {
                    a_step
                        .checked_mul(Uint::from_u64(k_sq))
                        .and_then(|ka| q1.checked_add(ka))
                });
            let n_r_opt = z_tiered.checked_mul(z_tiered);

            if let (Some(n_r), Some(required_s_r)) = (n_r_opt, req_opt) {
                // Soundness: UALBF.Engine.SieveSoundness.raycast_sigma_sq_lower_bound_sound
                // For z > 1, sigma(z^2) >= z^2 + z + 1.
                if z_tiered > Uint::one() {
                    match n_r
                        .checked_add(z_tiered)
                        .and_then(|v| v.checked_add(Uint::one()))
                    {
                        Some(min_sigma) => {
                            if required_s_r < min_sigma {
                                return;
                            }
                        }
                        None => {
                            // z^2 + z + 1 >= 2^512 > Uint::MAX >= required_s_r
                            return;
                        }
                    }
                } else if required_s_r <= n_r {
                    return;
                }

                if let Some(upper) = n_r.checked_mul(Uint::from_u32(3)) {
                    if required_s_r > upper {
                        return;
                    }
                }

                if !required_s_r.bit(0) {
                    return;
                }

                candidates_to_factor.push((z_tiered, required_s_r));
            } else {
                evaluate_overflow_candidate_biguint(
                    n_l_tiered,
                    s_l_tiered,
                    z_tiered,
                    min_suffix_prime,
                    local_pruned,
                    reporter,
                );
            }
        }
        RootQuotientRecurrence::OverflowFallback => {
            evaluate_overflow_candidate_biguint(
                n_l_tiered,
                s_l_tiered,
                z_tiered,
                min_suffix_prime,
                local_pruned,
                reporter,
            );
        }
    }
}

/// Drain and verify accumulated Phase 4 survivor candidates for a single tile (or sub-threshold chunk),
/// preserving exact `local_pruned` accounting, `SearchEvent::Candidate` reporting, and
/// `UnresolvedCandidateRecord` logging semantics while bounding `candidates_to_factor` capacity
/// at `RAYCAST_TILE_SIZE` (soundness: `UALBF.Engine.SieveSoundness.tile_drain_filter_eq`,
/// `tile_drain_count_eq`).
#[allow(clippy::too_many_arguments)]
fn drain_candidates_to_factor(
    candidates_to_factor: &mut Vec<(Uint, Uint)>,
    n_l: Uint,
    sigma_cache: &SigmaCache,
    min_suffix_prime: Option<u64>,
    trial_sieve: &crate::math_utils::TrialSieve,
    local_pruned: &mut usize,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
) {
    if !candidates_to_factor.is_empty() {
        for (z_tiered, required_s_r) in candidates_to_factor.drain(..) {
            let (outcome, skipped_by_min_prime) = verify_candidate_cpu_only_filtered(
                z_tiered,
                required_s_r,
                sigma_cache,
                min_suffix_prime,
                trial_sieve,
            );
            if skipped_by_min_prime {
                *local_pruned += 1;
                continue;
            }
            match outcome {
                CandidateCheckOutcome::Match => {
                    let total_n_str = match z_tiered
                        .checked_mul(z_tiered)
                        .and_then(|nr| n_l.checked_mul(nr))
                    {
                        Some(tn) => tn.to_string(),
                        None => {
                            let n_l_big = crate::biguint_verify::uint_to_biguint(n_l);
                            let z_big = crate::biguint_verify::uint_to_biguint(z_tiered);
                            (&n_l_big * &z_big * &z_big).to_string()
                        }
                    };
                    let event = crate::events::SearchEvent::Candidate {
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
                            n_l: n_l.to_string(),
                            z,
                            required_s_r,
                            reason,
                        },
                    );
                }
            }
        }
    }
    cap_candidates_pool_capacity(candidates_to_factor);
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
    let step_mult: u64 = if can_double_s_l { 2 } else { 1 };
    let step_z = if can_double_s_l {
        (s_l_uint + s_l_uint).as_int()
    } else {
        s_l_int
    };
    let min_suffix_prime_uint = min_suffix_prime.map(Uint::from_u64);
    let trial_sieve = crate::math::factorization::shared_trial_sieve();

    // Precompute prefix-level quadratic recurrence constants for Q(k) = (2 * n_l * (z_0 + k * m * s_l)^2 + 1) / s_l:
    //   a_step     = 2 * n_l * m^2 * s_l
    //   two_a_step = 4 * n_l * m^2 * s_l
    //   four_n_l_m = 4 * n_l * m
    let a_step_opt = n_l_big
        .checked_mul(Uint::from_u64(2 * step_mult * step_mult))
        .and_then(|v| v.checked_mul(s_l_uint));
    let two_a_step_opt = a_step_opt.and_then(|a| a.checked_mul(Uint::from_u32(2)));
    let four_n_l_m_opt = n_l_big.checked_mul(Uint::from_u64(4 * step_mult));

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

                        // Soundness: UALBF.Engine.Mod1155Bridge.ualbf_check_crt_1155_root_sound.
                        // When 1155 | s_l, (r_i + c * s_l)^2 % 1155 == r_i^2 % 1155 for every c,
                        // so check_crt_1155 runs at most once per non-empty root progression.
                        if s_l_is_multiple_1155 {
                            #[cfg(test)]
                            CRT_1155_CALLS.with(|c| c.set(c.get() + 1));
                            if !crate::lean_ffi::check_crt_1155(&r_i_uint, &x_l_uint) {
                                let total_in_root = k_hi
                                    .try_as_u64()
                                    .and_then(|v| usize::try_from(v).ok())
                                    .map_or(usize::MAX, |v| v.saturating_add(1));
                                pruned_count.fetch_add(total_in_root, Ordering::Relaxed);
                                continue;
                            }
                        }

                        // Compute one checked 512-bit div_rem at the root start z_root_start and
                        // evaluate all subsequent surviving offsets via exact finite differences.
                        let z_root_start = r_i_uint + c_start_odd * s_l_uint;
                        let mut root_rec = match z_root_start
                            .checked_mul(z_root_start)
                            .and_then(|nr| n_l_big.checked_mul(nr))
                            .and_then(|tn| tn.checked_mul(Uint::from_u32(2)))
                            .and_then(|v| v.checked_add(Uint::one()))
                        {
                            Some(two_n0_plus_1) => {
                                let (q0, rem0) = two_n0_plus_1.div_rem(&s_l_uint);
                                if !rem0.is_zero() {
                                    RootQuotientRecurrence::NeverDivisible
                                } else if let (Some(a_step), Some(two_a_step), Some(b0)) = (
                                    a_step_opt,
                                    two_a_step_opt,
                                    four_n_l_m_opt.and_then(|f| f.checked_mul(z_root_start)),
                                ) {
                                    RootQuotientRecurrence::Active {
                                        q_base: q0,
                                        b_base: b0,
                                        a_step,
                                        two_a_step,
                                    }
                                } else {
                                    RootQuotientRecurrence::OverflowFallback
                                }
                            }
                            None => RootQuotientRecurrence::OverflowFallback,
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
                                            cap_candidates_pool_capacity(&mut candidates_to_factor);

                                            let mut rejected_bits = bitset_cell.borrow_mut();
                                            let mut coprime_skip_bits =
                                                coprime_bitset_cell.borrow_mut();
                                            let mut suffix_rejected_bits =
                                                suffix_bitset_cell.borrow_mut();

                                            let mut local_pruned: usize = 0;

                                            if use_chunk_sieve {
                                                STRIDE_CURSORS_POOL.with(|stride_cursors_cell| {
                                                    COPRIME_PRIME_CURSORS_POOL.with(
                                                        |coprime_cursors_cell| {
                                                            SUFFIX_PRIME_CURSORS_POOL.with(
                                                                |suffix_cursors_cell| {
                                                                    let mut stride_cursors =
                                                                        stride_cursors_cell
                                                                            .borrow_mut();
                                                                    let mut coprime_cursors =
                                                                        coprime_cursors_cell
                                                                            .borrow_mut();
                                                                    let mut suffix_cursors =
                                                                        suffix_cursors_cell
                                                                            .borrow_mut();

                                                                    if use_valuation_sieve {
                                                                        init_stride_sieve_cursors(
                                                                            z_start,
                                                                            chunk_size,
                                                                            &stride_entries,
                                                                            &mut stride_cursors,
                                                                        );
                                                                    }
                                                                    if use_coprime_sieve {
                                                                        init_prime_stride_cursors(
                                                                            z_start,
                                                                            chunk_size,
                                                                            &coprime_prime_entries,
                                                                            &mut coprime_cursors,
                                                                        );
                                                                    }
                                                                    if use_suffix_sieve {
                                                                        init_prime_stride_cursors(
                                                                            z_start,
                                                                            chunk_size,
                                                                            &suffix_prime_entries,
                                                                            &mut suffix_cursors,
                                                                        );
                                                                    }

                                                                    let mut tile_offset = 0usize;
                                                                    while tile_offset < chunk_size {
                                                                        let tile_len =
                                                                            (chunk_size - tile_offset)
                                                                                .min(RAYCAST_TILE_SIZE);
                                                                        let z_tile_start = z_start
                                                                            + Int::from_u64(
                                                                                tile_offset as u64,
                                                                            ) * step_z;

                                                                        if use_valuation_sieve {
                                                                            sieve_tile_with_stride_cursors(
                                                                                tile_len,
                                                                                &mut stride_cursors,
                                                                                &mut rejected_bits,
                                                                            );
                                                                        }
                                                                        if use_coprime_sieve {
                                                                            sieve_tile_with_prime_cursors(
                                                                                tile_len,
                                                                                &mut coprime_cursors,
                                                                                &mut coprime_skip_bits,
                                                                            );
                                                                        }
                                                                        if use_suffix_sieve {
                                                                            sieve_tile_with_prime_cursors(
                                                                                tile_len,
                                                                                &mut suffix_cursors,
                                                                                &mut suffix_rejected_bits,
                                                                            );
                                                                        }

                                                                        let num_words =
                                                                            tile_len.div_ceil(64);
                                                                        let rem_bits = tile_len & 63;
                                                                        let has_fallback_vals =
                                                                            !fallback_valuations
                                                                                .is_empty();

                                                                        for w_idx in 0..num_words {
                                                                            let valid_mask: u64 =
                                                                                if w_idx + 1
                                                                                    == num_words
                                                                                    && rem_bits != 0
                                                                                {
                                                                                    (1u64 << rem_bits)
                                                                                        - 1
                                                                                } else {
                                                                                    !0u64
                                                                                };
                                                                            let val_word =
                                                                                if use_valuation_sieve
                                                                                {
                                                                                    rejected_bits
                                                                                        [w_idx]
                                                                                } else {
                                                                                    0
                                                                                } & valid_mask;
                                                                            let cop_word =
                                                                                if use_coprime_sieve {
                                                                                    coprime_skip_bits
                                                                                        [w_idx]
                                                                                } else {
                                                                                    0
                                                                                } & valid_mask;
                                                                            let suf_word =
                                                                                if use_suffix_sieve {
                                                                                    suffix_rejected_bits
                                                                                        [w_idx]
                                                                                } else {
                                                                                    0
                                                                                } & valid_mask;

                                                                            local_pruned += val_word
                                                                                .count_ones()
                                                                                as usize;

                                                                            if !has_fallback_vals {
                                                                                let after_val =
                                                                                    valid_mask
                                                                                        & !val_word;
                                                                                let after_cop =
                                                                                    after_val
                                                                                        & !cop_word;
                                                                                local_pruned +=
                                                                                    (after_cop
                                                                                        & suf_word)
                                                                                        .count_ones()
                                                                                        as usize;
                                                                                let mut survivors =
                                                                                    after_cop
                                                                                        & !suf_word;

                                                                                while survivors != 0
                                                                                {
                                                                                    let bit =
                                                                                        survivors
                                                                                            .trailing_zeros()
                                                                                            as usize;
                                                                                    survivors &=
                                                                                        survivors
                                                                                            - 1;
                                                                                    let offset =
                                                                                        (w_idx << 6)
                                                                                            + bit;
                                                                                    let z =
                                                                                        z_tile_start
                                                                                            + Int::from_u64(
                                                                                                offset
                                                                                                    as u64,
                                                                                            ) * step_z;
                                                                                    debug_assert!(
                                                                                        (z.to_le_bytes()[0] & 1) == 1
                                                                                            && z <= z_max,
                                                                                        "Odd-only progression invariant violated: z={}, z_max={}",
                                                                                        z,
                                                                                        z_max
                                                                                    );
                                                                                    let z_tiered =
                                                                                        z.as_uint();
                                                                                    if let Some(
                                                                                        min_p_u,
                                                                                    ) =
                                                                                        min_suffix_prime_uint
                                                                                    {
                                                                                        if z_tiered
                                                                                            <= min_p_u
                                                                                        {
                                                                                            local_pruned += 1;
                                                                                            continue;
                                                                                        }
                                                                                    }
                                                                                    evaluate_survivor_candidate(
                                                                                        root_rec,
                                                                                        offset,
                                                                                        z_tiered,
                                                                                        prefix.n_l,
                                                                                        prefix.s_l,
                                                                                        min_suffix_prime,
                                                                                        &mut local_pruned,
                                                                                        &mut candidates_to_factor,
                                                                                        reporter,
                                                                                    );
                                                                                }
                                                                            } else {
                                                                                let mut remaining =
                                                                                    valid_mask
                                                                                        & !val_word;
                                                                                while remaining != 0
                                                                                {
                                                                                    let bit =
                                                                                        remaining
                                                                                            .trailing_zeros()
                                                                                            as usize;
                                                                                    remaining &=
                                                                                        remaining
                                                                                            - 1;
                                                                                    let offset =
                                                                                        (w_idx << 6)
                                                                                            + bit;
                                                                                    let z =
                                                                                        z_tile_start
                                                                                            + Int::from_u64(
                                                                                                offset
                                                                                                    as u64,
                                                                                            ) * step_z;
                                                                                    debug_assert!(
                                                                                        (z.to_le_bytes()[0] & 1) == 1
                                                                                            && z <= z_max,
                                                                                        "Odd-only progression invariant violated: z={}, z_max={}",
                                                                                        z,
                                                                                        z_max
                                                                                    );
                                                                                    if is_rejected_direct(
                                                                                        z,
                                                                                        &fallback_valuations,
                                                                                    ) {
                                                                                        local_pruned += 1;
                                                                                        continue;
                                                                                    }
                                                                                    let bit_mask =
                                                                                        1u64 << bit;
                                                                                    if (cop_word
                                                                                        & bit_mask)
                                                                                        != 0
                                                                                    {
                                                                                        continue;
                                                                                    }
                                                                                    let z_tiered =
                                                                                        z.as_uint();
                                                                                    if let Some(
                                                                                        min_p_u,
                                                                                    ) =
                                                                                        min_suffix_prime_uint
                                                                                    {
                                                                                        if z_tiered
                                                                                            <= min_p_u
                                                                                            || (suf_word
                                                                                                & bit_mask)
                                                                                                != 0
                                                                                        {
                                                                                            local_pruned += 1;
                                                                                            continue;
                                                                                        }
                                                                                    }
                                                                                    evaluate_survivor_candidate(
                                                                                        root_rec,
                                                                                        offset,
                                                                                        z_tiered,
                                                                                        prefix.n_l,
                                                                                        prefix.s_l,
                                                                                        min_suffix_prime,
                                                                                        &mut local_pruned,
                                                                                        &mut candidates_to_factor,
                                                                                        reporter,
                                                                                    );
                                                                                }
                                                                            }
                                                                        }

                                                                        drain_candidates_to_factor(
                                                                            &mut candidates_to_factor,
                                                                            prefix.n_l,
                                                                            sigma_cache,
                                                                            min_suffix_prime,
                                                                            trial_sieve,
                                                                            &mut local_pruned,
                                                                            reporter,
                                                                        );

                                                                        root_rec.advance(tile_len);
                                                                        tile_offset += tile_len;
                                                                    }
                                                                },
                                                            );
                                                        },
                                                    );
                                                });
                                            } else {
                                                let mut z = z_start;
                                                for offset in 0..chunk_size {
                                                    if offset > 0 {
                                                        z += step_z;
                                                    }

                                                    debug_assert!(
                                                        (z.to_le_bytes()[0] & 1) == 1
                                                            && z <= z_max,
                                                        "Odd-only progression invariant violated: z={}, z_max={}",
                                                        z,
                                                        z_max
                                                    );

                                                    if !illegal_z_valuations.is_empty()
                                                        && is_rejected_direct(
                                                            z,
                                                            illegal_z_valuations,
                                                        )
                                                    {
                                                        local_pruned += 1;
                                                        continue;
                                                    }

                                                    let z_tiered = z.as_uint();

                                                    if has_prime_factor_in_slice(
                                                        z_tiered,
                                                        &prefix.factors,
                                                    ) {
                                                        continue;
                                                    }

                                                    if let Some(min_p) = min_suffix_prime {
                                                        if has_small_prime_factor_le(
                                                            z_tiered, min_p,
                                                        ) {
                                                            local_pruned += 1;
                                                            continue;
                                                        }
                                                    }

                                                    evaluate_survivor_candidate(
                                                        root_rec,
                                                        offset,
                                                        z_tiered,
                                                        prefix.n_l,
                                                        prefix.s_l,
                                                        min_suffix_prime,
                                                        &mut local_pruned,
                                                        &mut candidates_to_factor,
                                                        reporter,
                                                    );
                                                }
                                                drain_candidates_to_factor(
                                                    &mut candidates_to_factor,
                                                    prefix.n_l,
                                                    sigma_cache,
                                                    min_suffix_prime,
                                                    trial_sieve,
                                                    &mut local_pruned,
                                                    reporter,
                                                );
                                                root_rec.advance(chunk_size);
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
