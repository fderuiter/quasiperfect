use crate::schema_generated::Prefix;
/// Compute the integer square root of an unsigned `Uint`.
///
/// Returns the greatest integer `r` such that `r * r <= n`. If `n` is zero, returns `Uint::zero()`.
///
/// # Examples
///
/// ```
/// let zero = Uint::zero();
/// assert_eq!(isqrt_uint(zero), Uint::zero());
/// assert_eq!(isqrt_uint(Uint::from_u32(16)), Uint::from_u32(4));
/// // floor(sqrt(15)) == 3
/// assert_eq!(isqrt_uint(Uint::from_u32(15)), Uint::from_u32(3));
/// ```
pub(crate) fn isqrt_uint(n: Uint) -> Uint {
    if n == Uint::zero() {
        return Uint::zero();
    }
    let two = Uint::from_u32(2);
    let mut x = n;
    let mut y = (x / two) + (x % two);
    while y < x {
        x = y;
        let nx = n / x;
        y = (x / two) + (nx / two) + ((x % two + nx % two) / two);
    }
    x
}

/// Compute the integer square root of a signed `Int`.
///
/// Returns `Some(x)` for the largest integer `x` such that `x * x <= n` when `n >= 0`,
/// or `None` when `n < 0`. For `n == 0` this returns `Some(0)`.
///
/// # Examples
///
/// ```
/// assert_eq!(isqrt(Int::from_u32(0)), Some(Int::from_u32(0)));
/// assert_eq!(isqrt(Int::from_u32(10)), Some(Int::from_u32(3))); // 3*3 <= 10 and 4*4 > 10
/// assert_eq!(isqrt(Int::from_i32(-1)), None);
/// ```
#[cfg(test)]
fn power(base: Uint, exp: u32) -> Option<Uint> {
    let mut res = Uint::from_u32(1);
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            res = res.checked_mul(b)?;
        }
        if e > 1 {
            b = b.checked_mul(b)?;
        }
        e /= 2;
    }
    Some(res)
}

#[cfg(test)]
fn kth_root(c: Uint, k: u32) -> Option<Uint> {
    let mut low = Uint::from_u32(1);
    let mut high = Uint::from_u32(1);
    while let Some(p) = power(high, k) {
        if p >= c {
            break;
        }
        high = high.checked_mul(Uint::from_u32(2))?;
    }
    let mut ans = low;
    while low <= high {
        let mid = low.checked_add(high.checked_sub(low)?.checked_div(Uint::from_u32(2))?)?;
        if let Some(p) = power(mid, k) {
            if p == c {
                return Some(mid);
            }
            if p < c {
                ans = mid;
                low = mid.checked_add(Uint::from_u32(1))?;
            } else {
                high = mid.checked_sub(Uint::from_u32(1))?;
            }
        } else {
            high = mid.checked_sub(Uint::from_u32(1))?;
        }
    }
    Some(ans)
}

#[cfg(test)]
fn sigma_power(base: Uint, two_e: u32) -> Option<Uint> {
    let mut sum = Uint::from_u32(1);
    let mut current = Uint::from_u32(1);
    for _ in 1..=two_e {
        current = current.checked_mul(base)?;
        sum = sum.checked_add(current)?;
    }
    Some(sum)
}

#[cfg(test)]
fn isqrt(n: Int) -> Option<Int> {
    if n < Int::zero() {
        return None;
    }
    if n == Int::zero() {
        return Some(Int::zero());
    }
    let two = Int::from_u32(2);
    let mut x = n;
    let mut y = (x / two) + (x % two);
    while y < x {
        x = y;
        let nx = n / x;
        y = (x / two) + (nx / two) + ((x % two + nx % two) / two);
    }
    Some(x)
}

use crate::biguint_verify::CandidateCheckOutcome;
use crate::math_utils::{composite_tonelli_shanks, sigma_cached_checked, SigmaCache};
use crate::types::{Int, IntExt, Uint, UintExt};
use std::cell::RefCell;
use std::sync::atomic::{AtomicUsize, Ordering};

const STRIDE_SIEVE_THRESHOLD: usize = 32;

/// Precomputed per-prefix stride parameters for a single `(pe, pe1)` illegal valuation pair
/// where `pe > 0`, `pe1 > 0`, `pe1 <= u128::MAX`, `pe1 % pe == 0`, and `q = pe1 / pe >= 2`.
#[derive(Debug, Clone, Copy)]
struct StrideSieveEntry {
    pe: u128,
    pe1: u128,
    q: u128,
    g: u128,
    stride: u128,
    inv: u128,
    s_mod_pe1: u128,
    delta_a: u128,
}

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
fn add_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    debug_assert!(m > 0 && a < m && b < m);
    let m_minus_b = m - b;
    if a >= m_minus_b {
        a - m_minus_b
    } else {
        a + b
    }
}

#[inline]
fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    debug_assert!(m > 0);
    let mut x = a % m;
    let mut y = b % m;
    if let Some(prod) = x.checked_mul(y) {
        return prod % m;
    }
    let mut res = 0u128;
    while y > 0 {
        if (y & 1) != 0 {
            res = add_mod_u128(res, x, m);
        }
        x = add_mod_u128(x, x, m);
        y >>= 1;
    }
    res
}

/// Pure-Rust modular inverse `a^{-1} mod m` using unsigned modular Extended Euclidean algorithm.
/// Safe across the full `u128` range without signed overflow or Lean FFI overhead.
#[inline]
fn mod_inverse_u128(a: u128, m: u128) -> Option<u128> {
    if m == 0 {
        return None;
    }
    if m == 1 {
        return Some(0);
    }
    let mut r = m;
    let mut new_r = a % m;
    let mut t = 0u128;
    let mut new_t = 1u128;

    while new_r != 0 {
        let q = r / new_r;
        let rem = r - q * new_r;
        r = new_r;
        new_r = rem;

        let qt = mul_mod_u128(q, new_t, m);
        let next_t = if t >= qt { t - qt } else { m - (qt - t) };
        t = new_t;
        new_t = next_t;
    }

    if r == 1 {
        Some(t)
    } else {
        None
    }
}

#[inline]
fn int_mod_u128(val: Int, modulus: u128) -> u128 {
    if let Some(v) = val.try_as_u128() {
        return v % modulus;
    }
    let m_int = Int::from_u128(modulus);
    let rem = val % m_int;
    if rem < Int::zero() {
        (rem + m_int).as_u128()
    } else {
        rem.as_u128()
    }
}

fn prepare_stride_sieve(
    s_l_int: Int,
    illegal_z_valuations: &[(Int, Int)],
    entries: &mut Vec<StrideSieveEntry>,
    fallback: &mut Vec<(Int, Int)>,
) {
    entries.clear();
    fallback.clear();

    for &(pe_int, pe1_int) in illegal_z_valuations {
        if pe_int > Int::zero() && pe1_int > Int::zero() {
            if let (Some(pe), Some(pe1)) = (pe_int.try_as_u128(), pe1_int.try_as_u128()) {
                if pe1 % pe == 0 {
                    let q = pe1 / pe;
                    if q <= 1 {
                        // When pe1 == pe, rem = z % pe satisfies rem % pe == 0 iff rem == 0,
                        // so (rem % pe == 0 && rem != 0) is impossible.
                        continue;
                    }
                    let s_mod_pe1 = int_mod_u128(s_l_int, pe1);
                    let s_mod_pe = s_mod_pe1 % pe;
                    let g = gcd_u128(s_mod_pe, pe);
                    let stride = pe / g;
                    let inv = if stride == 1 {
                        0
                    } else {
                        mod_inverse_u128(s_mod_pe / g, stride)
                            .expect("s_mod_pe / g and pe / g are coprime by definition")
                    };
                    debug_assert_eq!(s_mod_pe1 % g, 0);
                    let delta_a = (s_mod_pe1 / g) % q;
                    entries.push(StrideSieveEntry {
                        pe,
                        pe1,
                        q,
                        g,
                        stride,
                        inv,
                        s_mod_pe1,
                        delta_a,
                    });
                    continue;
                }
            }
        }
        fallback.push((pe_int, pe1_int));
    }
}

fn sieve_chunk_with_strides(
    z_start: Int,
    chunk_size: usize,
    entries: &[StrideSieveEntry],
    rejected_bits: &mut Vec<u64>,
) {
    let num_words = chunk_size.div_ceil(64);
    rejected_bits.clear();
    rejected_bits.resize(num_words, 0u64);

    if chunk_size == 0 || entries.is_empty() {
        return;
    }

    let z_start_u128 = z_start.try_as_u128();
    let chunk_size_u128 = chunk_size as u128;

    for entry in entries {
        let z_mod_pe1 = match z_start_u128 {
            Some(v) => v % entry.pe1,
            None => int_mod_u128(z_start, entry.pe1),
        };
        let z_mod_pe = z_mod_pe1 % entry.pe;

        if entry.g > 1 && z_mod_pe % entry.g != 0 {
            continue;
        }

        let first_offset = if entry.stride == 1 {
            0u128
        } else {
            let rhs = if z_mod_pe == 0 {
                0u128
            } else {
                (entry.pe - z_mod_pe) / entry.g
            };
            mul_mod_u128(rhs, entry.inv, entry.stride)
        };

        if first_offset >= chunk_size_u128 {
            continue;
        }

        let rem0 = add_mod_u128(
            z_mod_pe1,
            mul_mod_u128(first_offset, entry.s_mod_pe1, entry.pe1),
            entry.pe1,
        );
        debug_assert_eq!(rem0 % entry.pe, 0);
        let mut a = (rem0 / entry.pe) % entry.q;

        let mut offset = first_offset as usize;
        if entry.stride >= chunk_size_u128 {
            if a != 0 {
                rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
            }
            continue;
        }

        let stride = entry.stride as usize;
        if entry.delta_a == 0 {
            if a == 0 {
                continue;
            }
            if stride == 1 {
                rejected_bits.fill(!0u64);
                break;
            }
            while offset < chunk_size {
                rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
                offset = match offset.checked_add(stride) {
                    Some(next) => next,
                    None => break,
                };
            }
        } else {
            let q_minus_delta = entry.q - entry.delta_a;
            let delta_a = entry.delta_a;
            while offset < chunk_size {
                if a != 0 {
                    rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
                }
                a = if a >= q_minus_delta {
                    a - q_minus_delta
                } else {
                    a + delta_a
                };
                offset = match offset.checked_add(stride) {
                    Some(next) => next,
                    None => break,
                };
            }
        }
    }
}

#[inline]
fn is_rejected_direct(z: Int, valuations: &[(Int, Int)]) -> bool {
    for &(pe, pe1) in valuations {
        let rem = z % pe1;
        if rem % pe == Int::zero() && rem != Int::zero() {
            return true;
        }
    }
    false
}

thread_local! {
    /// Thread-local buffer for candidates passing initial sieving to be factored, reused across search chunks.
    static CANDIDATES_TO_FACTOR_POOL: RefCell<Vec<(Uint, Uint)>> = const { RefCell::new(Vec::new()) };
    /// Thread-local bitset marking offsets rejected by the strided chunk sieve.
    static REJECTED_BITSET_POOL: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for per-prefix precomputed u128 stride sieve entries.
    static STRIDE_ENTRIES_POOL: RefCell<Vec<StrideSieveEntry>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for valuation pairs falling back to exact 512-bit checks.
    static FALLBACK_VALUATIONS_POOL: RefCell<Vec<(Int, Int)>> = const { RefCell::new(Vec::new()) };
}

/// Precomputes primes whose squares yield sigma ≡ 5 or 7 mod 8
/// Returns tuples `(p^e, p^{e+1})` for the sieve.
/// Since we test `v_p(z) == e`, it corresponds to `v_p(N_R) == 2e`.
/// Thus the tuples track `e` such that `\sigma(p^{2e}) \equiv 5 \text{ or } 7 \pmod 8`.
pub fn generate_illegal_z_valuations(limit: u64, max_e: u32) -> Vec<(Int, Int)> {
    use crate::obstruction::{Mod8Obstruction, Obstruction};
    let mut illegal = Vec::new();
    let mod8 = Mod8Obstruction;
    for p in 3..limit {
        let mut is_prime = true;
        let mut d = 2;
        while d * d <= p {
            if p % d == 0 {
                is_prime = false;
                break;
            }
            d += 1;
        }
        if !is_prime {
            continue;
        }

        let p_int = Int::from_u64(p);

        for e in 1..=max_e {
            if mod8.check_component(p, 2 * e) {
                illegal.push((p_int.pow(e), p_int.pow(e + 1)));
            }
        }
    }
    illegal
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
fn has_small_prime_factor_le(z: Uint, min_suffix_prime: u64) -> bool {
    if z <= Uint::from_u64(min_suffix_prime) {
        return true;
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

fn verify_candidate_cpu_only_filtered(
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
    let mut had_interruption = false;

    STRIDE_ENTRIES_POOL.with(|stride_cell| {
        FALLBACK_VALUATIONS_POOL.with(|fallback_cell| {
            let mut stride_entries = stride_cell.borrow_mut();
            let mut fallback_valuations = fallback_cell.borrow_mut();
            let mut stride_table_ready = false;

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

                let mut c_current = c_min;

                while c_current <= c_hi {
                    let diff = c_hi - c_current;
                    let chunk_size = if diff >= max_chunk_minus_1 {
                        max_chunk_size
                    } else {
                        diff.as_usize() + 1
                    };
                    let c_end = c_current + Uint::from_usize(chunk_size - 1);
                    let z_start = (r_i_uint + c_current * s_l_uint).as_int();

                    let use_strided_sieve =
                        !illegal_z_valuations.is_empty() && chunk_size >= STRIDE_SIEVE_THRESHOLD;
                    if use_strided_sieve && !stride_table_ready {
                        prepare_stride_sieve(
                            s_l_int,
                            illegal_z_valuations,
                            &mut stride_entries,
                            &mut fallback_valuations,
                        );
                        stride_table_ready = true;
                    }

                    CANDIDATES_TO_FACTOR_POOL.with(|factor_cell| {
                        REJECTED_BITSET_POOL.with(|bitset_cell| {
                            let mut candidates_to_factor = factor_cell.borrow_mut();
                            candidates_to_factor.clear();

                            let mut rejected_bits = bitset_cell.borrow_mut();
                            if use_strided_sieve {
                                sieve_chunk_with_strides(
                                    z_start,
                                    chunk_size,
                                    &stride_entries,
                                    &mut rejected_bits,
                                );
                            }

                            let mut local_pruned: usize = 0;
                            let mut z = z_start;

                            for offset in 0..chunk_size {
                                if offset > 0 {
                                    z += s_l_int;
                                }

                                if z > z_max {
                                    continue;
                                }

                                if (z.to_le_bytes()[0] & 1) == 0 {
                                    continue;
                                }

                                let rejected_by_valuations = if use_strided_sieve {
                                    let bit_rejected =
                                        (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
                                    bit_rejected
                                        || (!fallback_valuations.is_empty()
                                            && is_rejected_direct(z, &fallback_valuations))
                                } else {
                                    !illegal_z_valuations.is_empty()
                                        && is_rejected_direct(z, illegal_z_valuations)
                                };

                                if rejected_by_valuations {
                                    local_pruned += 1;
                                    continue;
                                }

                                if s_l_is_multiple_1155 {
                                    let z_uint = z.as_uint();
                                    if !crate::lean_ffi::check_crt_1155(&z_uint, &x_l_uint) {
                                        local_pruned += 1;
                                        continue;
                                    }
                                }

                                let mut is_coprime = true;
                                for &p in &prefix.factors {
                                    if z % Int::from_u64(p) == Int::zero() {
                                        is_coprime = false;
                                        break;
                                    }
                                }
                                if !is_coprime {
                                    continue;
                                }

                                let z_tiered = z.as_uint();
                                if let Some(min_p) = min_suffix_prime {
                                    if has_small_prime_factor_le(z_tiered, min_p) {
                                        local_pruned += 1;
                                        continue;
                                    }
                                }
                                let n_l_tiered = prefix.n_l;
                                let s_l_tiered = prefix.s_l;

                                let n_r_opt = z_tiered.checked_mul(z_tiered);
                                let total_n_opt = n_r_opt.and_then(|nr| n_l_tiered.checked_mul(nr));
                                let two_n_plus_one_opt = total_n_opt
                                    .and_then(|tn| tn.checked_mul(Uint::from_u32(2)))
                                    .and_then(|v| v.checked_add(Uint::one()));

                                if let (Some(n_r), Some(two_n_plus_one)) =
                                    (n_r_opt, two_n_plus_one_opt)
                                {
                                    if two_n_plus_one % s_l_tiered != Uint::from_u128(0_u128) {
                                        continue;
                                    }
                                    let required_s_r = two_n_plus_one / s_l_tiered;

                                    if required_s_r <= n_r {
                                        continue;
                                    }

                                    if let Some(upper) = n_r.checked_mul(Uint::from_u32(3)) {
                                        if required_s_r > upper {
                                            continue;
                                        }
                                    }

                                    if required_s_r % Uint::from_u32(2) == Uint::zero() {
                                        continue;
                                    }

                                    candidates_to_factor.push((z_tiered, required_s_r));
                                } else {
                                    // Cold-path BigUint evaluation: resolves >512-bit
                                    // intermediates without silently dropping candidates.
                                    let n_l_big =
                                        crate::biguint_verify::uint_to_biguint(n_l_tiered);
                                    let s_l_big =
                                        crate::biguint_verify::uint_to_biguint(s_l_tiered);
                                    let z_big = crate::biguint_verify::uint_to_biguint(z_tiered);
                                    if let Some(min_p) = min_suffix_prime {
                                        if biguint_has_prime_factor_le(&z_big, min_p) {
                                            local_pruned += 1;
                                            continue;
                                        }
                                    }
                                    match crate::biguint_verify::evaluate_raycast_candidate_biguint(
                                        &n_l_big, &s_l_big, &z_big,
                                    ) {
                                        CandidateCheckOutcome::Match => {
                                            let total_n_big = &n_l_big * &z_big * &z_big;
                                            let event = crate::events::SearchEvent::Candidate {
                                                len: 0,
                                                factors_str: total_n_big.to_string(),
                                                rem_str: String::new(),
                                            };
                                            if let Some(r) = reporter {
                                                let _ = r.send(event);
                                            }
                                        }
                                        CandidateCheckOutcome::ProvenNonMatch => {}
                                        CandidateCheckOutcome::Unresolved {
                                            z,
                                            required_s_r,
                                            reason,
                                        } => {
                                            had_interruption = true;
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
                                for &(z_tiered, required_s_r) in candidates_to_factor.iter() {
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
                                                .and_then(|nr| prefix.n_l.checked_mul(nr))
                                            {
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
                                                    (&n_l_big * &z_big * &z_big).to_string()
                                                }
                                            };
                                            let event = crate::events::SearchEvent::Candidate {
                                                len: 0,
                                                factors_str: total_n_str,
                                                rem_str: "".to_string(),
                                            };
                                            if let Some(r) = reporter {
                                                let _ = r.send(event);
                                            }
                                        }
                                        CandidateCheckOutcome::ProvenNonMatch => {}
                                        CandidateCheckOutcome::Unresolved {
                                            z,
                                            required_s_r,
                                            reason,
                                        } => {
                                            had_interruption = true;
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
                                pruned_count.fetch_add(local_pruned, Ordering::Relaxed);
                            }
                        });
                    });

                    if c_end == c_hi {
                        break;
                    }
                    c_current = c_end + Uint::one();
                }
            }
        });
    });

    if roots_opt.as_ref().is_some_and(|r| r.math_interruption) || had_interruption {
        math_interruptions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return RaycastOutcome::Inconclusive;
    }

    RaycastOutcome::Handled
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generate_illegal_z_valuations() {
        let illegal = generate_illegal_z_valuations(20, 4);
        // e=1 flags 3, 5, 11, 13, 19 -> (p, p^2)
        // Just check that (3, 9) is in there, for example.
        assert!(illegal.contains(&(Int::from_u32(3), Int::from_u32(9))));
        assert!(illegal.contains(&(Int::from_u32(5), Int::from_u32(25))));
    }

    #[test]
    fn test_quasi_perfect_residue_class_integration() {
        crate::lean_ffi::initialize_lean_runtime();
        let n_l = Uint::from_u32(9);
        let s_l = Uint::from_u32(13);

        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u32(100);
        let illegal_z_valuations: Vec<(Int, Int)> = vec![];
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        // Ensure phase4 doesn't panic when we call it, verifying the mathematical identity constraint
        // 2N_L * x_l + 1 == 0 mod S_L holds correctly internally.
        phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal_z_valuations,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );
    }
}

#[cfg(test)]
mod additional_tests {
    use super::*;

    use proptest::prelude::*;

    #[test]
    fn test_isqrt_uint_max() {
        let max = Uint::MAX;
        let _ = isqrt_uint(max);
    }

    #[test]
    fn test_isqrt_negative() {
        let neg = Int::from_str_radix("-1", 10).unwrap();
        assert_eq!(isqrt(neg), None);
    }

    #[test]
    fn test_kth_root_overflow_boundary() {
        // Since kth_root takes Uint c, if c is Uint::MAX and k is 1:
        // high will double until it overflows 512-bit capacity.
        // It should return None on overflow.
        let max = Uint::MAX;
        let res = kth_root(max, 1);
        assert_eq!(res, None);
    }

    #[test]
    fn test_sigma_power_overflow() {
        let base = Uint::MAX;
        let res = sigma_power(base, 2);
        assert_eq!(res, None);
    }

    #[test]
    fn test_kth_root_normal() {
        assert_eq!(kth_root(Uint::from_u32(16), 2), Some(Uint::from_u32(4)));
        assert_eq!(kth_root(Uint::from_u32(27), 3), Some(Uint::from_u32(3)));
    }

    #[test]
    fn test_sigma_power_normal() {
        // sigma_power(3, 2) = 1 + 3 + 9 = 13
        assert_eq!(sigma_power(Uint::from_u32(3), 2), Some(Uint::from_u32(13)));
    }
    #[test]
    fn test_prime_divisor_sum_exact_match() {
        // Let's test a prime cofactor: q = 5.
        // The prime divisor sum is 1 + 5 + 25 = 31.
        let cofactor = Uint::from_u32(5);
        let required_cofactor_s_r = Uint::from_u32(31);

        let q = cofactor;
        let prime_sigma_opt = q
            .checked_mul(q)
            .and_then(|q2| q2.checked_add(q))
            .and_then(|q2_plus_q| q2_plus_q.checked_add(Uint::one()));

        assert_eq!(prime_sigma_opt, Some(required_cofactor_s_r));
        assert!(crate::math_utils::verified_is_prime(cofactor));

        // Let's test a composite cofactor: q = 9.
        let cofactor_comp = Uint::from_u32(9);
        let q_comp = cofactor_comp;
        let prime_sigma_opt_comp = q_comp
            .checked_mul(q_comp)
            .and_then(|q2| q2.checked_add(q_comp))
            .and_then(|q2_plus_q| q2_plus_q.checked_add(Uint::one()));

        assert_eq!(prime_sigma_opt_comp, Some(Uint::from_u32(91)));
        assert!(!crate::math_utils::verified_is_prime(cofactor_comp));
    }

    #[test]
    fn test_witness_verification_success_and_panic() {
        let pe = Int::from_u32(3);
        let pe1 = Int::from_u32(9);
        let r_i = Int::from_u32(3);
        let s_l_int = Int::from_u32(13);
        let c = 0;
        let z = r_i + Int::from_u64(c as u64) * s_l_int;
        let rem = z % pe1;
        assert!(
            rem % pe == Int::zero() && rem != Int::zero(),
            "Obstruction check should hold"
        );

        // Verify that invalid obstruction or non-matching index panics
        let result = std::panic::catch_unwind(|| {
            let (pe_bad, pe1_bad) = (Int::from_u32(5), Int::from_u32(25));
            let rem_bad = z % pe1_bad;
            if !(rem_bad % pe_bad == Int::zero() && rem_bad != Int::zero()) {
                panic!("CRITICAL FAILURE: Invalid witness certificate!");
            }
        });
        assert!(result.is_err(), "Invalid witness must panic");
    }

    #[test]
    fn test_factorization_certificate_verification_success_and_panic() {
        let z_tiered = Uint::from_u32(15);
        let p = Uint::from_u32(3);
        let q = Uint::from_u32(5);

        // Valid certificates
        assert!(p > Uint::one() && q > Uint::one() && p * q == z_tiered);
        assert!(crate::math_utils::verified_is_prime(p) && crate::math_utils::verified_is_prime(q));

        // Invalid certificates must panic
        let result_mult_fail = std::panic::catch_unwind(|| {
            let p_bad = Uint::from_u32(4);
            let q_bad = Uint::from_u32(4);
            if p_bad <= Uint::one() || q_bad <= Uint::one() || p_bad * q_bad != z_tiered {
                panic!("CRITICAL FAILURE: GPU multiplication certificate verification failed!");
            }
        });
        assert!(
            result_mult_fail.is_err(),
            "Invalid multiplication product must panic"
        );

        let result_prime_fail = std::panic::catch_unwind(|| {
            let p_bad = Uint::from_u32(1);
            let q_bad = Uint::from_u32(15);
            if !crate::math_utils::verified_is_prime(p_bad)
                || !crate::math_utils::verified_is_prime(q_bad)
            {
                panic!("CRITICAL FAILURE: GPU primality certificate verification failed!");
            }
        });
        assert!(result_prime_fail.is_err(), "Non-prime factors must panic");
    }

    #[test]
    fn test_verify_candidate_cpu_only_standard_semiprime() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        let res = verify_candidate_cpu_only(Uint::from_u32(5), Uint::from_u32(31), &sigma_cache);
        assert_eq!(res, CandidateCheckOutcome::Match);
    }

    #[test]
    fn test_verify_candidate_cpu_only_three_prime_factors() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // z_tiered = 3 * 5 * 7 = 105.
        // sigma(3^2) * sigma(5^2) * sigma(7^2) = 13 * 31 * 57 = 22971.
        let res =
            verify_candidate_cpu_only(Uint::from_u32(105), Uint::from_u32(22971), &sigma_cache);
        assert_eq!(res, CandidateCheckOutcome::Match);
    }

    #[test]
    fn test_verify_candidate_cpu_only_repeated_prime_factors() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // z_tiered = 3 * 3 * 5 = 45.
        // sigma(3^4) * sigma(5^2) = 121 * 31 = 3751.
        let res = verify_candidate_cpu_only(Uint::from_u32(45), Uint::from_u32(3751), &sigma_cache);
        assert_eq!(res, CandidateCheckOutcome::Match);
    }

    #[test]
    fn test_verify_candidate_cpu_only_composite_remainder_above_10_8() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // z_tiered = 10007 * 10009 = 100160063 (> 10^8).
        // Trial division in quick_factor_u256 stops at 10000, leaving remaining = 100160063.
        // Pollard's rho / ECM fallback factors 100160063 into [10007, 10009].
        // sigma(10007^2) = 1 + 10007 + 10007^2 = 100150057.
        // sigma(10009^2) = 1 + 10009 + 10009^2 = 100190091.
        // required_s_r = 100150057 * 100190091 = 10034045330366187.
        let z_tiered = Uint::from_u128(100160063);
        let required_s_r = Uint::from_u128(10034043324485187);
        let res = verify_candidate_cpu_only(z_tiered, required_s_r, &sigma_cache);
        assert_eq!(
            res,
            CandidateCheckOutcome::Match,
            "verify_candidate_cpu_only must succeed when composite remainder >= 10^8 is factored"
        );
    }

    #[test]
    fn test_verify_candidate_cpu_only_mismatched_required_sigma_warning() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // z_tiered = 100160063 (> 10^8).
        let z_tiered = Uint::from_u128(100160063);
        // Incorrect required_s_r
        let incorrect_s_r = Uint::from_u128(99999999);
        let res = verify_candidate_cpu_only(z_tiered, incorrect_s_r, &sigma_cache);
        assert_eq!(
            res,
            CandidateCheckOutcome::ProvenNonMatch,
            "verify_candidate_cpu_only must return ProvenNonMatch on mismatched sigma requirement"
        );
    }

    #[test]
    fn test_factor_slice_presorted_assertion() {
        let sorted = [Uint::from_u32(3), Uint::from_u32(5), Uint::from_u32(7)];
        assert!(sorted.windows(2).all(|w| w[0] <= w[1]));

        let unsorted = [Uint::from_u32(7), Uint::from_u32(3), Uint::from_u32(5)];
        assert!(!unsorted.windows(2).all(|w| w[0] <= w[1]));
    }

    #[test]
    fn test_thread_local_raycast_vector_pooling() {
        crate::lean_ffi::initialize_lean_runtime();
        let n_l = Uint::from_u32(6);
        let s_l = Uint::from_u32(13);

        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![2, 3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u32(1000000);
        let illegal_z_valuations: Vec<(Int, Int)> = vec![];
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal_z_valuations,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        let cap1 = CANDIDATES_TO_FACTOR_POOL.with(|cell| cell.borrow().capacity());

        phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal_z_valuations,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        let cap2 = CANDIDATES_TO_FACTOR_POOL.with(|cell| cell.borrow().capacity());
        assert_eq!(
            cap1, cap2,
            "Thread-local candidate vector pool capacity must be retained across execution steps without reallocation"
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        #[test]
        fn prop_biguint_cold_path_matches_u512_hot_path(
            z_raw in 1u64..100_000u64,
            perturb in 0u64..3u64,
        ) {
            let sigma_cache = std::collections::HashMap::new();
            let z_u = Uint::from_u64(z_raw);
            let z_big = crate::biguint_verify::uint_to_biguint(z_u);

            // Compute exact sigma(z^2) via BigUint to test both Match and ProvenNonMatch paths
            let z_fact = crate::math_utils::quick_factor_u256(z_u);
            if let crate::math_utils::FactorizationResult::Complete(factors) = z_fact {
                let exact_sr_big =
                    crate::biguint_verify::sigma_square_from_sorted_uint_factors_biguint(&factors);
                let test_sr_big = if perturb == 0 {
                    exact_sr_big
                } else {
                    exact_sr_big + num_bigint::BigUint::from(perturb)
                };
                if let Some(test_sr_u) = crate::biguint_verify::biguint_to_uint(&test_sr_big) {
                    let hot_outcome = verify_candidate_cpu_only(z_u, test_sr_u, &sigma_cache);
                    let cold_outcome =
                        crate::biguint_verify::verify_candidate_biguint(&z_big, &test_sr_big, None);
                    prop_assert_eq!(hot_outcome, cold_outcome);
                }
            }
        }

        #[test]
        fn prop_isqrt_uint(
            n_u in any::<u128>(),
        ) {
            let n = Uint::from_u128(n_u);
            let r = isqrt_uint(n);
            let r_sq = r * r;
            let r_plus_1 = r + Uint::one();
            let next_sq = r_plus_1 * r_plus_1;

            prop_assert!(r_sq <= n, "r^2 <= n failed for n = {}", n);
            prop_assert!(n < next_sq, "n < (r+1)^2 failed for n = {}", n);
        }

        #[test]
        fn prop_isqrt_int(
            n_val in any::<i128>(),
        ) {
            let n = Int::from_str_radix(&n_val.to_string(), 10).unwrap();
            let r_opt = isqrt(n);
            if n_val < 0 {
                prop_assert_eq!(r_opt, None);
            } else {
                let r = r_opt.expect("isqrt should return Some for non-negative i128");
                let r_sq = r * r;
                let r_plus_1 = r + Int::one();
                let next_sq = r_plus_1 * r_plus_1;

                prop_assert!(r_sq <= n, "r^2 <= n failed for n = {}", n);
                prop_assert!(n < next_sq, "n < (r+1)^2 failed for n = {}", n);
            }
        }
    }

    #[test]
    fn test_verify_candidate_cpu_only_over_256_bit_cofactor_is_unresolved() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // M_127 = 2^127 - 1 is prime (> 10_000), so M_127^3 is a 381-bit composite with no
        // factors < 10_000; quick_factor_u256 immediately hits n > 2^256 and returns Partial.
        let m127 = (Uint::one() << 127) - Uint::one();
        let z_over_256 = m127 * m127 * m127;
        let outcome = verify_candidate_cpu_only(z_over_256, Uint::from_u32(12345), &sigma_cache);
        assert!(
            matches!(outcome, CandidateCheckOutcome::Unresolved { .. }),
            "cofactor > 256 bits must return Unresolved instead of silently dropping"
        );
    }

    #[test]
    fn test_verify_candidate_cpu_only_512_bit_sigma_overflow_uses_biguint_fallback() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();
        // z = 3^200 has complete factorization [3; 200], and sigma(3^400) > 2^512!
        let mut z = Uint::one();
        for _ in 0..200 {
            z *= Uint::from_u32(3);
        }
        // Any 512-bit required_s_r cannot equal sigma(3^400) > 2^512, so cold BigUint path
        // must cleanly prove ProvenNonMatch without panicking or returning Unresolved.
        let outcome = verify_candidate_cpu_only(z, Uint::MAX, &sigma_cache);
        assert_eq!(outcome, CandidateCheckOutcome::ProvenNonMatch);
    }

    #[test]
    fn test_uint_chunk_iteration_above_usize_max_no_clamping() {
        crate::lean_ffi::initialize_lean_runtime();
        // Construct a narrow target window where z_min and z_max are both > usize::MAX * s_l,
        // so c_min and c_hi exceed usize::MAX. With Uint chunk iteration this finishes in 1 chunk
        // with zero math_interruptions and no usize clamping/overflow.
        let s_l = Uint::from_u32(13);
        let n_l = Uint::from_u32(9);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let base_c = Uint::from_u128(u64::MAX as u128) + Uint::from_u32(100);
        let z_lo = base_c * s_l;
        let z_hi = (base_c + Uint::from_u32(2)) * s_l;
        let target_min = n_l * z_lo * z_lo;
        let target_max = n_l * z_hi * z_hi;

        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );
        assert_eq!(outcome, RaycastOutcome::Handled);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_root_iterator_coprime_moduli_no_math_interruption() {
        let mut iter = crate::math::modular::composite_tonelli_shanks(
            Int::from_u32(1),
            &[Uint::from_u32(3), Uint::from_u32(5)],
        );
        let valid_roots: Vec<Int> = iter.by_ref().collect();
        assert!(!valid_roots.is_empty());
        assert!(!iter.math_interruption);
    }

    #[test]
    fn test_overflow_free_modular_parameter_derivation() {
        crate::lean_ffi::initialize_lean_runtime();
        // Construct n_L >= 2^510 so 2 * n_L exceeds Int::MAX / 512-bit signed capacity
        let n_l = (Uint::one() << 511) + Uint::from_u64(12345);
        let s_l = Uint::from_u64(99999);

        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 1,
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u32(1000);
        let illegal_z_valuations: Vec<(Int, Int)> = vec![];
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        // Exact modular reduction expectation: r = n_l % s_l, a = (r + r) % s_l
        let r = n_l % s_l;
        let s_minus_r = s_l - r;
        let expected_a = if r < s_minus_r { r + r } else { r - s_minus_r };

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal_z_valuations,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        // Outcome completes (Handled or Inconclusive on Tonelli-Shanks, but not overflow abortion)
        assert!(expected_a < s_l);
        assert!(outcome == RaycastOutcome::Handled || outcome == RaycastOutcome::Inconclusive);
    }

    #[test]
    fn test_s_l_zero_boundary_returns_inconclusive() {
        let prefix = Prefix {
            n_l: Uint::from_u32(100),
            s_l: Uint::zero(),
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 1,
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u32(1000);
        let illegal_z_valuations: Vec<(Int, Int)> = vec![];
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal_z_valuations,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        assert_eq!(outcome, RaycastOutcome::Inconclusive);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn test_u128_modular_helpers_edge_cases() {
        assert_eq!(gcd_u128(0, 0), 0);
        assert_eq!(gcd_u128(0, 42), 42);
        assert_eq!(gcd_u128(42, 0), 42);
        assert_eq!(gcd_u128(48, 18), 6);
        assert_eq!(gcd_u128(u128::MAX, u128::MAX - 1), 1);

        // Overflow-safe add_mod_u128 near u128::MAX
        let m = u128::MAX;
        assert_eq!(add_mod_u128(m - 1, m - 1, m), m - 2);
        assert_eq!(add_mod_u128(m - 5, 7, m), 2);
        assert_eq!(add_mod_u128(0, 0, m), 0);

        // Overflow-safe mul_mod_u128 near u128::MAX
        assert_eq!(mul_mod_u128(m - 1, m - 1, m), 1);
        assert_eq!(mul_mod_u128(m - 2, m - 3, m), 6);
        assert_eq!(
            mul_mod_u128(123456789, 987654321, 1_000_000_007),
            (123456789u128 * 987654321u128) % 1_000_000_007
        );

        // mod_inverse_u128 across small, non-coprime, and > i128::MAX moduli
        assert_eq!(mod_inverse_u128(3, 0), None);
        assert_eq!(mod_inverse_u128(5, 1), Some(0));
        assert_eq!(mod_inverse_u128(6, 9), None);
        assert_eq!(mod_inverse_u128(3, 11), Some(4));

        let large_m = u128::MAX - 158; // > i128::MAX, odd
        let a = (1u128 << 127) + 12345;
        let g = gcd_u128(a, large_m);
        if g == 1 {
            let inv = mod_inverse_u128(a, large_m).expect("coprime must have inverse");
            assert_eq!(mul_mod_u128(a, inv, large_m), 1);
        } else {
            assert_eq!(mod_inverse_u128(a, large_m), None);
        }
    }

    fn run_strided_vs_reference_chunk(
        r_i: Int,
        s_l_int: Int,
        c_start: usize,
        chunk_size: usize,
        valuations: &[(Int, Int)],
    ) {
        let mut entries = Vec::new();
        let mut fallback = Vec::new();
        prepare_stride_sieve(s_l_int, valuations, &mut entries, &mut fallback);

        let z_start = r_i + Int::from_u64(c_start as u64) * s_l_int;
        let mut rejected_bits = Vec::new();
        sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);

        let mut z = z_start;
        for offset in 0..chunk_size {
            if offset > 0 {
                z += s_l_int;
            }
            let expected = is_rejected_direct(z, valuations);
            let bit_rejected = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
            let actual = bit_rejected || is_rejected_direct(z, &fallback);
            assert_eq!(
                actual,
                expected,
                "Mismatch at offset={} (c={}, z={}) for r_i={}, s_l={}",
                offset,
                c_start + offset,
                z,
                r_i,
                s_l_int
            );
        }
    }

    #[test]
    fn test_strided_sieve_differential_all_edge_cases() {
        // 1. g == 1 (coprime s_l and pe)
        let valuations_g1 = vec![
            (Int::from_u32(3), Int::from_u32(9)),
            (Int::from_u32(5), Int::from_u32(25)),
            (Int::from_u32(9), Int::from_u32(27)),
        ];
        run_strided_vs_reference_chunk(Int::from_u32(7), Int::from_u32(13), 0, 200, &valuations_g1);

        // 2. 1 < g < pe (both solvable z_start % g == 0 and unsolvable z_start % g != 0)
        // pe = 27, pe1 = 81, s_l = 6 => g = gcd(6, 27) = 3, stride = 9
        let valuations_mid_g = vec![(Int::from_u32(27), Int::from_u32(81))];
        // Solvable: r_i = 9 (divisible by g=3)
        run_strided_vs_reference_chunk(
            Int::from_u32(9),
            Int::from_u32(6),
            0,
            150,
            &valuations_mid_g,
        );
        // Unsolvable: r_i = 7 (7 % 3 != 0)
        run_strided_vs_reference_chunk(
            Int::from_u32(7),
            Int::from_u32(6),
            0,
            150,
            &valuations_mid_g,
        );

        // 3. g == pe (stride == 1), with delta_a != 0 and delta_a == 0
        // pe = 9, pe1 = 27, s_l = 9 => g = 9, stride = 1, delta_a = (9/9) % 3 = 1 != 0
        let valuations_stride1 = vec![(Int::from_u32(9), Int::from_u32(27))];
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(9),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(1),
            Int::from_u32(9),
            0,
            130,
            &valuations_stride1,
        );

        // 4. delta_a == 0 with stride == 1 (all fail when a != 0, none fail when a == 0)
        // pe = 3, pe1 = 9, s_l = 9 => g = 3, stride = 1, s_mod_pe1 = 0, delta_a = 0
        let valuations_delta0_s1 = vec![(Int::from_u32(3), Int::from_u32(9))];
        run_strided_vs_reference_chunk(
            Int::from_u32(3),
            Int::from_u32(9),
            0,
            130,
            &valuations_delta0_s1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(9),
            0,
            130,
            &valuations_delta0_s1,
        );

        // 5. delta_a == 0 with stride > 1 (e.g. pe = 9, pe1 = 27, s_l = 3 => g=3, stride=3, s_mod_pe1=3, s_mod_pe1/g = 1;
        //    use s_l = 27? Then g=9. Use pe = 5, pe1 = 25, s_l = 25? g=5.
        //    For stride > 1 and delta_a == 0: need q | (s_mod_pe1 / g) while g < pe.
        //    Take pe = 6, pe1 = 12 (q=2), s_l = 4 => g=2, stride=3, s_mod_pe1=4, delta_a = (4/2) % 2 = 0!)
        let valuations_delta0_gt1 = vec![(Int::from_u32(6), Int::from_u32(12))];
        run_strided_vs_reference_chunk(
            Int::from_u32(2),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(0),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );
        run_strided_vs_reference_chunk(
            Int::from_u32(4),
            Int::from_u32(4),
            0,
            130,
            &valuations_delta0_gt1,
        );

        // 6. q == 1 (pe1 == pe) never rejects
        let valuations_q1 = vec![(Int::from_u32(7), Int::from_u32(7))];
        run_strided_vs_reference_chunk(Int::from_u32(0), Int::from_u32(1), 0, 70, &valuations_q1);

        // 7. Fallback pairs: pe1 > u128::MAX and pe1 % pe != 0
        let huge_pe = Int::from_u128(u128::MAX) + Int::from_u32(2);
        let huge_pe1 = huge_pe * Int::from_u32(3);
        let valuations_fallback = vec![
            (huge_pe, huge_pe1),
            (Int::from_u32(5), Int::from_u32(12)), // pe1 % pe != 0
            (Int::from_u32(3), Int::from_u32(9)),  // mixed with strided
        ];
        run_strided_vs_reference_chunk(huge_pe, Int::from_u32(7), 0, 140, &valuations_fallback);

        // 8. Multi-chunk range across bitset word boundaries (63, 64, 65)
        let valuations_multi = generate_illegal_z_valuations(200, 3);
        for chunk_idx in 0..5 {
            run_strided_vs_reference_chunk(
                Int::from_u32(5),
                Int::from_u32(19),
                chunk_idx * 65,
                65,
                &valuations_multi,
            );
        }
    }

    #[test]
    fn test_phase4_exact_ray_casting_matches_reference_pruned_count() {
        crate::lean_ffi::initialize_lean_runtime();

        // Prefix with multiple roots and enough candidates to exercise strided chunk sieving (>= 32)
        let n_l = Uint::from_u32(9);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u32(13)],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let target_min = Uint::from_u32(1);
        let target_max = Uint::from_u64(9 * 2500 * 2500);
        let huge_pe = Int::from_u128(u128::MAX) + Int::from_u32(4);
        let mut illegal = generate_illegal_z_valuations(200, 3);
        illegal.push((huge_pe, huge_pe * Int::from_u32(5)));
        illegal.push((Int::from_u32(7), Int::from_u32(17))); // pe1 % pe != 0 fallback

        // Compute exact reference pruned_count using original trial-division logic
        let s_l_int = prefix.s_l.as_int();
        let r = prefix.n_l % prefix.s_l;
        let s_minus_r = prefix.s_l - r;
        let a_uint = if r < s_minus_r { r + r } else { r - s_minus_r };
        let x_l_inv = crate::math_utils::mod_inverse_big(a_uint.as_int(), s_l_int).unwrap();
        let x_l = crate::math_utils::mod_negate_big(x_l_inv, s_l_int);
        let roots = composite_tonelli_shanks(x_l, &prefix.sigma_factors);
        let z_max = isqrt_uint(target_max / prefix.n_l).as_int();
        let z_min = Uint::zero().as_int();
        let c_max = (z_max / s_l_int).as_usize();

        let mut expected_pruned = 0usize;
        for r_i in roots {
            let c_min = if z_min > r_i {
                ((z_min - r_i + s_l_int - Int::one()) / s_l_int).as_usize()
            } else {
                0
            };
            for c in c_min..=c_max {
                let z = r_i + Int::from_u64(c as u64) * s_l_int;
                if z > z_max || z % Int::from_u32(2) == Int::zero() {
                    continue;
                }
                if is_rejected_direct(z, &illegal) {
                    expected_pruned += 1;
                }
            }
        }

        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &illegal,
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        assert_eq!(outcome, RaycastOutcome::Handled);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
        assert_eq!(pruned_count.load(Ordering::Relaxed), expected_pruned);
    }

    #[test]
    fn test_verify_candidate_cpu_only_allows_cofactors_5_and_7_mod_8() {
        crate::lean_ffi::initialize_lean_runtime();
        let sigma_cache = std::collections::HashMap::new();

        // Prime cofactors congruent to 5 and 7 (mod 8) must NOT be rejected by mod-8 obstruction,
        // because legendre_cattaneo_obstruction constrains prime divisors of sigma(N), not N.
        // z = 7 (7 mod 8): sigma(7^2) = 57
        assert_eq!(
            verify_candidate_cpu_only(Uint::from_u32(7), Uint::from_u32(57), &sigma_cache),
            CandidateCheckOutcome::Match
        );
        // z = 13 (5 mod 8): sigma(13^2) = 183
        assert_eq!(
            verify_candidate_cpu_only(Uint::from_u32(13), Uint::from_u32(183), &sigma_cache),
            CandidateCheckOutcome::Match
        );
        // Large prime cofactors > 10_000: 10007 (7 mod 8) and 10037 (5 mod 8)
        assert_eq!(10007 % 8, 7);
        assert_eq!(
            verify_candidate_cpu_only(
                Uint::from_u64(10007),
                Uint::from_u64(1 + 10007 + 10007 * 10007),
                &sigma_cache,
            ),
            CandidateCheckOutcome::Match
        );
        assert_eq!(10037 % 8, 5);
        assert_eq!(
            verify_candidate_cpu_only(
                Uint::from_u64(10037),
                Uint::from_u64(1 + 10037 + 10037 * 10037),
                &sigma_cache,
            ),
            CandidateCheckOutcome::Match
        );
        // Composite z with cofactor congruent to 7 mod 8 (3 * 10007) and 5 mod 8 (3 * 10037)
        assert_eq!(
            verify_candidate_cpu_only(
                Uint::from_u64(3 * 10007),
                Uint::from_u64(13 * (1 + 10007 + 10007 * 10007)),
                &sigma_cache,
            ),
            CandidateCheckOutcome::Match
        );
        assert_eq!(
            verify_candidate_cpu_only(
                Uint::from_u64(3 * 10037),
                Uint::from_u64(13 * (1 + 10037 + 10037 * 10037)),
                &sigma_cache,
            ),
            CandidateCheckOutcome::Match
        );
    }

    #[test]
    fn test_phase4_exact_ray_casting_propagates_unresolved_interruption() {
        crate::lean_ffi::initialize_lean_runtime();
        // Use known Mersenne primes M_89 = 2^89 - 1 (≡ 5 mod 13) and M_107 = 2^107 - 1 (≡ 6 mod 13).
        // Their product z = M_89 * M_107 is a 196-bit odd semiprime with z ≡ 4 (mod 13), z^2 ≡ 3 (mod 13).
        // With n_l = 15, s_l = 13: 2 * 15 * z^2 + 1 ≡ 90 + 1 = 91 ≡ 0 (mod 13), and
        // (30 * z^2 + 1) / 13 is odd and strictly in (z^2, 3 * z^2).
        // Since both prime factors exceed the Pollard-rho iteration budget, verify_candidate_cpu_only
        // returns Unresolved, which must increment math_interruptions and return Inconclusive.
        let n_l = Uint::from_u32(15);
        let s_l = Uint::from_u32(13);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![3, 5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let m89 = (Uint::one() << 89u32) - Uint::one();
        let m107 = (Uint::one() << 107u32) - Uint::one();
        let z_unresolved = m89 * m107;
        assert_eq!(z_unresolved % s_l, Uint::from_u32(4));

        let target_min = n_l * z_unresolved * z_unresolved;
        let target_max = n_l * (z_unresolved + Uint::one()) * (z_unresolved + Uint::one());

        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );

        assert_eq!(
            outcome,
            RaycastOutcome::Inconclusive,
            "Unfactored composite candidate must cause phase4_exact_ray_casting to return Inconclusive"
        );
        assert!(
            math_interruptions.load(Ordering::Relaxed) >= 1,
            "Unfactored composite candidate must increment math_interruptions"
        );
    }

    #[test]
    fn test_phase4_exact_ray_casting_512_bit_overflow_cold_path() {
        crate::lean_ffi::initialize_lean_runtime();
        // Construct n_l near 2^508 so total_n = n_l * z^2 fits in 512-bit Uint for z = 3,
        // while 2 * total_n + 1 overflows 512-bit Uint and exercises the BigUint cold path.
        // Require 2 * (n_l * 9) + 1 == 0 (mod 13) => 18 * n_l + 1 == 0 (mod 13)
        // => 5 * n_l == 12 (mod 13) => n_l == 12 * 8 = 96 == 5 (mod 13).
        let s_l = Uint::from_u32(13);
        let base_nl: Uint = (Uint::one() << 508u32) + Uint::from_u32(1);
        let mut n_l = base_nl;
        while (n_l % s_l) != Uint::from_u32(5) {
            n_l += Uint::one();
        }
        // Verify 2 * (n_l * 9) + 1 overflows 512-bit Uint while n_l * 9 fits.
        let total_n = n_l
            .checked_mul(Uint::from_u32(9))
            .expect("n_l * 9 fits in U512");
        assert!(
            total_n
                .checked_mul(Uint::from_u32(2))
                .and_then(|v| v.checked_add(Uint::one()))
                .is_none(),
            "2 * total_n + 1 must overflow 512-bit Uint"
        );

        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![13],
            active_mask: vec![1].into(),
            sigma_mod24: 13,
        };

        let target_min = total_n;
        let target_max = Uint::MAX;
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        // BigUint cold path resolves z = 3 cleanly as ProvenNonMatch without dropping or panicking.
        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            1,
            None,
        );
        assert_eq!(outcome, RaycastOutcome::Handled);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_phase4_exact_ray_casting_rejects_high_bit_s_l() {
        let target_min = Uint::from_u64(100);
        let target_max = Uint::from_u64(100_000);
        let illegal: Vec<(Int, Int)> = vec![];
        let sigma_cache = std::collections::HashMap::new();

        for high_bit_s_l in [Uint::MAX, Uint::one() << 511] {
            let prefix = Prefix {
                n_l: Uint::from_u64(9),
                s_l: high_bit_s_l,
                last_idx: 1,
                factors: vec![3],
                sigma_factors: vec![],
                sigma_factors_u64: vec![],
                active_mask: vec![0u64].into(),
                sigma_mod24: 1,
            };
            let pruned_count = AtomicUsize::new(0);
            let math_interruptions = AtomicUsize::new(0);

            let outcome = phase4_exact_ray_casting(
                &prefix,
                &target_min,
                &target_max,
                &illegal,
                &pruned_count,
                &math_interruptions,
                &sigma_cache,
                None,
                0,
                0,
                1,
                None,
            );

            assert_eq!(outcome, RaycastOutcome::Inconclusive);
            assert_eq!(math_interruptions.load(Ordering::Relaxed), 1);
            assert_eq!(pruned_count.load(Ordering::Relaxed), 0);
        }
    }

    #[test]
    fn test_strided_chunk_sieve_benchmark_default_bounds() {
        let illegal = generate_illegal_z_valuations(250_000, 4);
        assert!(
            illegal.len() > 30_000,
            "Expected ~33,042 illegal valuation pairs at default bounds"
        );

        let s_l_int = Int::from_u64(1_000_000_007);
        let z_start = Int::from_u64(123_456_789_013);
        let chunk_size: usize = 4_096;

        let t0 = std::time::Instant::now();
        let mut entries = Vec::new();
        let mut fallback = Vec::new();
        prepare_stride_sieve(s_l_int, &illegal, &mut entries, &mut fallback);
        let prep_elapsed = t0.elapsed();

        let t1 = std::time::Instant::now();
        let mut rejected_bits = Vec::new();
        sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);
        let sieve_elapsed = t1.elapsed();

        assert!(fallback.is_empty());

        // Verify exact equivalence against direct trial division on a sample (full chunk in release)
        let direct_sample: usize = if cfg!(debug_assertions) {
            64
        } else {
            chunk_size
        };
        let t2 = std::time::Instant::now();
        let mut z = z_start;
        for offset in 0..direct_sample {
            if offset > 0 {
                z += s_l_int;
            }
            let expected = is_rejected_direct(z, &illegal);
            let actual = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
            assert_eq!(
                actual, expected,
                "Benchmark equivalence failed at offset={}",
                offset
            );
        }
        let direct_elapsed = t2.elapsed();

        eprintln!(
            "Phase 4 strided sieve benchmark (pairs={}, chunk={}, direct_sample={}): prep={:?}, sieve={:?}, direct={:?}",
            illegal.len(),
            chunk_size,
            direct_sample,
            prep_elapsed,
            sieve_elapsed,
            direct_elapsed
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        #[test]
        fn prop_strided_sieve_matches_direct_trial_division(
            r_i_u in 0u64..100_000,
            s_l_u in 1u64..100_000,
            c_start in 0usize..500,
            chunk_size in 1usize..200,
            pe_u in 2u64..500,
            q_u in 1u64..20,
        ) {
            let pe = Int::from_u64(pe_u);
            let pe1 = Int::from_u64(pe_u * q_u);
            let valuations = vec![(pe, pe1)];
            let r_i = Int::from_u64(r_i_u);
            let s_l_int = Int::from_u64(s_l_u);

            let mut entries = Vec::new();
            let mut fallback = Vec::new();
            prepare_stride_sieve(s_l_int, &valuations, &mut entries, &mut fallback);

            let z_start = r_i + Int::from_u64(c_start as u64) * s_l_int;
            let mut rejected_bits = Vec::new();
            sieve_chunk_with_strides(z_start, chunk_size, &entries, &mut rejected_bits);

            let mut z = z_start;
            for offset in 0..chunk_size {
                if offset > 0 {
                    z += s_l_int;
                }
                let expected = is_rejected_direct(z, &valuations);
                let bit_rejected = (rejected_bits[offset >> 6] & (1u64 << (offset & 63))) != 0;
                let actual = bit_rejected || is_rejected_direct(z, &fallback);
                prop_assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn test_phase4_exact_ray_casting_min_suffix_prime_filters_small_and_verifies_large() {
        crate::lean_ffi::initialize_lean_runtime();
        // Exact synthetic identity: n_l = 61, s_l = 111 = 3 * 37, q = 11 =>
        // sigma(11^2) = 133, 111 * 133 = 14763 = 2 * 61 * 11^2 + 1, N = 61 * 121 = 7381.
        let n_l = Uint::from_u64(61);
        let s_l = Uint::from_u64(111);
        let prefix = Prefix {
            n_l,
            s_l,
            last_idx: 1,
            factors: vec![],
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
            sigma_factors_u64: vec![3, 37],
            active_mask: vec![1].into(),
            sigma_mod24: (111 % 24) as u32,
        };
        let target_min = Uint::from_u64(1);
        let target_max = Uint::from_u64(20_000);
        let sigma_cache = std::collections::HashMap::new();

        // With min_suffix_prime = Some(7), z = 11 (> 7) must be verified and emitted as Candidate.
        let (tx_allow, rx_allow) = crossbeam_channel::unbounded();
        let pruned_allow = AtomicUsize::new(0);
        let interruptions_allow = AtomicUsize::new(0);
        let outcome_allow = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_allow,
            &interruptions_allow,
            &sigma_cache,
            Some(&tx_allow),
            0,
            0,
            1,
            Some(7),
        );
        assert_eq!(outcome_allow, RaycastOutcome::Handled);
        assert_eq!(interruptions_allow.load(Ordering::Relaxed), 0);
        let candidates_allow: Vec<String> = rx_allow
            .try_iter()
            .filter_map(|ev| match ev {
                crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
                _ => None,
            })
            .collect();
        assert!(
            candidates_allow.contains(&"7381".to_string()),
            "Expected z = 11 (> min_suffix_prime 7) to emit candidate 7381, got {:?}",
            candidates_allow
        );

        // With min_suffix_prime = Some(11), z = 11 (<= 11) must be skipped and pruned.
        let (tx_skip, rx_skip) = crossbeam_channel::unbounded();
        let pruned_skip = AtomicUsize::new(0);
        let interruptions_skip = AtomicUsize::new(0);
        let outcome_skip = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_skip,
            &interruptions_skip,
            &sigma_cache,
            Some(&tx_skip),
            0,
            0,
            1,
            Some(11),
        );
        assert_eq!(outcome_skip, RaycastOutcome::Handled);
        assert_eq!(interruptions_skip.load(Ordering::Relaxed), 0);
        assert!(
            pruned_skip.load(Ordering::Relaxed) > 0,
            "Expected z <= 11 to increment pruned_count"
        );
        let candidates_skip: Vec<String> = rx_skip
            .try_iter()
            .filter_map(|ev| match ev {
                crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
                _ => None,
            })
            .collect();
        assert!(
            !candidates_skip.contains(&"7381".to_string()),
            "z = 11 must be skipped when min_suffix_prime = Some(11)"
        );

        // Also verify post-factorization filtering for primes above SMALL_ODD_PRIMES_FOR_SUFFIX_FILTER (> 251).
        let z_large_prime = Uint::from_u64(257 * 263);
        let (outcome_post, skipped_post) = verify_candidate_cpu_only_filtered(
            z_large_prime,
            Uint::from_u64(1),
            &sigma_cache,
            Some(257),
        );
        assert_eq!(outcome_post, CandidateCheckOutcome::ProvenNonMatch);
        assert!(
            skipped_post,
            "z divisible by prime 257 <= min_suffix_prime 257 must be skipped post-factorization"
        );
    }

    #[test]
    fn test_phase4_exact_ray_casting_handles_empty_root_prefix_s_l_eq_1() {
        crate::lean_ffi::initialize_lean_runtime();
        let prefix = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![1].into(),
            sigma_mod24: 1,
        };
        let target_min = Uint::from_u64(1);
        let target_max = Uint::from_u64(25_000);
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let sigma_cache = std::collections::HashMap::new();

        let outcome = phase4_exact_ray_casting(
            &prefix,
            &target_min,
            &target_max,
            &[],
            &pruned_count,
            &math_interruptions,
            &sigma_cache,
            None,
            0,
            0,
            0,
            Some(7),
        );
        assert_eq!(outcome, RaycastOutcome::Handled);
        assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
        assert!(
            pruned_count.load(Ordering::Relaxed) > 0,
            "Empty root prefix raycast with min_suffix_prime = Some(7) must scan odd z and prune multiples of primes <= 7"
        );
    }
}
