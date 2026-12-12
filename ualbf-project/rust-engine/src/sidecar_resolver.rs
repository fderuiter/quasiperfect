use crate::biguint_verify::{sigma_square_from_sorted_factors_biguint, CandidateCheckOutcome};
use crate::events::SearchEvent;
use crate::math::factorization::{PrimalityCertificate, PrimeFactorPower};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::sync::{Mutex, OnceLock};

/// Record of a ray-casting candidate that could not be resolved on the fast path
/// (e.g., cofactor > 256 bits, Pollard's rho exhausted, or unverified primality).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct UnresolvedCandidateRecord {
    pub n_l: String,
    pub z: String,
    pub required_s_r: String,
    pub reason: String,
}

/// Configurable iteration budget for extended `BigUint` sidecar resolution.
/// Ensures pathological composites terminate cleanly and fail closed rather than hanging.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SidecarResolutionBudget {
    pub trial_division_limit: u64,
    pub pollard_rho_max_iterations: u64,
    pub pollard_rho_restarts: u32,
    pub pocklington_max_bases: u32,
}

impl Default for SidecarResolutionBudget {
    fn default() -> Self {
        Self {
            trial_division_limit: 100_000,
            pollard_rho_max_iterations: 200_000,
            pollard_rho_restarts: 16,
            pocklington_max_bases: 20,
        }
    }
}

impl SidecarResolutionBudget {
    /// Load budget from `UALBF_SIDECAR_RHO_BUDGET` if set, otherwise return defaults.
    pub fn from_env() -> Self {
        let mut budget = Self::default();
        if let Ok(val) = std::env::var("UALBF_SIDECAR_RHO_BUDGET") {
            if let Ok(parsed) = val.trim().parse::<u64>() {
                budget.pollard_rho_max_iterations = parsed;
            }
        }
        budget
    }
}

/// Summary returned by the deterministic sidecar post-pass.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SidecarResolutionSummary {
    pub total_candidates: usize,
    pub resolved_non_matches: usize,
    pub matches_found: usize,
    pub unresolved_count: usize,
    pub overflow_count: usize,
    pub resolution_bundle_path: Option<String>,
    pub resolution_bundle_sha256: Option<String>,
}

impl SidecarResolutionSummary {
    /// Returns `true` if sidecar resolution left unresolved candidates or discovered a
    /// candidate match, either of which must block non-existence certificate emission.
    pub fn blocks_non_existence_certificate(&self) -> bool {
        self.unresolved_count > 0 || self.matches_found > 0
    }
}

/// Machine-checkable witness discharging an `unresolved_candidate` record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnresolvedResolutionWitness {
    pub n_l: String,
    pub z: String,
    pub required_s_r: String,
    pub factors: Vec<PrimeFactorPower>,
    pub prime_certs: Vec<PrimalityCertificate>,
    pub computed_s_r: String,
}

/// Machine-checkable witness discharging an `overflow` record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OverflowWitness {
    pub p: String,
    pub pow: u32,
    pub p_pow: String,
    pub sigma_p_pow: String,
    pub threshold_bound: String,
}

/// Union of deterministic sidecar resolution witness entries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SidecarResolutionEntry {
    UnresolvedCandidate(UnresolvedResolutionWitness),
    Overflow(OverflowWitness),
}

/// Deterministic sidecar resolution witness bundle bound to the raw sidecar log digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SidecarResolutionBundle {
    pub raw_sidecar_sha256: String,
    pub entries: Vec<SidecarResolutionEntry>,
}

/// Canonical path for the sidecar resolution witness bundle emitted alongside `sidecar_path`.
pub fn sidecar_resolution_bundle_path(sidecar_path: &str) -> String {
    format!("{}.resolution.json", sidecar_path)
}

/// Result of bounded `BigUint` factorization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BigUintFactorization {
    Complete(Vec<BigUint>),
    Incomplete {
        known_factors: Vec<BigUint>,
        remaining: BigUint,
    },
}

static PENDING_UNRESOLVED: Mutex<Vec<UnresolvedCandidateRecord>> = Mutex::new(Vec::new());

thread_local! {
    static SCOPED_UNRESOLVED_CANDIDATES: std::cell::RefCell<Option<Vec<UnresolvedCandidateRecord>>> =
        const { std::cell::RefCell::new(None) };
}

/// Thread-local guard that isolates unresolved ray-casting candidates per work unit
/// under Rayon without polluting process-global state or the local sidecar log.
pub struct ScopedUnresolvedCandidateGuard;

impl ScopedUnresolvedCandidateGuard {
    pub fn begin() -> Self {
        SCOPED_UNRESOLVED_CANDIDATES.with(|slot| {
            *slot.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub fn take(self) -> Vec<UnresolvedCandidateRecord> {
        let taken = SCOPED_UNRESOLVED_CANDIDATES
            .with(|slot| slot.borrow_mut().take())
            .unwrap_or_default();
        std::mem::forget(self);
        taken
    }
}

impl Drop for ScopedUnresolvedCandidateGuard {
    fn drop(&mut self) {
        SCOPED_UNRESOLVED_CANDIDATES.with(|slot| {
            *slot.borrow_mut() = None;
        });
    }
}

/// Enqueue an unresolved candidate in memory and log it to the hashed sidecar file.
/// When a `ScopedUnresolvedCandidateGuard` is active on the current thread, the record
/// is captured exclusively into the unit-local buffer so uncommitted or interrupted
/// attempts never pollute the canonical sidecar log.
pub fn record_unresolved_candidate(record: UnresolvedCandidateRecord) {
    let captured_locally = SCOPED_UNRESOLVED_CANDIDATES.with(|slot| {
        if let Some(ref mut local_vec) = *slot.borrow_mut() {
            local_vec.push(record.clone());
            true
        } else {
            false
        }
    });
    if !captured_locally {
        crate::sieve::log_unresolved_candidate(
            &record.n_l,
            &record.z,
            &record.required_s_r,
            &record.reason,
        );
        if let Ok(mut queue) = PENDING_UNRESOLVED.lock() {
            queue.push(record);
        }
    }
}

/// Drain the in-memory pending unresolved candidate queue (primarily for unit tests or when
/// sidecar file logging is not active).
pub fn drain_pending_unresolved_candidates() -> Vec<UnresolvedCandidateRecord> {
    if let Ok(mut queue) = PENDING_UNRESOLVED.lock() {
        std::mem::take(&mut *queue)
    } else {
        Vec::new()
    }
}

/// Clear the in-memory pending unresolved candidate queue.
pub fn clear_pending_unresolved_candidates() {
    if let Ok(mut queue) = PENDING_UNRESOLVED.lock() {
        queue.clear();
    }
}

/// Compute greatest common divisor of two `BigUint` values using the Euclidean algorithm.
fn biguint_gcd(a: &BigUint, b: &BigUint) -> BigUint {
    let mut x = a.clone();
    let mut y = b.clone();
    while !y.is_zero() {
        let r = &x % &y;
        x = y;
        y = r;
    }
    x
}

const MR_BASES: [u32; 20] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
];

const CACHED_ODD_PRIME_LIMIT: u64 = 100_000;

fn cached_odd_primes() -> &'static [u32] {
    static ODD_PRIMES: OnceLock<Vec<u32>> = OnceLock::new();
    ODD_PRIMES.get_or_init(|| {
        let sieve = primal::Sieve::new(CACHED_ODD_PRIME_LIMIT as usize);
        sieve.primes_from(3).map(|p| p as u32).collect()
    })
}

#[inline]
fn biguint_rem_u32(n: &BigUint, p: u32) -> u32 {
    let p64 = u64::from(p);
    let mut rem = 0u64;
    for digit in n.iter_u32_digits().rev() {
        rem = ((rem << 32) | u64::from(digit)) % p64;
    }
    rem as u32
}

#[inline]
fn biguint_rem_u64(n: &BigUint, p: u64) -> u64 {
    let p128 = u128::from(p);
    let mut rem = 0u128;
    for digit in n.iter_u32_digits().rev() {
        rem = ((rem << 32) | u128::from(digit)) % p128;
    }
    rem as u64
}

#[inline]
fn biguint_to_u128(n: &BigUint) -> u128 {
    let mut digits = n.iter_u64_digits();
    let lo = u128::from(digits.next().unwrap_or(0));
    let hi = u128::from(digits.next().unwrap_or(0));
    lo | (hi << 64)
}

fn trial_divide_u64_iter<I, F>(rem: &mut u64, primes: I, on_prime_power: &mut F) -> bool
where
    I: Iterator<Item = u64>,
    F: FnMut(u64, u32) -> bool,
{
    for p in primes {
        if u128::from(p) * u128::from(p) > u128::from(*rem) {
            return *rem > 1;
        }
        if (*rem).is_multiple_of(p) {
            let mut mult = 0u32;
            while (*rem).is_multiple_of(p) {
                *rem /= p;
                mult += 1;
            }
            if !on_prime_power(p, mult) || *rem == 1 {
                return false;
            }
        }
    }
    false
}

fn trial_divide_u128_iter<I, F>(rem: &mut u128, primes: I, on_prime_power: &mut F) -> bool
where
    I: Iterator<Item = u64>,
    F: FnMut(u64, u32) -> bool,
{
    let mut iter = primes;
    while let Some(p) = iter.next() {
        if *rem <= u128::from(u64::MAX) {
            let mut rem64 = *rem as u64;
            let is_prime =
                trial_divide_u64_iter(&mut rem64, std::iter::once(p).chain(iter), on_prime_power);
            *rem = u128::from(rem64);
            return is_prime;
        }
        let p128 = u128::from(p);
        if p128 * p128 > *rem {
            return *rem > 1;
        }
        if (*rem).is_multiple_of(p128) {
            let mut mult = 0u32;
            while (*rem).is_multiple_of(p128) {
                *rem /= p128;
                mult += 1;
            }
            if !on_prime_power(p, mult) || *rem == 1 {
                return false;
            }
        }
    }
    false
}

/// Trial-divide `remaining` by primes in `[min_divisor, max_divisor]`, invoking
/// `on_prime_power(p, multiplicity)` for each prime factor found.
/// Stops early if `remaining == 1`, `p * p > remaining`, or `on_prime_power` returns `false`.
/// Returns `true` if `p * p > remaining` was reached while `remaining > 1`.
fn trial_divide_primes<F>(
    remaining: &mut BigUint,
    min_divisor: u64,
    max_divisor: u64,
    mut on_prime_power: F,
) -> bool
where
    F: FnMut(u64, u32) -> bool,
{
    if remaining.is_zero() || remaining.is_one() || max_divisor < 2 || min_divisor > max_divisor {
        return false;
    }

    if min_divisor <= 2 {
        if let Some(tz) = remaining.trailing_zeros() {
            if tz > 0 {
                *remaining >>= tz as usize;
                if !on_prime_power(2, tz as u32) || remaining.is_one() {
                    return false;
                }
            }
        }
    }

    if max_divisor < 3 {
        return false;
    }

    let primes = cached_odd_primes();
    let cached_max = max_divisor.min(CACHED_ODD_PRIME_LIMIT) as u32;
    let mut next_cached_idx = if min_divisor <= 3 {
        0
    } else if min_divisor <= CACHED_ODD_PRIME_LIMIT {
        primes.partition_point(|&p| u64::from(p) < min_divisor)
    } else {
        primes.len()
    };

    // Phase 1: >128-bit allocation-free modular checks against cached odd primes <= 100_000.
    while remaining.bits() > 128 && next_cached_idx < primes.len() {
        let p = primes[next_cached_idx];
        if p > cached_max {
            return false;
        }
        next_cached_idx += 1;

        if biguint_rem_u32(remaining, p) == 0 {
            let p_big = BigUint::from(p);
            let mut mult = 0u32;
            loop {
                *remaining /= &p_big;
                mult += 1;
                if biguint_rem_u32(remaining, p) != 0 {
                    break;
                }
            }
            if !on_prime_power(u64::from(p), mult) || remaining.is_one() {
                return false;
            }
        }
    }

    // Phase 2: remaining fits in u128 (or u64); finish cached primes + any extended primes > 100_000.
    if remaining.bits() <= 128 {
        let mut rem128 = biguint_to_u128(remaining);
        let cached_iter = primes[next_cached_idx..]
            .iter()
            .copied()
            .take_while(|&p| p <= cached_max)
            .map(u64::from);

        let is_prime = if max_divisor > CACHED_ODD_PRIME_LIMIT {
            let ext_start = min_divisor.max(CACHED_ODD_PRIME_LIMIT + 1);
            let ext_iter = primal::Primes::all()
                .skip_while(move |&p| (p as u64) < ext_start)
                .take_while(move |&p| (p as u64) <= max_divisor)
                .map(|p| p as u64);
            trial_divide_u128_iter(
                &mut rem128,
                cached_iter.chain(ext_iter),
                &mut on_prime_power,
            )
        } else {
            trial_divide_u128_iter(&mut rem128, cached_iter, &mut on_prime_power)
        };

        *remaining = BigUint::from(rem128);
        return is_prime;
    }

    // Phase 3: remaining still > 128 bits and custom max_divisor > 100_000.
    if max_divisor > CACHED_ODD_PRIME_LIMIT {
        let ext_start = min_divisor.max(CACHED_ODD_PRIME_LIMIT + 1);
        let mut ext_iter = primal::Primes::all()
            .skip_while(move |&p| (p as u64) < ext_start)
            .take_while(move |&p| (p as u64) <= max_divisor)
            .map(|p| p as u64);

        while let Some(p) = ext_iter.next() {
            if remaining.bits() <= 128 {
                let mut rem128 = biguint_to_u128(remaining);
                let is_prime = trial_divide_u128_iter(
                    &mut rem128,
                    std::iter::once(p).chain(ext_iter),
                    &mut on_prime_power,
                );
                *remaining = BigUint::from(rem128);
                return is_prime;
            }
            if biguint_rem_u64(remaining, p) == 0 {
                let p_big = BigUint::from(p);
                let mut mult = 0u32;
                loop {
                    *remaining /= &p_big;
                    mult += 1;
                    if biguint_rem_u64(remaining, p) != 0 {
                        break;
                    }
                }
                if !on_prime_power(p, mult) || remaining.is_one() {
                    return false;
                }
            }
        }
    }

    false
}

/// Deterministic 12-base (for < 2^64) / 20-base Miller-Rabin screening in `BigUint`.
/// Note: For `n >= 2^64`, this is only a compositeness screen; primality still requires
/// a Pocklington/BLS certificate from `biguint_pocklington_prove_prime`.
pub fn biguint_miller_rabin_screen(n: &BigUint) -> bool {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if n <= &one {
        return false;
    }
    if n == &two {
        return true;
    }
    if !n.bit(0) {
        return false;
    }

    for &b in &MR_BASES {
        let b_big = BigUint::from(b);
        if n == &b_big {
            return true;
        }
        if (n % &b_big).is_zero() {
            return false;
        }
    }

    let n_minus_1 = n - &one;
    let mut d = n_minus_1.clone();
    let mut s = 0u32;
    while !d.bit(0) {
        d >>= 1usize;
        s += 1;
    }

    for &b in &MR_BASES {
        let a = BigUint::from(b);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 0..s.saturating_sub(1) {
            x = (&x * &x) % n;
            if x == one {
                return false;
            }
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }

    true
}

/// Bounded Brent variant of Pollard's rho on arbitrary-precision `BigUint`.
pub fn biguint_pollard_rho_brent(
    n: &BigUint,
    remaining_iters: &mut u64,
    restarts: u32,
) -> Option<BigUint> {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if n <= &one {
        return None;
    }
    if !n.bit(0) {
        return Some(two);
    }

    let batch_limit = 64u64;
    for c_val in 1..=restarts {
        if *remaining_iters == 0 {
            return None;
        }
        let restarts_left = u64::from(restarts - c_val + 1);
        let mut restart_budget = (*remaining_iters).div_ceil(restarts_left);

        let c = BigUint::from(c_val);
        let mut x = BigUint::from(2u32 + c_val);
        let mut y = x.clone();
        let mut d = one.clone();
        let mut q = one.clone();
        let mut ys = y.clone();
        let mut r = 1u64;

        let step = |v: &BigUint| -> BigUint { (v * v + &c) % n };

        while d == one && restart_budget > 0 && *remaining_iters > 0 {
            x = y.clone();
            let steps_r = r.min(restart_budget).min(*remaining_iters);
            for _ in 0..steps_r {
                y = step(&y);
            }
            restart_budget = restart_budget.saturating_sub(steps_r);
            *remaining_iters = remaining_iters.saturating_sub(steps_r);

            let mut k = 0u64;
            while k < r && d == one && restart_budget > 0 && *remaining_iters > 0 {
                ys = y.clone();
                let batch = (r - k)
                    .min(batch_limit)
                    .min(restart_budget)
                    .min(*remaining_iters);
                for _ in 0..batch {
                    y = step(&y);
                    let diff = if x > y { &x - &y } else { &y - &x };
                    q = (&q * &diff) % n;
                }
                restart_budget = restart_budget.saturating_sub(batch);
                *remaining_iters = remaining_iters.saturating_sub(batch);
                d = biguint_gcd(&q, n);
                k += batch;
            }
            r = r.saturating_mul(2);
        }

        if d != one && &d != n {
            return Some(d);
        }
        if &d == n {
            loop {
                if restart_budget == 0 || *remaining_iters == 0 {
                    break;
                }
                ys = step(&ys);
                restart_budget = restart_budget.saturating_sub(1);
                *remaining_iters = remaining_iters.saturating_sub(1);
                let diff = if x > ys { &x - &ys } else { &ys - &x };
                d = biguint_gcd(&diff, n);
                if d != one {
                    break;
                }
            }
            if d != one && &d != n {
                return Some(d);
            }
        }
    }
    None
}

const BIGUINT_SMALL_PRIME_CERT_LIMIT: u64 = 1026 * 1026;

/// Certify primality of an arbitrary-precision `BigUint` using Pocklington's theorem
/// (`F^2 > n - 1`) or Brillhart-Lehmer-Selfridge (`F^3 > n - 1`), returning an explicit,
/// machine-checkable `PrimalityCertificate` tree.
pub fn biguint_pocklington_prove_prime_cert(
    n: &BigUint,
    budget: SidecarResolutionBudget,
) -> Option<PrimalityCertificate> {
    let mut rem = budget.pollard_rho_max_iterations;
    biguint_pocklington_prove_prime_cert_internal(n, budget, &mut rem, 0)
}

/// Certify primality of an arbitrary-precision `BigUint` using Pocklington's theorem
/// (when factored part `F` of `n - 1` satisfies `F^2 > n - 1`) or Brillhart-Lehmer-Selfridge
/// (when `F^3 > n - 1`).
pub fn biguint_pocklington_prove_prime(n: &BigUint, budget: SidecarResolutionBudget) -> bool {
    biguint_pocklington_prove_prime_cert(n, budget).is_some()
}

fn biguint_pocklington_prove_prime_cert_internal(
    n: &BigUint,
    budget: SidecarResolutionBudget,
    remaining_iters: &mut u64,
    depth: u32,
) -> Option<PrimalityCertificate> {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if n <= &one {
        return None;
    }
    if n == &two {
        return Some(PrimalityCertificate::SmallPrime { n: "2".to_string() });
    }
    if !biguint_miller_rabin_screen(n) {
        return None;
    }

    if n.bits() <= 64 {
        let n_u64 = biguint_to_u128(n) as u64;
        if n_u64 < BIGUINT_SMALL_PRIME_CERT_LIMIT {
            return Some(PrimalityCertificate::SmallPrime {
                n: n_u64.to_string(),
            });
        }
    }

    if depth >= 24 {
        return None;
    }

    let n_minus_1 = n - &one;
    let mut f = one.clone();
    let mut factor_powers: Vec<(BigUint, u32)> = Vec::new();
    let mut rem_n_minus_1 = n_minus_1.clone();

    // Trial divide n - 1 by small primes up to min(trial_division_limit, 10_000)
    let td_limit = budget.trial_division_limit.min(10_000);
    let rem_is_prime = trial_divide_primes(&mut rem_n_minus_1, 2, td_limit, |p, mult| {
        let p_big = BigUint::from(p);
        factor_powers.push((p_big.clone(), mult));
        if mult == 1 {
            f *= &p_big;
        } else {
            f *= p_big.pow(mult);
        }
        &f * &f <= n_minus_1
    });
    if rem_is_prime && rem_n_minus_1 > one {
        f *= &rem_n_minus_1;
        factor_powers.push((rem_n_minus_1, 1));
        rem_n_minus_1 = one.clone();
    }

    let mut is_pocklington = &f * &f > n_minus_1;
    let mut is_bls = !is_pocklington
        && (&f % &two).is_zero()
        && ((&n_minus_1 / &f) % &two == one)
        && (&f * &f * &f > n_minus_1);

    if rem_n_minus_1 > one && !is_pocklington && !is_bls {
        let sub_fact = biguint_factor_internal(
            &rem_n_minus_1,
            budget,
            remaining_iters,
            depth + 1,
            td_limit.saturating_add(1),
        );
        let mut found = match sub_fact {
            BigUintFactorization::Complete(v) => v,
            BigUintFactorization::Incomplete { known_factors, .. } => known_factors,
        };
        found.sort();
        let mut idx = 0;
        while idx < found.len() {
            let p = found[idx].clone();
            let mut mult = 0u32;
            while idx < found.len() && found[idx] == p {
                f *= &p;
                mult += 1;
                idx += 1;
            }
            factor_powers.push((p, mult));
        }
        is_pocklington = &f * &f > n_minus_1;
        is_bls = !is_pocklington
            && (&f % &two).is_zero()
            && ((&n_minus_1 / &f) % &two == one)
            && (&f * &f * &f > n_minus_1);
    }

    if !is_pocklington && !is_bls {
        return None;
    }

    let r_val = &n_minus_1 / &f;
    if &f * &r_val != n_minus_1 {
        return None;
    }

    let mut sub_certs = Vec::with_capacity(factor_powers.len());
    for (q, _) in &factor_powers {
        let cert =
            biguint_pocklington_prove_prime_cert_internal(q, budget, remaining_iters, depth + 1)?;
        sub_certs.push(cert);
    }

    let max_bases = (budget.pocklington_max_bases as usize).min(MR_BASES.len());
    for &base in &MR_BASES[..max_bases] {
        let a = BigUint::from(base);
        if (&a % n).is_zero() {
            continue;
        }
        if a.modpow(&n_minus_1, n) != one {
            return None;
        }

        let mut valid_a = true;
        for (q, _) in &factor_powers {
            let exp = &n_minus_1 / q;
            let a_pow = a.modpow(&exp, n);
            if a_pow == one {
                valid_a = false;
                break;
            }
            let a_pow_minus_1 = if a_pow.is_zero() {
                n - &one
            } else {
                a_pow - &one
            };
            if biguint_gcd(&a_pow_minus_1, n) != one {
                valid_a = false;
                break;
            }
        }

        if valid_a {
            let factors_json: Vec<PrimeFactorPower> = factor_powers
                .iter()
                .map(|(q, e)| PrimeFactorPower {
                    p: q.to_string(),
                    e: *e,
                })
                .collect();
            if is_pocklington {
                return Some(PrimalityCertificate::Pocklington {
                    n: n.to_string(),
                    a: a.to_string(),
                    f: f.to_string(),
                    r: r_val.to_string(),
                    factors: factors_json,
                    sub_certs,
                });
            }
            if is_bls {
                let double_f = &f << 1usize;
                let bls_s = &r_val / &double_f;
                let bls_r = &r_val % &double_f;

                let bls_ok = if bls_s.is_zero() || bls_r > f {
                    true
                } else {
                    let r_sq = &bls_r * &bls_r;
                    let eight_s = &bls_s * BigUint::from(8u32);
                    if r_sq < eight_s {
                        true
                    } else {
                        let diff = r_sq - eight_s;
                        let t = diff.sqrt();
                        &t * &t != diff
                    }
                };
                if bls_ok {
                    return Some(PrimalityCertificate::Bls {
                        n: n.to_string(),
                        a: a.to_string(),
                        f: f.to_string(),
                        r: r_val.to_string(),
                        bls_s: bls_s.to_string(),
                        bls_r: bls_r.to_string(),
                        factors: factors_json,
                        sub_certs,
                    });
                }
                return None;
            }
        }
    }

    None
}

/// Factor an arbitrary-precision `BigUint` using trial division, Pocklington primality proof,
/// and bounded Pollard's rho.
pub fn biguint_factor_with_budget(
    n: &BigUint,
    budget: SidecarResolutionBudget,
) -> BigUintFactorization {
    let mut rem_iters = budget.pollard_rho_max_iterations;
    biguint_factor_internal(n, budget, &mut rem_iters, 0, 2)
}

fn biguint_factor_internal(
    n: &BigUint,
    budget: SidecarResolutionBudget,
    remaining_iters: &mut u64,
    depth: u32,
    min_trial_divisor: u64,
) -> BigUintFactorization {
    let one = BigUint::one();
    if n <= &one {
        return BigUintFactorization::Complete(Vec::new());
    }

    let mut remaining = n.clone();
    let mut factors: Vec<BigUint> = Vec::new();

    // Prime-only trial division over [min_trial_divisor, budget.trial_division_limit]
    let rem_is_prime = trial_divide_primes(
        &mut remaining,
        min_trial_divisor,
        budget.trial_division_limit,
        |p, mult| {
            let p_big = BigUint::from(p);
            for _ in 1..mult {
                factors.push(p_big.clone());
            }
            factors.push(p_big);
            true
        },
    );

    if remaining == one {
        factors.sort();
        return BigUintFactorization::Complete(factors);
    }

    // If p * p > remaining was reached or remaining <= trial_division_limit^2, it is guaranteed prime
    let limit_sq =
        u128::from(budget.trial_division_limit) * u128::from(budget.trial_division_limit);
    if rem_is_prime || (remaining.bits() <= 128 && biguint_to_u128(&remaining) <= limit_sq) {
        factors.push(remaining);
        factors.sort();
        return BigUintFactorization::Complete(factors);
    }

    let mut stack = vec![remaining];
    let mut unfactored = one.clone();

    while let Some(curr) = stack.pop() {
        if curr <= one {
            continue;
        }
        if biguint_pocklington_prove_prime_cert_internal(&curr, budget, remaining_iters, depth + 1)
            .is_some()
        {
            factors.push(curr);
            continue;
        }

        // Check perfect power first (fast for powers of large primes)
        let mut split_found = false;
        for k in 2..=8u32 {
            let root = curr.nth_root(k);
            if root > one && root.pow(k) == curr {
                for _ in 0..k {
                    stack.push(root.clone());
                }
                split_found = true;
                break;
            }
        }
        if split_found {
            continue;
        }

        if let Some(divisor) =
            biguint_pollard_rho_brent(&curr, remaining_iters, budget.pollard_rho_restarts)
        {
            let other = &curr / &divisor;
            stack.push(divisor);
            stack.push(other);
        } else {
            unfactored *= curr;
        }
    }

    factors.sort();
    if unfactored > one {
        BigUintFactorization::Incomplete {
            known_factors: factors,
            remaining: unfactored,
        }
    } else {
        BigUintFactorization::Complete(factors)
    }
}

/// Resolve a single `UnresolvedCandidateRecord` and emit a machine-checkable
/// `UnresolvedResolutionWitness` containing the complete prime factorization of `z`,
/// recursive primality certificates for every prime factor, and the exact `sigma(z^2)`.
pub fn resolve_candidate_with_witness(
    rec: &UnresolvedCandidateRecord,
    budget: SidecarResolutionBudget,
) -> (CandidateCheckOutcome, Option<UnresolvedResolutionWitness>) {
    let z = match rec.z.parse::<BigUint>() {
        Ok(v) if !v.is_zero() => v,
        _ => {
            return (
                CandidateCheckOutcome::Unresolved {
                    z: rec.z.clone(),
                    required_s_r: rec.required_s_r.clone(),
                    reason: "invalid_z_in_sidecar".to_string(),
                },
                None,
            );
        }
    };
    let required_s_r = match rec.required_s_r.parse::<BigUint>() {
        Ok(v) => v,
        Err(_) => {
            return (
                CandidateCheckOutcome::Unresolved {
                    z: rec.z.clone(),
                    required_s_r: rec.required_s_r.clone(),
                    reason: "invalid_required_s_r_in_sidecar".to_string(),
                },
                None,
            );
        }
    };

    match biguint_factor_with_budget(&z, budget) {
        BigUintFactorization::Complete(factors) => {
            // Group sorted factors into strictly increasing (p, e) pairs and certify every prime factor.
            let mut factor_powers: Vec<PrimeFactorPower> = Vec::new();
            let mut prime_certs: Vec<PrimalityCertificate> = Vec::new();
            let mut idx = 0;
            while idx < factors.len() {
                let p = &factors[idx];
                let mut mult = 0u32;
                while idx < factors.len() && &factors[idx] == p {
                    mult += 1;
                    idx += 1;
                }
                let Some(cert) = biguint_pocklington_prove_prime_cert(p, budget) else {
                    return (
                        CandidateCheckOutcome::Unresolved {
                            z: rec.z.clone(),
                            required_s_r: rec.required_s_r.clone(),
                            reason: format!("primality_cert_failed:p={}", p),
                        },
                        None,
                    );
                };
                factor_powers.push(PrimeFactorPower {
                    p: p.to_string(),
                    e: mult,
                });
                prime_certs.push(cert);
            }

            let s_r = sigma_square_from_sorted_factors_biguint(&factors);
            if s_r == required_s_r {
                (CandidateCheckOutcome::Match, None)
            } else {
                let witness = UnresolvedResolutionWitness {
                    n_l: rec.n_l.clone(),
                    z: rec.z.clone(),
                    required_s_r: rec.required_s_r.clone(),
                    factors: factor_powers,
                    prime_certs,
                    computed_s_r: s_r.to_string(),
                };
                (CandidateCheckOutcome::ProvenNonMatch, Some(witness))
            }
        }
        BigUintFactorization::Incomplete { remaining, .. } => (
            CandidateCheckOutcome::Unresolved {
                z: rec.z.clone(),
                required_s_r: rec.required_s_r.clone(),
                reason: format!("sidecar_budget_exhausted:remaining={}", remaining),
            },
            None,
        ),
    }
}

/// Resolve a single `UnresolvedCandidateRecord` using extended `BigUint` factoring and Pocklington
/// primality verification within the configured iteration budget.
pub fn resolve_candidate(
    rec: &UnresolvedCandidateRecord,
    budget: SidecarResolutionBudget,
) -> CandidateCheckOutcome {
    resolve_candidate_with_witness(rec, budget).0
}

/// Build an `OverflowWitness` for an overflow record `(p, pow)` against `threshold_bound`.
pub fn build_overflow_witness(
    p_str: &str,
    pow: u32,
    threshold_bound: &BigUint,
) -> Result<(OverflowWitness, bool), String> {
    let p: BigUint = p_str
        .parse()
        .map_err(|e| format!("Invalid prime value in overflow record: {}", e))?;
    if p <= BigUint::one() {
        return Err(format!("Invalid prime value in overflow record: {}", p));
    }
    if pow == 0 {
        return Err("Invalid exponent pow=0 in overflow record".to_string());
    }
    let p_pow = p.pow(pow);
    let p_pow_plus_1 = &p_pow * &p;
    let numerator = p_pow_plus_1 - BigUint::one();
    let denominator = &p - BigUint::one();
    let sigma = numerator / denominator;
    let exceeds_512 = p_pow.bits() >= 512 || sigma.bits() >= 512;
    let exceeds_bound = &p_pow > threshold_bound;
    let witness = OverflowWitness {
        p: p.to_string(),
        pow,
        p_pow: p_pow.to_string(),
        sigma_p_pow: sigma.to_string(),
        threshold_bound: threshold_bound.to_string(),
    };
    Ok((witness, exceeds_512 || exceeds_bound))
}

/// Deterministically resolve a slice of unresolved candidate records, emitting
/// `SearchEvent::Candidate` for any match and counting any candidate that still fails resolution.
pub fn resolve_unresolved_candidates(
    candidates: &[UnresolvedCandidateRecord],
    budget: SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<SearchEvent>>,
) -> SidecarResolutionSummary {
    resolve_unresolved_candidates_with_witnesses(candidates, budget, reporter).0
}

fn resolve_unresolved_candidates_with_witnesses(
    candidates: &[UnresolvedCandidateRecord],
    budget: SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<SearchEvent>>,
) -> (SidecarResolutionSummary, Vec<UnresolvedResolutionWitness>) {
    let mut sorted = candidates.to_vec();
    sorted.sort();
    sorted.dedup();

    let mut summary = SidecarResolutionSummary {
        total_candidates: sorted.len(),
        ..Default::default()
    };

    let results: Vec<(CandidateCheckOutcome, Option<UnresolvedResolutionWitness>)> =
        if sorted.len() <= 1 {
            sorted
                .iter()
                .map(|rec| resolve_candidate_with_witness(rec, budget))
                .collect()
        } else {
            sorted
                .par_iter()
                .map(|rec| resolve_candidate_with_witness(rec, budget))
                .collect()
        };

    let mut witnesses = Vec::new();
    for (rec, (outcome, witness_opt)) in sorted.iter().zip(results) {
        match outcome {
            CandidateCheckOutcome::Match => {
                summary.matches_found += 1;
                let total_n_str = match (rec.n_l.parse::<BigUint>(), rec.z.parse::<BigUint>()) {
                    (Ok(n_l), Ok(z)) => (&n_l * &z * &z).to_string(),
                    _ => format!("{}*({})^2", rec.n_l, rec.z),
                };
                let event = SearchEvent::Candidate {
                    len: 0,
                    factors_str: total_n_str,
                    rem_str: String::new(),
                };
                if let Some(r) = reporter {
                    crate::events::send_event(r, event);
                } else if let Ok(json) = serde_json::to_string(&event) {
                    println!("{}", json);
                }
            }
            CandidateCheckOutcome::ProvenNonMatch => {
                summary.resolved_non_matches += 1;
                if let Some(w) = witness_opt {
                    witnesses.push(w);
                }
            }
            CandidateCheckOutcome::Unresolved { .. } => {
                summary.unresolved_count += 1;
            }
        }
    }

    (summary, witnesses)
}

/// Deterministic post-pass that reads unresolved candidate and overflow records from the finalized
/// sidecar log (plus any in-memory pending records), resolves them within `budget`, emits
/// `SearchEvent::Candidate` for any match, writes a deterministic `SidecarResolutionBundle` JSON
/// next to `sidecar_path`, and returns a `SidecarResolutionSummary` whose `unresolved_count` must
/// be added to `math_interruptions`.
pub fn run_sidecar_post_pass(
    sidecar_path: &str,
    budget: SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<SearchEvent>>,
) -> Result<SidecarResolutionSummary, String> {
    let mut records = drain_pending_unresolved_candidates();
    let mut overflow_records: Vec<(String, u32)> = Vec::new();
    let sidecar_exists = std::path::Path::new(sidecar_path).exists();

    let raw_sidecar_sha256 = if sidecar_exists {
        let raw_bytes = std::fs::read(sidecar_path)
            .map_err(|e| format!("Failed to read sidecar log '{}': {}", sidecar_path, e))?;
        let mut hasher = Sha256::new();
        hasher.update(&raw_bytes);
        hex::encode(hasher.finalize())
    } else {
        let mut hasher = Sha256::new();
        hasher.update(b"");
        hex::encode(hasher.finalize())
    };

    if sidecar_exists {
        let file = File::open(sidecar_path)
            .map_err(|e| format!("Failed to open sidecar log '{}': {}", sidecar_path, e))?;
        let reader = BufReader::new(file);
        for (line_idx, line_res) in reader.lines().enumerate() {
            let line = line_res.map_err(|e| {
                format!(
                    "Failed to read line {} of sidecar log '{}': {}",
                    line_idx + 1,
                    sidecar_path,
                    e
                )
            })?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let event: SearchEvent = serde_json::from_str(trimmed).map_err(|e| {
                format!(
                    "Invalid JSON on line {} of sidecar log '{}': {}",
                    line_idx + 1,
                    sidecar_path,
                    e
                )
            })?;
            match event {
                SearchEvent::UnresolvedCandidate {
                    n_l,
                    z,
                    required_s_r,
                    reason,
                } => {
                    records.push(UnresolvedCandidateRecord {
                        n_l,
                        z,
                        required_s_r,
                        reason,
                    });
                }
                SearchEvent::Overflow { p, pow } => {
                    overflow_records.push((p, pow));
                }
                _ => {}
            }
        }
    }

    overflow_records.sort();
    overflow_records.dedup();

    let (mut summary, unresolved_witnesses) =
        resolve_unresolved_candidates_with_witnesses(&records, budget, reporter);
    summary.overflow_count = overflow_records.len();

    let target_max_log10 = crate::policy::get_safe_config().target_max_log10;
    let threshold_bound = BigUint::from(10u32).pow(target_max_log10);

    let mut entries: Vec<SidecarResolutionEntry> = Vec::new();
    for (p_str, pow) in &overflow_records {
        let (ow, valid) = build_overflow_witness(p_str, *pow, &threshold_bound)?;
        if !valid {
            return Err(format!(
                "Overflow record (p={}, pow={}) failed both 512-bit and target_bound (10^{}) checks.",
                p_str, pow, target_max_log10
            ));
        }
        entries.push(SidecarResolutionEntry::Overflow(ow));
    }
    for uw in unresolved_witnesses {
        entries.push(SidecarResolutionEntry::UnresolvedCandidate(uw));
    }

    if summary.matches_found == 0 && (sidecar_exists || !entries.is_empty()) {
        let bundle = SidecarResolutionBundle {
            raw_sidecar_sha256,
            entries,
        };
        let bundle_json = serde_json::to_string_pretty(&bundle)
            .map_err(|e| format!("Failed to serialize sidecar resolution bundle: {}", e))?;
        let mut hasher = Sha256::new();
        hasher.update(bundle_json.as_bytes());
        let bundle_sha256 = hex::encode(hasher.finalize());

        let bundle_path = sidecar_resolution_bundle_path(sidecar_path);
        std::fs::write(&bundle_path, bundle_json.as_bytes()).map_err(|e| {
            format!(
                "Failed to write sidecar resolution bundle '{}': {}",
                bundle_path, e
            )
        })?;
        summary.resolution_bundle_path = Some(bundle_path);
        summary.resolution_bundle_sha256 = Some(bundle_sha256);
    }

    Ok(summary)
}

#[cfg(test)]
#[path = "sidecar_resolver_tests.rs"]
mod tests;
