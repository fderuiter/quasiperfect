use crate::math::modular::{
    add_mod_u256, gcd_u128, gcd_u256, modpow_u256, mul_mod_u128, mul_mod_u256, pow_mod_u128,
};
use crate::types::Uint;
use crate::types::UintExt;
use prime_factorization::Factorization;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

fn deserialize_decimal_string<'de, D>(deserializer: D) -> Result<String, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct DecimalStringVisitor;

    impl<'de> serde::de::Visitor<'de> for DecimalStringVisitor {
        type Value = String;

        fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
            formatter.write_str("a decimal string or non-negative integer")
        }

        fn visit_u64<E>(self, v: u64) -> Result<String, E> {
            Ok(v.to_string())
        }

        fn visit_u128<E>(self, v: u128) -> Result<String, E> {
            Ok(v.to_string())
        }

        fn visit_str<E>(self, v: &str) -> Result<String, E> {
            Ok(v.to_string())
        }

        fn visit_string<E>(self, v: String) -> Result<String, E> {
            Ok(v)
        }
    }

    deserializer.deserialize_any(DecimalStringVisitor)
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CompositenessWitness {
    #[serde(deserialize_with = "deserialize_decimal_string")]
    pub candidate: String,
    pub witness_type: String,
    #[serde(deserialize_with = "deserialize_decimal_string")]
    pub witness: String,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct PrimeFactorPower {
    #[serde(deserialize_with = "deserialize_decimal_string")]
    pub p: String,
    pub e: u32,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PrimalityCertificate {
    SmallPrime {
        #[serde(deserialize_with = "deserialize_decimal_string")]
        n: String,
    },
    Pocklington {
        #[serde(deserialize_with = "deserialize_decimal_string")]
        n: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        a: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        f: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        r: String,
        factors: Vec<PrimeFactorPower>,
        sub_certs: Vec<PrimalityCertificate>,
    },
    Bls {
        #[serde(deserialize_with = "deserialize_decimal_string")]
        n: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        a: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        f: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        r: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        bls_s: String,
        #[serde(deserialize_with = "deserialize_decimal_string")]
        bls_r: String,
        factors: Vec<PrimeFactorPower>,
        sub_certs: Vec<PrimalityCertificate>,
    },
}

const COMPOSITENESS_WITNESS_SHARDS: usize = 64;

#[repr(align(64))]
struct WitnessShard {
    bucket: Mutex<Vec<CompositenessWitness>>,
}

impl WitnessShard {
    const fn new() -> Self {
        Self {
            bucket: Mutex::new(Vec::new()),
        }
    }
}

static COMPOSITENESS_WITNESSES: [WitnessShard; COMPOSITENESS_WITNESS_SHARDS] =
    [const { WitnessShard::new() }; COMPOSITENESS_WITNESS_SHARDS];

static NEXT_WITNESS_SHARD_SLOT: AtomicUsize = AtomicUsize::new(0);
static COMPOSITENESS_WITNESS_RECORDING_ENABLED: AtomicBool = AtomicBool::new(true);
static COMPOSITENESS_WITNESS_DISABLE_DEPTH: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
thread_local! {
    static WITNESS_SHARD_MUTEX_ACQUISITIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_witness_shard_mutex_acquisitions() {
    WITNESS_SHARD_MUTEX_ACQUISITIONS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn witness_shard_mutex_acquisitions() -> usize {
    WITNESS_SHARD_MUTEX_ACQUISITIONS.with(|c| c.get())
}

thread_local! {
    static WITNESS_SHARD_SLOT: usize =
        NEXT_WITNESS_SHARD_SLOT.fetch_add(1, Ordering::Relaxed) % COMPOSITENESS_WITNESS_SHARDS;
    static SCOPED_COMPOSITENESS_WITNESSES: std::cell::RefCell<Option<Vec<CompositenessWitness>>> =
        const { std::cell::RefCell::new(None) };
}

fn current_witness_shard_index() -> usize {
    WITNESS_SHARD_SLOT.with(|&slot| slot)
}

fn is_scoped_witness_capture_active() -> bool {
    SCOPED_COMPOSITENESS_WITNESSES.with(|slot| slot.borrow().is_some())
}

pub fn is_compositeness_witness_recording_enabled() -> bool {
    COMPOSITENESS_WITNESS_RECORDING_ENABLED.load(Ordering::Relaxed)
        && COMPOSITENESS_WITNESS_DISABLE_DEPTH.load(Ordering::Acquire) == 0
}

pub fn set_compositeness_witness_recording_enabled(enabled: bool) -> bool {
    COMPOSITENESS_WITNESS_RECORDING_ENABLED.swap(enabled, Ordering::AcqRel)
}

pub struct CompositenessWitnessRecordingGuard;

impl CompositenessWitnessRecordingGuard {
    pub fn disable() -> Self {
        COMPOSITENESS_WITNESS_DISABLE_DEPTH.fetch_add(1, Ordering::AcqRel);
        Self
    }
}

impl Drop for CompositenessWitnessRecordingGuard {
    fn drop(&mut self) {
        COMPOSITENESS_WITNESS_DISABLE_DEPTH.fetch_sub(1, Ordering::AcqRel);
    }
}

pub struct ScopedCompositenessWitnessGuard;

impl ScopedCompositenessWitnessGuard {
    pub fn begin() -> Self {
        SCOPED_COMPOSITENESS_WITNESSES.with(|slot| {
            *slot.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub fn take(self) -> Vec<CompositenessWitness> {
        let taken = SCOPED_COMPOSITENESS_WITNESSES
            .with(|slot| slot.borrow_mut().take())
            .unwrap_or_default();
        std::mem::forget(self);
        taken
    }
}

impl Drop for ScopedCompositenessWitnessGuard {
    fn drop(&mut self) {
        SCOPED_COMPOSITENESS_WITNESSES.with(|slot| {
            *slot.borrow_mut() = None;
        });
    }
}

pub fn clear_compositeness_witnesses() {
    for shard in &COMPOSITENESS_WITNESSES {
        if let Ok(mut lock) = shard.bucket.lock() {
            lock.clear();
        }
    }
}

pub fn get_compositeness_witnesses() -> Vec<CompositenessWitness> {
    let mut all = Vec::new();
    for shard in &COMPOSITENESS_WITNESSES {
        if let Ok(lock) = shard.bucket.lock() {
            all.extend(lock.iter().cloned());
        }
    }
    all
}

pub fn add_compositeness_witness(witness: CompositenessWitness) {
    let captured_locally = SCOPED_COMPOSITENESS_WITNESSES.with(|slot| {
        if let Some(ref mut local_vec) = *slot.borrow_mut() {
            local_vec.push(witness.clone());
            true
        } else {
            false
        }
    });
    if !captured_locally && is_compositeness_witness_recording_enabled() {
        let shard = &COMPOSITENESS_WITNESSES[current_witness_shard_index()];
        #[cfg(test)]
        WITNESS_SHARD_MUTEX_ACQUISITIONS.with(|c| c.set(c.get() + 1));
        if let Ok(mut lock) = shard.bucket.lock() {
            lock.push(witness);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactorizationResult {
    Complete(smallvec::SmallVec<[Uint; 8]>),
    Partial {
        known_factors: smallvec::SmallVec<[Uint; 8]>,
        remaining: Uint,
    },
    Failure(Uint),
}

impl FactorizationResult {
    pub fn is_complete(&self) -> bool {
        matches!(self, FactorizationResult::Complete(_))
    }

    pub fn factors(&self) -> &[Uint] {
        match self {
            FactorizationResult::Complete(f) => f.as_slice(),
            FactorizationResult::Partial { known_factors, .. } => known_factors.as_slice(),
            FactorizationResult::Failure(_) => &[],
        }
    }
}

const TRIAL_SIEVE_MAX_SPF_LIMIT: u64 = 10_000_000;

static TRIAL_SIEVE_CACHE: OnceLock<RwLock<HashMap<u64, Arc<TrialSieve>>>> = OnceLock::new();

pub struct TrialSieve {
    pub small_primes: Vec<u64>,
    pub spf: Vec<u32>,
}

impl TrialSieve {
    /// Returns a process-wide cached `Arc<TrialSieve>` keyed by the effective trial limit
    /// (`limit.min(TRIAL_SIEVE_MAX_SPF_LIMIT)`), constructing it on first miss.
    pub fn cached(limit: u64) -> Arc<Self> {
        Self::cached_with_status(limit).0
    }

    /// Returns `(sieve, built)` from the process-wide `TrialSieve` cache, where `built` is
    /// `true` iff this call experienced a cache miss and constructed a new `TrialSieve`.
    pub fn cached_with_status(limit: u64) -> (Arc<Self>, bool) {
        let effective_limit = limit.min(TRIAL_SIEVE_MAX_SPF_LIMIT);
        let cache = TRIAL_SIEVE_CACHE.get_or_init(|| RwLock::new(HashMap::new()));

        {
            let guard = cache.read().unwrap_or_else(|e| e.into_inner());
            if let Some(existing) = guard.get(&effective_limit) {
                return (Arc::clone(existing), false);
            }
        }

        let mut guard = cache.write().unwrap_or_else(|e| e.into_inner());
        if let Some(existing) = guard.get(&effective_limit) {
            return (Arc::clone(existing), false);
        }

        let sieve = Arc::new(Self::new(effective_limit));
        guard.insert(effective_limit, Arc::clone(&sieve));
        (sieve, true)
    }

    pub fn new(limit: u64) -> Self {
        let prime_limit = limit.min(SIEVE_PRIME_GUARD_CUTOFF) as usize;
        let small_primes: Vec<u64> = if prime_limit >= SIEVE_PRIME_GUARD_CUTOFF as usize {
            cached_primes_under_10000().to_vec()
        } else if prime_limit >= 2 {
            let cached = cached_primes_under_10000();
            let end = cached.partition_point(|&p| p <= prime_limit as u64);
            cached[..end].to_vec()
        } else {
            Vec::new()
        };

        // SPF lookup table up to min(limit, 10_000_000)
        let spf_limit = limit.min(TRIAL_SIEVE_MAX_SPF_LIMIT) as usize;
        let mut spf = vec![0u32; spf_limit + 1];
        if spf_limit >= 2 {
            for (i, slot) in spf.iter_mut().enumerate().skip(2) {
                *slot = i as u32;
            }
            let mut i = 2;
            while i * i <= spf_limit {
                if spf[i] == i as u32 {
                    let mut j = i * i;
                    while j <= spf_limit {
                        if spf[j] == j as u32 {
                            spf[j] = i as u32;
                        }
                        j += i;
                    }
                }
                i += 1;
            }
        }

        TrialSieve { small_primes, spf }
    }

    /// Write prime factors using the SPF table directly into `factors` without heap allocation.
    /// Returns `true` if `n` was completely factored via SPF, or `false` otherwise (leaving
    /// `factors` unchanged).
    pub fn extend_spf_factors(
        &self,
        mut n: u64,
        factors: &mut smallvec::SmallVec<[Uint; 8]>,
    ) -> bool {
        if n <= 1 || (n as usize) >= self.spf.len() {
            return false;
        }
        let initial_len = factors.len();
        while n > 1 && (n as usize) < self.spf.len() {
            let p = self.spf[n as usize] as u64;
            if p == 0 {
                factors.truncate(initial_len);
                return false;
            }
            factors.push(Uint::from_u64(p));
            n /= p;
        }
        if n == 1 {
            true
        } else {
            factors.truncate(initial_len);
            false
        }
    }

    fn trial_division_primes(&self) -> &[u64] {
        if self
            .small_primes
            .last()
            .is_none_or(|&p| p <= SIEVE_PRIME_GUARD_CUTOFF)
        {
            &self.small_primes
        } else {
            let end = self
                .small_primes
                .partition_point(|&p| p <= SIEVE_PRIME_GUARD_CUTOFF);
            &self.small_primes[..end]
        }
    }

    /// Retrieve prime factors using SPF table for small n (<= 10^7) in O(1) time.
    pub fn get_spf_factors(&self, mut n: u64) -> Option<Vec<u64>> {
        if n <= 1 || (n as usize) >= self.spf.len() {
            return None;
        }
        let mut factors = Vec::new();
        while n > 1 && (n as usize) < self.spf.len() {
            let p = self.spf[n as usize] as u64;
            if p == 0 {
                return None;
            }
            factors.push(p);
            n /= p;
        }
        if n == 1 {
            Some(factors)
        } else {
            None
        }
    }

    pub fn trial_factor_only(&self, mut n: Uint) -> (smallvec::SmallVec<[Uint; 8]>, Uint) {
        if n <= Uint::one() {
            return (smallvec::SmallVec::new(), Uint::one());
        }
        let mut factors = smallvec::SmallVec::<[Uint; 8]>::new();

        if let Some(mut n64) = n.try_as_u64() {
            // Fast-path: O(1) factor retrieval via SPF lookup table
            if self.extend_spf_factors(n64, &mut factors) {
                return (factors, Uint::one());
            }

            // 64-bit primitive division loop
            for &p in &self.small_primes {
                if p * p > n64 {
                    break;
                }
                while n64 % p == 0 {
                    factors.push(Uint::from_u64(p));
                    n64 /= p;
                    if self.extend_spf_factors(n64, &mut factors) {
                        n64 = 1;
                        break;
                    }
                }
                if n64 == 1 {
                    break;
                }
            }

            if n64 > 1 {
                let limit = self.small_primes.last().copied().unwrap_or(2);
                if n64 <= limit * limit {
                    factors.push(Uint::from_u64(n64));
                    (factors, Uint::one())
                } else {
                    (factors, Uint::from_u64(n64))
                }
            } else {
                (factors, Uint::one())
            }
        } else {
            // n > u64::MAX: Trial division on Uint
            for &p in &self.small_primes {
                let p_u = Uint::from_u64(p);
                if p_u * p_u > n {
                    break;
                }
                while n % p_u == Uint::zero() {
                    factors.push(p_u);
                    n /= p_u;

                    if let Some(mut n64) = n.try_as_u64() {
                        if self.extend_spf_factors(n64, &mut factors) {
                            return (factors, Uint::one());
                        }

                        for &p2 in &self.small_primes {
                            if p2 * p2 > n64 {
                                break;
                            }
                            while n64 % p2 == 0 {
                                factors.push(Uint::from_u64(p2));
                                n64 /= p2;
                                if self.extend_spf_factors(n64, &mut factors) {
                                    n64 = 1;
                                    break;
                                }
                            }
                            if n64 == 1 {
                                break;
                            }
                        }

                        if n64 > 1 {
                            let limit = self.small_primes.last().copied().unwrap_or(2);
                            if n64 <= limit * limit {
                                factors.push(Uint::from_u64(n64));
                                return (factors, Uint::one());
                            } else {
                                return (factors, Uint::from_u64(n64));
                            }
                        } else {
                            return (factors, Uint::one());
                        }
                    }
                }
            }

            if n > Uint::one() {
                let limit_u = Uint::from_u64(self.small_primes.last().copied().unwrap_or(2));
                if n <= limit_u * limit_u {
                    factors.push(n);
                    (factors, Uint::one())
                } else {
                    (factors, n)
                }
            } else {
                (factors, Uint::one())
            }
        }
    }

    pub fn factor(&self, n: Uint) -> FactorizationResult {
        if n <= Uint::one() {
            return FactorizationResult::Complete(smallvec::SmallVec::new());
        }
        let (mut factors, remaining) = self.trial_factor_only(n);
        if remaining > Uint::one() {
            let rho_res = rho_factor_u256(remaining);
            match rho_res {
                FactorizationResult::Complete(v) => {
                    factors.extend(v);
                    factors.sort_unstable();
                    FactorizationResult::Complete(factors)
                }
                FactorizationResult::Partial {
                    known_factors,
                    remaining: rem,
                } => {
                    factors.extend(known_factors);
                    factors.sort_unstable();
                    FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: rem,
                    }
                }
                FactorizationResult::Failure(u) => {
                    factors.sort_unstable();
                    FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: u,
                    }
                }
            }
        } else {
            factors.sort_unstable();
            FactorizationResult::Complete(factors)
        }
    }
}

#[cfg(test)]
std::thread_local! {
    static RHO_FACTOR_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static POCKLINGTON_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static U512_TRIAL_DIV_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_rho_factor_call_count() {
    RHO_FACTOR_CALLS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn rho_factor_call_count() -> u64 {
    RHO_FACTOR_CALLS.with(|c| c.get())
}

#[cfg(test)]
pub(crate) fn reset_pocklington_call_count() {
    POCKLINGTON_CALLS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn pocklington_call_count() -> u64 {
    POCKLINGTON_CALLS.with(|c| c.get())
}

#[cfg(test)]
pub(crate) fn reset_u512_trial_div_call_count() {
    U512_TRIAL_DIV_CALLS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn u512_trial_div_call_count() -> u64 {
    U512_TRIAL_DIV_CALLS.with(|c| c.get())
}

pub fn rho_factor_u256(mut n: Uint) -> FactorizationResult {
    #[cfg(test)]
    RHO_FACTOR_CALLS.with(|c| c.set(c.get() + 1));

    if n <= Uint::one() {
        return FactorizationResult::Complete(smallvec::SmallVec::new());
    }

    let mut twos = smallvec::SmallVec::<[Uint; 8]>::new();
    while n & Uint::one() == Uint::zero() {
        twos.push(Uint::from_u128(2));
        n >>= 1;
    }

    if n == Uint::one() {
        return FactorizationResult::Complete(twos);
    }

    let res = rho_factor_u256_internal(n);
    if twos.is_empty() {
        return res;
    }

    match res {
        FactorizationResult::Complete(v) => {
            twos.extend(v);
            twos.sort_unstable();
            FactorizationResult::Complete(twos)
        }
        FactorizationResult::Partial {
            known_factors,
            remaining,
        } => {
            twos.extend(known_factors);
            twos.sort_unstable();
            FactorizationResult::Partial {
                known_factors: twos,
                remaining,
            }
        }
        FactorizationResult::Failure(rem) => {
            twos.sort_unstable();
            FactorizationResult::Partial {
                known_factors: twos,
                remaining: rem,
            }
        }
    }
}

fn rho_factor_u256_internal(n: Uint) -> FactorizationResult {
    if verified_is_prime(n) {
        return FactorizationResult::Complete(smallvec::smallvec![n]);
    }

    rho_factor_composite_u256_inner(n)
}

fn rho_factor_composite_u256(n: Uint) -> FactorizationResult {
    #[cfg(test)]
    RHO_FACTOR_CALLS.with(|c| c.set(c.get() + 1));

    rho_factor_composite_u256_inner(n)
}

fn rho_factor_composite_u256_inner(n: Uint) -> FactorizationResult {
    let limit_256 = (Uint::one() << 256) - Uint::one();
    if n > limit_256 {
        return FactorizationResult::Partial {
            known_factors: smallvec::SmallVec::new(),
            remaining: n,
        };
    }

    if let Some(d) = pollard_rho_brent_u256(n) {
        let res_d = rho_factor_u256(d);
        let res_rem = rho_factor_u256(n / d);

        match (res_d, res_rem) {
            (FactorizationResult::Complete(mut f1), FactorizationResult::Complete(f2)) => {
                f1.extend(f2);
                f1.sort_unstable();
                FactorizationResult::Complete(f1)
            }
            (f1, f2) => {
                let mut known = smallvec::SmallVec::<[Uint; 8]>::new();
                let mut rem = Uint::one();

                match f1 {
                    FactorizationResult::Complete(v) => known.extend(v),
                    FactorizationResult::Partial {
                        known_factors,
                        remaining,
                    } => {
                        known.extend(known_factors);
                        rem *= remaining;
                    }
                    FactorizationResult::Failure(u) => rem *= u,
                };
                match f2 {
                    FactorizationResult::Complete(v) => known.extend(v),
                    FactorizationResult::Partial {
                        known_factors,
                        remaining,
                    } => {
                        known.extend(known_factors);
                        rem *= remaining;
                    }
                    FactorizationResult::Failure(u) => rem *= u,
                };

                known.sort_unstable();
                if rem > Uint::one() {
                    FactorizationResult::Partial {
                        known_factors: known,
                        remaining: rem,
                    }
                } else {
                    FactorizationResult::Complete(known)
                }
            }
        }
    } else if let Some(n_u128) = n.try_as_u128() {
        if let Ok(fact) = catch_unwind(|| Factorization::run(n_u128)) {
            let mut v: smallvec::SmallVec<[Uint; 8]> =
                fact.factors.into_iter().map(Uint::from_u128).collect();
            v.sort_unstable();
            // Treat third-party factorization strictly as an untrusted hint:
            // require exact product equality and a valid primality certificate for every factor.
            let mut prod = Uint::one();
            let mut all_verified = !v.is_empty();
            for &p in &v {
                if p <= Uint::one() || generate_pocklington_certificate(p).is_none() {
                    all_verified = false;
                    break;
                }
                match prod.checked_mul(p) {
                    Some(next) => prod = next,
                    None => {
                        all_verified = false;
                        break;
                    }
                }
            }
            if all_verified && prod == n {
                FactorizationResult::Complete(v)
            } else {
                FactorizationResult::Failure(n)
            }
        } else {
            FactorizationResult::Failure(n)
        }
    } else {
        FactorizationResult::Failure(n)
    }
}

#[inline]
fn add_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    let a = if a >= m { a % m } else { a };
    let b = if b >= m { b % m } else { b };
    if a >= m - b {
        a - (m - b)
    } else {
        a + b
    }
}

fn pollard_rho_brent_u128(n: u128) -> Option<u128> {
    if n <= 1 {
        return None;
    }
    if n & 1 == 0 {
        return Some(2);
    }
    let max_batch = crate::profile::get_profile().pollard_rho_batch_size;
    let iter_limit = crate::lean_ffi::get_pollard_rho_iteration_limit();

    for c in 1..5u128 {
        let mut x = 2u128;
        let mut y = 2u128;
        let mut d = 1u128;

        let f = |v: u128| -> u128 { add_mod_u128(mul_mod_u128(v, v, n), c, n) };

        let mut q = 1u128;
        let mut ys = 0u128;
        let mut r = 1u32;

        while d == 1 {
            x = y;
            for _ in 0..r {
                y = f(y);
            }
            let mut k = 0u32;
            while k < r && d == 1 {
                ys = y;
                let batch = (r - k).min(max_batch);
                for _ in 0..batch {
                    y = f(y);
                    let diff = x.abs_diff(y);
                    q = mul_mod_u128(q, diff, n);
                }
                d = gcd_u128(q, n);
                k += batch;
            }
            r *= 2;
            if r > iter_limit {
                break;
            }
        }

        if d != 1 && d != n {
            return Some(d);
        }
        if d == n {
            loop {
                ys = f(ys);
                let diff = x.abs_diff(ys);
                d = gcd_u128(diff, n);
                if d != 1 {
                    break;
                }
            }
            if d != n {
                return Some(d);
            }
        }
    }
    None
}

pub fn pollard_rho_brent_u256(n: Uint) -> Option<Uint> {
    if n & Uint::one() == Uint::zero() {
        return Some(Uint::from_u128((2u32) as u128));
    }
    if let Some(n_u128) = n.try_as_u128() {
        return pollard_rho_brent_u128(n_u128).map(Uint::from_u128);
    }
    for c in 1..5u32 {
        let mut x = Uint::from_u128((2u32) as u128);
        let mut y = Uint::from_u128((2u32) as u128);
        let mut d = Uint::one();

        let c_u = Uint::from_u128((c) as u128);
        let f = |x: Uint| -> Uint { add_mod_u256(mul_mod_u256(x, x, n), c_u, n) };

        let mut q = Uint::one();
        let mut ys = Uint::zero();
        let mut r = 1u32;

        while d == Uint::one() {
            x = y;
            for _ in 0..r {
                y = f(y);
            }
            let mut k = 0u32;
            while k < r && d == Uint::one() {
                ys = y;
                let batch = r - k;
                let batch = if batch > crate::profile::get_profile().pollard_rho_batch_size {
                    crate::profile::get_profile().pollard_rho_batch_size
                } else {
                    batch
                };
                for _ in 0..batch {
                    y = f(y);
                    let diff = if x > y { x - y } else { y - x };
                    q = mul_mod_u256(q, diff, n);
                }
                d = gcd_u256(q, n);
                k += batch;
            }
            r *= 2;
            if r > crate::lean_ffi::get_pollard_rho_iteration_limit() {
                break;
            }
        }

        if d != Uint::one() && d != n {
            return Some(d);
        }
        if d == n {
            loop {
                ys = f(ys);
                let diff = if x > ys { x - ys } else { ys - x };
                d = gcd_u256(diff, n);
                if d != Uint::one() {
                    break;
                }
            }
            if d != n {
                return Some(d);
            }
        }
    }
    None
}

pub fn find_compositeness_witness(n: Uint) -> Option<CompositenessWitness> {
    if n <= Uint::one() {
        return None;
    }

    if let Some(n_u64) = n.try_as_u64() {
        let bases_12: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
        for &b in &bases_12 {
            if n_u64 == b {
                return None;
            }
            if n_u64.is_multiple_of(b) {
                return Some(CompositenessWitness {
                    candidate: n_u64.to_string(),
                    witness_type: "divisor".to_string(),
                    witness: b.to_string(),
                });
            }
        }

        let n_u128 = n_u64 as u128;
        let n_minus_1 = n_u128 - 1;
        let d_raw = n_u64 - 1;
        let s = d_raw.trailing_zeros();
        let d = (d_raw >> s) as u128;

        for &base in &bases_12 {
            let mut x = pow_mod_u128(base as u128, d, n_u128);
            if x == 1 || x == n_minus_1 {
                continue;
            }
            let mut composite = true;
            for _ in 0..(s - 1) {
                x = mul_mod_u128(x, x, n_u128);
                if x == 1 {
                    return Some(CompositenessWitness {
                        candidate: n_u64.to_string(),
                        witness_type: "miller_rabin".to_string(),
                        witness: base.to_string(),
                    });
                }
                if x == n_minus_1 {
                    composite = false;
                    break;
                }
            }
            if composite {
                return Some(CompositenessWitness {
                    candidate: n_u64.to_string(),
                    witness_type: "miller_rabin".to_string(),
                    witness: base.to_string(),
                });
            }
        }

        return None;
    }

    let bases: [u32; 20] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    ];
    for &b in &bases {
        let b_u = Uint::from_u32(b);
        if n % b_u == Uint::zero() {
            return Some(CompositenessWitness {
                candidate: n.to_string(),
                witness_type: "divisor".to_string(),
                witness: b.to_string(),
            });
        }
    }

    let mut d = n - Uint::one();
    let mut s = 0u32;
    while d & Uint::one() == Uint::zero() {
        d >>= 1;
        s += 1;
    }
    let n_minus_1 = n - Uint::one();

    for &base_u32 in &bases {
        let a = Uint::from_u32(base_u32);
        if a >= n {
            continue;
        }
        let mut x = modpow_u256(a, d, n);
        if x == Uint::one() || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 0..s.saturating_sub(1) {
            x = mul_mod_u256(x, x, n);
            if x == Uint::one() {
                return Some(CompositenessWitness {
                    candidate: n.to_string(),
                    witness_type: "miller_rabin".to_string(),
                    witness: base_u32.to_string(),
                });
            }
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return Some(CompositenessWitness {
                candidate: n.to_string(),
                witness_type: "miller_rabin".to_string(),
                witness: base_u32.to_string(),
            });
        }
    }

    None
}

pub fn verified_is_prime_low(n: Uint) -> bool {
    let Some(n_u64) = n.try_as_u64() else {
        return false;
    };
    if n_u64 <= 1 {
        return false;
    }
    let bases_12: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &b in &bases_12 {
        if n_u64 == b {
            return true;
        }
        if n_u64.is_multiple_of(b) {
            return false;
        }
    }

    let n_u128 = n_u64 as u128;
    let n_minus_1 = n_u128 - 1;
    let d_raw = n_u64 - 1;
    let s = d_raw.trailing_zeros();
    let d = (d_raw >> s) as u128;

    for &base in &bases_12 {
        let mut x = pow_mod_u128(base as u128, d, n_u128);
        if x == 1 || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 0..(s - 1) {
            x = mul_mod_u128(x, x, n_u128);
            if x == 1 {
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

const SMALL_PRIME_CERT_LIMIT: u64 = 1026 * 1026;

pub fn generate_pocklington_certificate(n: Uint) -> Option<PrimalityCertificate> {
    generate_pocklington_certificate_inner(n, 0)
}

fn generate_pocklington_certificate_inner(n: Uint, depth: u32) -> Option<PrimalityCertificate> {
    if n <= Uint::one() || depth > 24 {
        return None;
    }
    if let Some(n_u64) = n.try_as_u64() {
        if n_u64 < SMALL_PRIME_CERT_LIMIT {
            return if verified_is_prime_low(n) {
                Some(PrimalityCertificate::SmallPrime {
                    n: n_u64.to_string(),
                })
            } else {
                None
            };
        }
    }
    if n == Uint::from_u32(2) {
        return Some(PrimalityCertificate::SmallPrime { n: "2".to_string() });
    }
    if n % Uint::from_u32(2) == Uint::zero() {
        return None;
    }

    let n_minus_1 = n - Uint::one();
    let mut f = Uint::one();
    let mut factor_powers: Vec<(Uint, u32)> = Vec::new();
    let mut remaining = n_minus_1;

    let small_primes: [u32; 25] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97,
    ];
    for &p in &small_primes {
        let p_u = Uint::from_u32(p);
        if remaining % p_u == Uint::zero() {
            let mut mult = 0u32;
            while remaining % p_u == Uint::zero() {
                f *= p_u;
                remaining /= p_u;
                mult += 1;
            }
            factor_powers.push((p_u, mult));
        }
    }

    let mut is_pocklington = f.checked_mul(f).is_none_or(|f2| f2 > n_minus_1);
    let mut is_bls = if is_pocklington {
        false
    } else {
        f % Uint::from_u32(2) == Uint::zero()
            && (n_minus_1 / f) % Uint::from_u32(2) == Uint::one()
            && f.checked_mul(f)
                .and_then(|f2| f2.checked_mul(f))
                .is_none_or(|f3| f3 > n_minus_1)
    };

    if remaining > Uint::one() && !is_pocklington && !is_bls {
        if generate_pocklington_certificate_inner(remaining, depth + 1).is_some() {
            f *= remaining;
            factor_powers.push((remaining, 1));
        } else {
            let limit_256 = (Uint::one() << 256) - Uint::one();
            if remaining <= limit_256 {
                let mut facs = match quick_factor_u256(remaining) {
                    FactorizationResult::Complete(facs) => facs,
                    FactorizationResult::Partial { known_factors, .. } => known_factors,
                    FactorizationResult::Failure(_) => smallvec::SmallVec::new(),
                };
                facs.sort_unstable();
                let mut idx = 0;
                while idx < facs.len() {
                    let p = facs[idx];
                    let mut mult = 0u32;
                    while idx < facs.len() && facs[idx] == p {
                        f *= p;
                        mult += 1;
                        idx += 1;
                    }
                    factor_powers.push((p, mult));
                }
            }
        }
        is_pocklington = f.checked_mul(f).is_none_or(|f2| f2 > n_minus_1);
        is_bls = if is_pocklington {
            false
        } else {
            f % Uint::from_u32(2) == Uint::zero()
                && (n_minus_1 / f) % Uint::from_u32(2) == Uint::one()
                && f.checked_mul(f)
                    .and_then(|f2| f2.checked_mul(f))
                    .is_none_or(|f3| f3 > n_minus_1)
        };
    }

    if !is_pocklington && !is_bls {
        return None;
    }

    let r_val = n_minus_1 / f;
    if f.checked_mul(r_val) != Some(n_minus_1) {
        return None;
    }

    let mut sub_certs = Vec::with_capacity(factor_powers.len());
    for &(q, _) in &factor_powers {
        let cert = generate_pocklington_certificate_inner(q, depth + 1)?;
        sub_certs.push(cert);
    }

    let bases: [u32; 20] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    ];
    for &base in &bases {
        let a = Uint::from_u32(base);
        if a % n == Uint::zero() {
            continue;
        }
        if modpow_u256(a, n_minus_1, n) != Uint::one() {
            return None;
        }

        let mut valid_a = true;
        for &(q, _) in &factor_powers {
            let exponent = n_minus_1 / q;
            let a_pow = modpow_u256(a, exponent, n);
            if a_pow == Uint::one() {
                valid_a = false;
                break;
            }
            let a_pow_minus_1 = if a_pow == Uint::zero() {
                n - Uint::one()
            } else {
                a_pow - Uint::one()
            };

            if gcd_u256(a_pow_minus_1, n) != Uint::one() {
                valid_a = false;
                break;
            }
        }

        if valid_a {
            let factors_json: Vec<PrimeFactorPower> = factor_powers
                .iter()
                .map(|&(q, e)| PrimeFactorPower {
                    p: q.to_string(),
                    e,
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
            } else if is_bls {
                let two_f = f.checked_mul(Uint::from_u32(2))?;
                let bls_s = r_val / two_f;
                let bls_r = r_val % two_f;

                let bls_ok = if bls_s == Uint::zero() || bls_r > f {
                    true
                } else {
                    match (
                        bls_r.checked_mul(bls_r),
                        Uint::from_u32(8).checked_mul(bls_s),
                    ) {
                        (Some(r_sq), Some(eight_s)) => {
                            if r_sq < eight_s {
                                true
                            } else {
                                let diff = r_sq - eight_s;
                                let t = diff.isqrt();
                                t * t != diff
                            }
                        }
                        _ => false,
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

pub fn generate_and_verify_pocklington(n: Uint) -> bool {
    #[cfg(test)]
    POCKLINGTON_CALLS.with(|c| c.set(c.get() + 1));

    generate_pocklington_certificate(n).is_some()
}

pub fn verified_is_prime(n: Uint) -> bool {
    if n <= Uint::one() {
        return false;
    }

    let threshold = Uint::from_u128(1_u128 << 64);
    if n < threshold {
        if !is_compositeness_witness_recording_enabled() && !is_scoped_witness_capture_active() {
            return verified_is_prime_low(n);
        }
        if let Some(witness) = find_compositeness_witness(n) {
            add_compositeness_witness(witness);
            return false;
        } else {
            return true;
        }
    }

    if let Some(witness) = find_compositeness_witness(n) {
        if is_compositeness_witness_recording_enabled() || is_scoped_witness_capture_active() {
            add_compositeness_witness(witness);
        }
        return false;
    }

    generate_and_verify_pocklington(n)
}

fn cached_primes_under_10000() -> &'static [u64] {
    static PRIMES: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    PRIMES.get_or_init(|| {
        let sieve = primal::Sieve::new(10_000);
        sieve
            .primes_from(2)
            .take_while(|&p| p < 10_000)
            .map(|p| p as u64)
            .collect()
    })
}

fn trial_divide_u64(
    mut n_u64: u64,
    primes: &[u64],
    start_idx: usize,
    trial: Option<&TrialSieve>,
    factors: &mut smallvec::SmallVec<[Uint; 8]>,
) -> u64 {
    if n_u64 <= 1 {
        return n_u64;
    }
    if let Some(sieve) = trial {
        if sieve.extend_spf_factors(n_u64, factors) {
            return 1;
        }
    }
    for &p in &primes[start_idx..] {
        if (p as u128) * (p as u128) > (n_u64 as u128) {
            break;
        }
        while n_u64.is_multiple_of(p) {
            factors.push(Uint::from_u64(p));
            n_u64 /= p;
            if let Some(sieve) = trial {
                if sieve.extend_spf_factors(n_u64, factors) {
                    return 1;
                }
            }
        }
    }
    n_u64
}

fn trial_divide_u128(
    mut n_u128: u128,
    primes: &[u64],
    start_idx: usize,
    trial: Option<&TrialSieve>,
    factors: &mut smallvec::SmallVec<[Uint; 8]>,
) -> Uint {
    for (offset, &p) in primes[start_idx..].iter().enumerate() {
        let p_128 = p as u128;
        if p_128 * p_128 > n_u128 {
            break;
        }
        while n_u128.is_multiple_of(p_128) {
            factors.push(Uint::from_u64(p));
            n_u128 /= p_128;
            if let Ok(n_u64) = u64::try_from(n_u128) {
                return Uint::from_u64(trial_divide_u64(
                    n_u64,
                    primes,
                    start_idx + offset,
                    trial,
                    factors,
                ));
            }
        }
    }
    Uint::from_u128(n_u128)
}

pub fn shared_trial_sieve() -> &'static TrialSieve {
    static SHARED_SIEVE: OnceLock<Arc<TrialSieve>> = OnceLock::new();
    SHARED_SIEVE
        .get_or_init(|| TrialSieve::cached(1_000_000))
        .as_ref()
}

fn trial_divide_u512(
    mut remaining: Uint,
    primes: &[u64],
    trial: Option<&TrialSieve>,
    factors: &mut smallvec::SmallVec<[Uint; 8]>,
) -> Uint {
    if let Some(n64) = remaining.try_as_u64() {
        return Uint::from_u64(trial_divide_u64(n64, primes, 0, trial, factors));
    }
    if let Some(n128) = remaining.try_as_u128() {
        return trial_divide_u128(n128, primes, 0, trial, factors);
    }
    let mut batch_start = 0usize;
    while batch_start < primes.len() {
        let mut batch_prod = 1u64;
        let mut batch_end = batch_start;
        while batch_end < primes.len() {
            let p = primes[batch_end];
            if p <= 1 {
                batch_end += 1;
                continue;
            }
            if let Some(next_prod) = batch_prod.checked_mul(p) {
                batch_prod = next_prod;
                batch_end += 1;
            } else {
                break;
            }
        }
        if batch_end == batch_start {
            batch_start += 1;
            continue;
        }
        #[cfg(test)]
        U512_TRIAL_DIV_CALLS.with(|c| c.set(c.get() + 1));
        let rem_u64 = (remaining % Uint::from_u64(batch_prod)).as_u64();
        for (offset, &p) in primes[batch_start..batch_end].iter().enumerate() {
            if p <= 1 || !rem_u64.is_multiple_of(p) {
                continue;
            }
            let idx = batch_start + offset;
            let p_u = Uint::from_u64(p);
            while remaining % p_u == Uint::zero() {
                factors.push(p_u);
                remaining /= p_u;
                if let Some(rem64) = remaining.try_as_u64() {
                    return Uint::from_u64(trial_divide_u64(rem64, primes, idx, trial, factors));
                }
                if let Some(rem128) = remaining.try_as_u128() {
                    return trial_divide_u128(rem128, primes, idx, trial, factors);
                }
            }
        }
        batch_start = batch_end;
    }
    remaining
}

pub fn quick_factor_u256(n: Uint) -> FactorizationResult {
    if n <= Uint::one() {
        return FactorizationResult::Complete(smallvec::SmallVec::new());
    }

    let primes = cached_primes_under_10000();
    let mut factors = smallvec::SmallVec::<[Uint; 8]>::new();
    let remaining = trial_divide_u512(n, primes, None, &mut factors);

    if remaining > Uint::one() {
        if remaining < Uint::from_u64(100_000_000) || verified_is_prime(remaining) {
            factors.push(remaining);
        } else {
            match rho_factor_composite_u256(remaining) {
                FactorizationResult::Complete(v) => factors.extend(v),
                FactorizationResult::Partial {
                    known_factors,
                    remaining: rem,
                } => {
                    factors.extend(known_factors);
                    factors.sort_unstable();
                    return FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: rem,
                    };
                }
                FactorizationResult::Failure(u) => {
                    factors.sort_unstable();
                    return FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: u,
                    };
                }
            }
        }
    }
    factors.sort_unstable();
    FactorizationResult::Complete(factors)
}

const SIEVE_PRIME_GUARD_CUTOFF: u64 = 10_000;

fn quick_factor_u64_with_sieve(
    mut n64: u64,
    trial: &TrialSieve,
    factors: &mut smallvec::SmallVec<[Uint; 8]>,
) -> FactorizationResult {
    if n64 <= 1 {
        factors.sort_unstable();
        return FactorizationResult::Complete(std::mem::take(factors));
    }

    // Fast-path: O(1) factor retrieval via SPF lookup table
    if trial.extend_spf_factors(n64, factors) {
        factors.sort_unstable();
        return FactorizationResult::Complete(std::mem::take(factors));
    }

    let primes = trial.trial_division_primes();
    let mut hit_sqrt_bound = false;

    // Divide by small primes up to SIEVE_PRIME_GUARD_CUTOFF (10,000)
    for &p in primes {
        if (p as u128) * (p as u128) > (n64 as u128) {
            hit_sqrt_bound = true;
            break;
        }
        while n64.is_multiple_of(p) {
            factors.push(Uint::from_u64(p));
            n64 /= p;
            if trial.extend_spf_factors(n64, factors) {
                n64 = 1;
                break;
            }
        }
        if n64 == 1 {
            break;
        }
    }

    if n64 == 1 {
        factors.sort_unstable();
        return FactorizationResult::Complete(std::mem::take(factors));
    }

    if hit_sqrt_bound {
        factors.push(Uint::from_u64(n64));
        factors.sort_unstable();
        return FactorizationResult::Complete(std::mem::take(factors));
    }

    let n_uint = Uint::from_u64(n64);
    if verified_is_prime(n_uint) {
        factors.push(n_uint);
    } else {
        match rho_factor_composite_u256(n_uint) {
            FactorizationResult::Complete(v) => factors.extend(v),
            FactorizationResult::Partial {
                known_factors,
                remaining,
            } => {
                factors.extend(known_factors);
                factors.sort_unstable();
                return FactorizationResult::Partial {
                    known_factors: std::mem::take(factors),
                    remaining,
                };
            }
            FactorizationResult::Failure(u) => {
                factors.sort_unstable();
                return FactorizationResult::Partial {
                    known_factors: std::mem::take(factors),
                    remaining: u,
                };
            }
        }
    }

    factors.sort_unstable();
    FactorizationResult::Complete(std::mem::take(factors))
}

pub fn quick_factor_u256_with_sieve(n: Uint, trial: &TrialSieve) -> FactorizationResult {
    if n <= Uint::one() {
        return FactorizationResult::Complete(smallvec::SmallVec::new());
    }

    let mut factors = smallvec::SmallVec::<[Uint; 8]>::new();
    if let Some(n64) = n.try_as_u64() {
        return quick_factor_u64_with_sieve(n64, trial, &mut factors);
    }

    // n > u64::MAX: use u128/U512 trial division over primes up to SIEVE_PRIME_GUARD_CUTOFF,
    // downgrading mid-loop to u128 and u64 with immediate SPF lookup.
    let prime_prefix = trial.trial_division_primes();
    let remaining = trial_divide_u512(n, prime_prefix, Some(trial), &mut factors);

    if remaining > Uint::one() {
        if verified_is_prime(remaining) {
            factors.push(remaining);
        } else {
            match rho_factor_composite_u256(remaining) {
                FactorizationResult::Complete(v) => factors.extend(v),
                FactorizationResult::Partial {
                    known_factors,
                    remaining: rem,
                } => {
                    factors.extend(known_factors);
                    factors.sort_unstable();
                    return FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: rem,
                    };
                }
                FactorizationResult::Failure(u) => {
                    factors.sort_unstable();
                    return FactorizationResult::Partial {
                        known_factors: factors,
                        remaining: u,
                    };
                }
            }
        }
    }

    factors.sort_unstable();
    FactorizationResult::Complete(factors)
}

pub fn small_divisors_pub(n: u32) -> Vec<u32> {
    if n == 0 {
        return Vec::new();
    }
    let mut divisors = Vec::new();
    let limit = (n as f64).sqrt() as u32;
    for i in 1..=limit {
        if n.is_multiple_of(i) {
            divisors.push(i);
            if i * i != n {
                divisors.push(n / i);
            }
        }
    }
    divisors.sort_unstable();
    divisors
}

fn factor_sigma_cyclotomic_impl<F>(p: u64, two_e: u32, factor_fn: F) -> FactorizationResult
where
    F: Fn(Uint) -> FactorizationResult,
{
    if two_e == 0 {
        let full_sigma = match crate::lean_ffi::compute_sigma_checked(p, two_e) {
            Some(s) => s,
            None => return FactorizationResult::Failure(Uint::zero()),
        };
        return factor_fn(full_sigma);
    }

    let n = match two_e.checked_add(1) {
        Some(v) => v,
        None => {
            let full_sigma = match crate::lean_ffi::compute_sigma_checked(p, two_e) {
                Some(s) => s,
                None => return FactorizationResult::Failure(Uint::zero()),
            };
            return factor_fn(full_sigma);
        }
    };

    let evals = match crate::lean_ffi::native_cyclotomic_eval_all_divisors(n, &Uint::from_u64(p)) {
        Some(v) => v,
        None => {
            let full_sigma = match crate::lean_ffi::compute_sigma_checked(p, two_e) {
                Some(s) => s,
                None => return FactorizationResult::Failure(Uint::zero()),
            };
            return factor_fn(full_sigma);
        }
    };

    let mut all_known_factors = smallvec::SmallVec::<[Uint; 8]>::new();
    let mut remaining_product = Uint::one();
    let mut any_partial = false;

    for v in evals {
        if v <= Uint::one() {
            continue;
        }
        match factor_fn(v) {
            FactorizationResult::Complete(factors) => {
                all_known_factors.extend(factors);
            }
            FactorizationResult::Partial {
                known_factors,
                remaining,
            } => {
                all_known_factors.extend(known_factors);
                remaining_product *= remaining;
                any_partial = true;
            }
            FactorizationResult::Failure(u) => {
                remaining_product *= u;
                any_partial = true;
            }
        }
    }

    all_known_factors.sort_unstable();

    if any_partial {
        FactorizationResult::Partial {
            known_factors: all_known_factors,
            remaining: remaining_product,
        }
    } else {
        FactorizationResult::Complete(all_known_factors)
    }
}

pub fn factor_sigma_cyclotomic(p: u64, two_e: u32) -> FactorizationResult {
    factor_sigma_cyclotomic_impl(p, two_e, quick_factor_u256)
}

pub fn factor_sigma_cyclotomic_with_sieve(
    p: u64,
    two_e: u32,
    trial: &TrialSieve,
) -> FactorizationResult {
    factor_sigma_cyclotomic_impl(p, two_e, |v| quick_factor_u256_with_sieve(v, trial))
}
