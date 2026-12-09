//! Precomputed prime sieve and witness discovery engine for omega certificates.

use super::model::{ExpWitness, OmegaEntry, P6Witness};
use super::verifier::{all_fixed, check_exp_wit, check_p6_wit, sigma_pp, sigma_pp_mod};
use super::CATTANEO_PRIME_CHECK_BOUND;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};
use primal::Sieve;

pub struct OmegaPrimeTable {
    sieve: Sieve,
    cattaneo_small: Vec<u64>,
}

impl OmegaPrimeTable {
    pub fn new() -> Self {
        let sieve = Sieve::new((CATTANEO_PRIME_CHECK_BOUND - 1) as usize);
        let cattaneo_small: Vec<u64> = sieve
            .primes_from(5)
            .take_while(|&p| p <= 10_000)
            .filter(|&p| p % 8 == 5 || p % 8 == 7)
            .map(|p| p as u64)
            .collect();
        Self {
            sieve,
            cattaneo_small,
        }
    }

    pub fn is_prime(&self, n: u64) -> bool {
        if n < CATTANEO_PRIME_CHECK_BOUND {
            self.sieve.is_prime(n as usize)
        } else {
            primal::is_prime(n)
        }
    }

    pub fn next_prime_gt(&self, n: u64) -> u64 {
        let mut x = if n < 2 {
            2
        } else if n == 2 {
            3
        } else if n.is_multiple_of(2) {
            n + 1
        } else {
            n + 2
        };
        while !self.is_prime(x) {
            x += 2;
        }
        x
    }

    pub fn first_k_primes_gt(&self, last_p: u64, k: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(k);
        let mut cur = last_p;
        for _ in 0..k {
            cur = self.next_prime_gt(cur);
            out.push(cur);
        }
        out
    }

    pub fn primes_in_open(&self, lo: u64, hi: u64) -> Vec<u64> {
        let mut out = Vec::new();
        let mut cur = lo;
        loop {
            cur = self.next_prime_gt(cur);
            if cur >= hi {
                break;
            }
            out.push(cur);
        }
        out
    }

    pub fn find_exp_witness(&self, es: &[OmegaEntry], p: u64, k: u32) -> Option<ExpWitness> {
        if check_exp_wit(es, p, k, &ExpWitness::Mod8) {
            return Some(ExpWitness::Mod8);
        }
        if check_exp_wit(es, p, k, &ExpWitness::Mod3) {
            return Some(ExpWitness::Mod3);
        }
        for entry in es {
            if entry.p != p && sigma_pp_mod(p, k, entry.p) == 0 {
                return Some(ExpWitness::Coprime { q: entry.p });
            }
        }
        // Fast trial-div against small primes q ≡ 5, 7 (mod 8)
        for &q in &self.cattaneo_small {
            if sigma_pp_mod(p, k, q) == 0 {
                return Some(ExpWitness::Cattaneo { q });
            }
        }
        // Factor sigma(p^k) when it fits in <= 10^16 to catch larger Cattaneo witnesses < 1026^2
        if k <= 16 {
            let s = sigma_pp(p, k);
            if let Some(s128) = s.to_u128() {
                if s128 > 1 && s128 <= 10_000_000_000_000_000u128 {
                    let fac = prime_factorization::Factorization::run(s128);
                    for f in fac.factors {
                        if let Ok(q) = u64::try_from(f) {
                            if q < CATTANEO_PRIME_CHECK_BOUND
                                && q != 2
                                && (q % 8 == 5 || q % 8 == 7)
                                && self.is_prime(q)
                            {
                                return Some(ExpWitness::Cattaneo { q });
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// Finds the smallest even exponent `e >= start_e` not refuted by any `ExpWitness`,
    /// returning `(e, wits)` where `wits` witnesses `start_e, start_e + 2, ..., e - 2`.
    pub fn find_min_valid_exp(
        &self,
        es: &[OmegaEntry],
        p: u64,
        start_e: u32,
        max_exp: u32,
    ) -> (u32, Vec<(u32, ExpWitness)>) {
        let mut e = start_e;
        let mut wits = Vec::new();
        while e < max_exp {
            if let Some(w) = self.find_exp_witness(es, p, e) {
                wits.push((e, w));
                e += 2;
            } else {
                break;
            }
        }
        (e, wits)
    }

    pub fn find_smallest_divisor(&self, n: u64) -> Option<u64> {
        if n <= 3 || self.is_prime(n) {
            return None;
        }
        let fac = prime_factorization::Factorization::run(n);
        fac.factors.into_iter().find(|&d| d > 1 && d < n)
    }

    pub fn find_p6_witness(
        &self,
        es: &[OmegaEntry],
        l_num: &BigUint,
        l_den: &BigUint,
        u_num: &BigUint,
        u_den: &BigUint,
        x: u64,
    ) -> Option<P6Witness> {
        if !self.is_prime(x) {
            let d = self.find_smallest_divisor(x)?;
            return Some(P6Witness::Comp { d });
        }
        if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::MinExp) {
            return Some(P6Witness::MinExp);
        }
        if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::Split2) {
            return Some(P6Witness::Split2);
        }
        if all_fixed(es) {
            if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::ModM) {
                return Some(P6Witness::ModM);
            }
            let two_m = l_den << 1usize;
            if l_num < &two_m && l_num >= &BigUint::one() {
                let d = l_num * l_num
                    + BigUint::from(4u32) * (&two_m - l_num) * (l_num - BigUint::one());
                let s = d.sqrt();
                let wit = P6Witness::Disc { s: s.to_string() };
                if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &wit) {
                    return Some(wit);
                }
            }
        }
        None
    }
}

impl Default for OmegaPrimeTable {
    fn default() -> Self {
        Self::new()
    }
}
