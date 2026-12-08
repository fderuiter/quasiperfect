use crate::biguint_verify::{sigma_square_from_sorted_factors_biguint, CandidateCheckOutcome};
use crate::events::SearchEvent;
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::sync::Mutex;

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

/// Enqueue an unresolved candidate in memory and log it to the hashed sidecar file.
pub fn record_unresolved_candidate(record: UnresolvedCandidateRecord) {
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
        let c = BigUint::from(c_val);
        let mut x = BigUint::from(2u32 + c_val);
        let mut y = x.clone();
        let mut d = one.clone();
        let mut q = one.clone();
        let mut ys = y.clone();
        let mut r = 1u64;

        let step = |v: &BigUint| -> BigUint { (v * v + &c) % n };

        while d == one && *remaining_iters > 0 {
            x = y.clone();
            let steps_r = r.min(*remaining_iters);
            for _ in 0..steps_r {
                y = step(&y);
            }
            *remaining_iters = remaining_iters.saturating_sub(steps_r);

            let mut k = 0u64;
            while k < r && d == one && *remaining_iters > 0 {
                ys = y.clone();
                let batch = (r - k).min(batch_limit).min(*remaining_iters);
                for _ in 0..batch {
                    y = step(&y);
                    let diff = if x > y { &x - &y } else { &y - &x };
                    q = (&q * &diff) % n;
                }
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
                if *remaining_iters == 0 {
                    return None;
                }
                ys = step(&ys);
                *remaining_iters = remaining_iters.saturating_sub(1);
                let diff = if x > ys { &x - &ys } else { &ys - &x };
                d = biguint_gcd(&diff, n);
                if d != one {
                    break;
                }
            }
            if &d != n {
                return Some(d);
            }
        }
    }
    None
}

/// Certify primality of an arbitrary-precision `BigUint` using Pocklington's theorem
/// (when factored part `F` of `n - 1` satisfies `F^2 > n - 1`) or Brillhart-Lehmer-Selfridge
/// (when `F^3 > n - 1`).
pub fn biguint_pocklington_prove_prime(n: &BigUint, budget: SidecarResolutionBudget) -> bool {
    let mut rem = budget.pollard_rho_max_iterations;
    biguint_pocklington_prove_prime_internal(n, budget, &mut rem, 0)
}

fn biguint_pocklington_prove_prime_internal(
    n: &BigUint,
    budget: SidecarResolutionBudget,
    remaining_iters: &mut u64,
    depth: u32,
) -> bool {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if n <= &one {
        return false;
    }
    if n == &two {
        return true;
    }
    if !biguint_miller_rabin_screen(n) {
        return false;
    }

    // For n < 2^64, the deterministic 12-base Miller-Rabin test in biguint_miller_rabin_screen
    // is mathematically complete (Sorenson & Webster 2015).
    if n.bits() <= 64 {
        return true;
    }

    if depth >= 16 {
        return false;
    }

    let n_minus_1 = n - &one;
    let mut f = one.clone();
    let mut unique_prime_factors: Vec<BigUint> = Vec::new();
    let mut rem_n_minus_1 = n_minus_1.clone();

    // Trial divide n - 1 by small primes up to min(trial_division_limit, 10_000)
    let td_limit = budget.trial_division_limit.min(10_000);
    let mut d = 2u64;
    while d <= td_limit && !rem_n_minus_1.is_one() {
        let d_big = BigUint::from(d);
        if (&rem_n_minus_1 % &d_big).is_zero() {
            unique_prime_factors.push(d_big.clone());
            while (&rem_n_minus_1 % &d_big).is_zero() {
                f *= &d_big;
                rem_n_minus_1 /= &d_big;
            }
            if &f * &f > n_minus_1 {
                break;
            }
        }
        d = if d == 2 { 3 } else { d + 2 };
    }

    let mut is_pocklington = &f * &f > n_minus_1;
    let mut is_bls = !is_pocklington && (&f * &f * &f > n_minus_1);

    if rem_n_minus_1 > one && !is_pocklington && !is_bls {
        let sub_fact = biguint_factor_internal(&rem_n_minus_1, budget, remaining_iters, depth + 1);
        let found = match sub_fact {
            BigUintFactorization::Complete(v) => v,
            BigUintFactorization::Incomplete { known_factors, .. } => known_factors,
        };
        let mut last: Option<BigUint> = None;
        for p in found {
            f *= &p;
            if last.as_ref() != Some(&p) {
                unique_prime_factors.push(p.clone());
                last = Some(p);
            }
        }
        is_pocklington = &f * &f > n_minus_1;
        is_bls = !is_pocklington && (&f * &f * &f > n_minus_1);
    }

    if !is_pocklington && !is_bls {
        return false;
    }

    let max_bases = (budget.pocklington_max_bases as usize).min(MR_BASES.len());
    for &base in &MR_BASES[..max_bases] {
        let a = BigUint::from(base);
        if (&a % n).is_zero() {
            continue;
        }
        if a.modpow(&n_minus_1, n) != one {
            return false;
        }

        let mut valid_a = true;
        for q in &unique_prime_factors {
            let exp = &n_minus_1 / q;
            let a_pow = a.modpow(&exp, n);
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
            if is_pocklington {
                return true;
            }
            if is_bls {
                let r_val = &n_minus_1 / &f;
                let double_f = &f << 1usize;
                let q_div = &r_val / &double_f;
                let r_rem = &r_val % &double_f;
                let (q, r, r_is_negative) = if r_rem <= f {
                    (q_div, r_rem, false)
                } else {
                    (q_div + &one, double_f - r_rem, true)
                };

                let mut is_composite = false;
                if !r_is_negative {
                    let r_sq = &r * &r;
                    let eight_q = &q * BigUint::from(8u32);
                    if r_sq >= eight_q {
                        let diff = r_sq - eight_q;
                        let s = diff.sqrt();
                        if &s * &s == diff && r >= &s + &two {
                            is_composite = true;
                        }
                    }
                }
                return !is_composite;
            }
        }
    }

    false
}

/// Factor an arbitrary-precision `BigUint` using trial division, Pocklington primality proof,
/// and bounded Pollard's rho.
pub fn biguint_factor_with_budget(
    n: &BigUint,
    budget: SidecarResolutionBudget,
) -> BigUintFactorization {
    let mut rem_iters = budget.pollard_rho_max_iterations;
    biguint_factor_internal(n, budget, &mut rem_iters, 0)
}

fn biguint_factor_internal(
    n: &BigUint,
    budget: SidecarResolutionBudget,
    remaining_iters: &mut u64,
    depth: u32,
) -> BigUintFactorization {
    let one = BigUint::one();
    if n <= &one {
        return BigUintFactorization::Complete(Vec::new());
    }

    let mut remaining = n.clone();
    let mut factors: Vec<BigUint> = Vec::new();

    // Extract factors of 2
    let two = BigUint::from(2u32);
    while !remaining.bit(0) {
        factors.push(two.clone());
        remaining >>= 1usize;
    }

    // Odd trial division up to budget.trial_division_limit
    let mut d = 3u64;
    while d <= budget.trial_division_limit {
        let d_big = BigUint::from(d);
        if &d_big * &d_big > remaining {
            break;
        }
        while (&remaining % &d_big).is_zero() {
            factors.push(d_big.clone());
            remaining /= &d_big;
        }
        d += 2;
    }

    if remaining == one {
        factors.sort();
        return BigUintFactorization::Complete(factors);
    }

    // If remaining <= trial_division_limit^2, it is guaranteed prime
    let limit_big = BigUint::from(budget.trial_division_limit);
    if remaining <= &limit_big * &limit_big {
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
        if biguint_pocklington_prove_prime_internal(&curr, budget, remaining_iters, depth + 1) {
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

/// Resolve a single `UnresolvedCandidateRecord` using extended `BigUint` factoring and Pocklington
/// primality verification within the configured iteration budget.
pub fn resolve_candidate(
    rec: &UnresolvedCandidateRecord,
    budget: SidecarResolutionBudget,
) -> CandidateCheckOutcome {
    let z = match rec.z.parse::<BigUint>() {
        Ok(v) if !v.is_zero() => v,
        _ => {
            return CandidateCheckOutcome::Unresolved {
                z: rec.z.clone(),
                required_s_r: rec.required_s_r.clone(),
                reason: "invalid_z_in_sidecar".to_string(),
            };
        }
    };
    let required_s_r = match rec.required_s_r.parse::<BigUint>() {
        Ok(v) => v,
        Err(_) => {
            return CandidateCheckOutcome::Unresolved {
                z: rec.z.clone(),
                required_s_r: rec.required_s_r.clone(),
                reason: "invalid_required_s_r_in_sidecar".to_string(),
            };
        }
    };

    match biguint_factor_with_budget(&z, budget) {
        BigUintFactorization::Complete(factors) => {
            let s_r = sigma_square_from_sorted_factors_biguint(&factors);
            if s_r == required_s_r {
                CandidateCheckOutcome::Match
            } else {
                CandidateCheckOutcome::ProvenNonMatch
            }
        }
        BigUintFactorization::Incomplete { remaining, .. } => CandidateCheckOutcome::Unresolved {
            z: rec.z.clone(),
            required_s_r: rec.required_s_r.clone(),
            reason: format!("sidecar_budget_exhausted:remaining={}", remaining),
        },
    }
}

/// Deterministically resolve a slice of unresolved candidate records, emitting
/// `SearchEvent::Candidate` for any match and counting any candidate that still fails resolution.
pub fn resolve_unresolved_candidates(
    candidates: &[UnresolvedCandidateRecord],
    budget: SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<SearchEvent>>,
) -> SidecarResolutionSummary {
    let mut sorted = candidates.to_vec();
    sorted.sort();
    sorted.dedup();

    let mut summary = SidecarResolutionSummary {
        total_candidates: sorted.len(),
        ..Default::default()
    };

    for rec in &sorted {
        match resolve_candidate(rec, budget) {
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
                    let _ = r.send(event);
                } else if let Ok(json) = serde_json::to_string(&event) {
                    println!("{}", json);
                }
            }
            CandidateCheckOutcome::ProvenNonMatch => {
                summary.resolved_non_matches += 1;
            }
            CandidateCheckOutcome::Unresolved { .. } => {
                summary.unresolved_count += 1;
            }
        }
    }

    summary
}

/// Deterministic post-pass that reads unresolved candidate records from the finalized sidecar log
/// (plus any in-memory pending records), resolves them within `budget`, emits `SearchEvent::Candidate`
/// for any match, and returns a `SidecarResolutionSummary` whose `unresolved_count` must be added to
/// `math_interruptions`.
pub fn run_sidecar_post_pass(
    sidecar_path: &str,
    budget: SidecarResolutionBudget,
    reporter: Option<&crossbeam_channel::Sender<SearchEvent>>,
) -> Result<SidecarResolutionSummary, String> {
    let mut records = drain_pending_unresolved_candidates();

    if std::path::Path::new(sidecar_path).exists() {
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
            if let SearchEvent::UnresolvedCandidate {
                n_l,
                z,
                required_s_r,
                reason,
            } = event
            {
                records.push(UnresolvedCandidateRecord {
                    n_l,
                    z,
                    required_s_r,
                    reason,
                });
            }
        }
    }

    Ok(resolve_unresolved_candidates(&records, budget, reporter))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_biguint_pocklington_proves_large_prime_above_64_bits() {
        // 2^89 - 1 is a Mersenne prime (89 bits > 64 bits).
        let p = (BigUint::one() << 89usize) - BigUint::one();
        assert!(biguint_pocklington_prove_prime(
            &p,
            SidecarResolutionBudget::default()
        ));

        // Composite > 64 bits: (2^61 - 1) * 3
        let comp = ((BigUint::one() << 61usize) - BigUint::one()) * BigUint::from(3u32);
        assert!(!biguint_pocklington_prove_prime(
            &comp,
            SidecarResolutionBudget::default()
        ));
    }

    #[test]
    fn test_sidecar_resolves_over_256_bit_cofactor_cleanly() {
        // Construct a >256-bit composite z = 10007 * 10009 * (2^127 - 1)^2 * 10037
        // Actually even cleaner: 3 * (2^127 - 1) * (2^127 - 1) * 5 -> 258+ bits!
        let p1 = BigUint::from(100_003u64);
        let p2 = (BigUint::one() << 127usize) - BigUint::one(); // Mersenne prime M127 (127 bits)
        let p3 = (BigUint::one() << 127usize) - BigUint::one();
        let z = &p1 * &p2 * &p3;
        assert!(z.bits() > 256, "z must exceed 256 bits");

        let exact_s_r =
            sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p3.clone()]);

        let rec_match = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: z.to_string(),
            required_s_r: exact_s_r.to_string(),
            reason: "partial_factorization".to_string(),
        };
        let (tx, rx) = crossbeam_channel::unbounded();
        let summary = resolve_unresolved_candidates(
            &[rec_match],
            SidecarResolutionBudget::default(),
            Some(&tx),
        );
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.matches_found, 1);
        assert_eq!(summary.unresolved_count, 0);
        let emitted = rx.try_recv().expect("must emit SearchEvent::Candidate");
        assert!(matches!(emitted, SearchEvent::Candidate { .. }));

        // Now test ProvenNonMatch on the same >256-bit z
        let rec_non_match = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: z.to_string(),
            required_s_r: (&exact_s_r + BigUint::from(2u32)).to_string(),
            reason: "partial_factorization".to_string(),
        };
        let summary2 = resolve_unresolved_candidates(
            &[rec_non_match],
            SidecarResolutionBudget::default(),
            None,
        );
        assert_eq!(summary2.resolved_non_matches, 1);
        assert_eq!(summary2.unresolved_count, 0);
    }

    #[test]
    fn test_sidecar_budget_exhaustion_fails_closed() {
        // Product of two large primes (2^89 - 1) * (2^107 - 1) = 196-bit hard semiprime.
        // With a tiny rho budget (5 iterations), factoring cannot complete and must fail closed.
        let p1 = (BigUint::one() << 89usize) - BigUint::one();
        let p2 = (BigUint::one() << 107usize) - BigUint::one();
        let hard_z = &p1 * &p2;
        let rec = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: hard_z.to_string(),
            required_s_r: "123456789".to_string(),
            reason: "rho_exhausted".to_string(),
        };
        let tiny_budget = SidecarResolutionBudget {
            trial_division_limit: 100,
            pollard_rho_max_iterations: 5,
            pollard_rho_restarts: 1,
            pocklington_max_bases: 5,
        };
        let summary = resolve_unresolved_candidates(&[rec], tiny_budget, None);
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.unresolved_count, 1);
        assert_eq!(summary.matches_found, 0);
        assert_eq!(summary.resolved_non_matches, 0);
    }

    #[test]
    fn test_run_sidecar_post_pass_reads_logged_file_and_emits_match() {
        let tmp_path = std::env::temp_dir().join("ualbf_test_sidecar_post_pass.log");
        let path_str = tmp_path.to_str().unwrap();

        let p1 = BigUint::from(100_003u64);
        let p2 = (BigUint::one() << 127usize) - BigUint::one();
        let z = &p1 * &p2 * &p2;
        let exact_s_r =
            sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p2.clone()]);

        let event = SearchEvent::UnresolvedCandidate {
            n_l: "9".to_string(),
            z: z.to_string(),
            required_s_r: exact_s_r.to_string(),
            reason: "partial_factorization".to_string(),
        };
        std::fs::write(
            &tmp_path,
            format!("{}\n", serde_json::to_string(&event).unwrap()),
        )
        .unwrap();

        clear_pending_unresolved_candidates();
        let (tx, rx) = crossbeam_channel::unbounded();
        let summary =
            run_sidecar_post_pass(path_str, SidecarResolutionBudget::default(), Some(&tx))
                .expect("post-pass must succeed");
        assert_eq!(summary.total_candidates, 1);
        assert_eq!(summary.matches_found, 1);
        assert_eq!(summary.unresolved_count, 0);
        assert!(matches!(rx.try_recv(), Ok(SearchEvent::Candidate { .. })));

        let _ = std::fs::remove_file(&tmp_path);
    }
}
