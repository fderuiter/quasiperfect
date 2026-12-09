use crate::types::{Uint, UintExt};
use rayon::prelude::*;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

pub(super) fn cert_is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 {
        return true;
    }
    if n.is_multiple_of(2) {
        return false;
    }
    let mut d = 3u64;
    while d.saturating_mul(d) <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}

/// Maximum supported in-memory monolithic bound for `--emit-proof-tree` (10^18).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000_000_000;

/// Maximum supported log10 bound for sharded `--emit-proof-tree-bundle` (10^45).
pub const PROOF_TREE_BUNDLE_MAX_LOG10: u32 = 45;

/// Default skeleton split depth before transitioning to independent shards.
pub const DEFAULT_SHARD_DEPTH: usize = 2;

/// Maximum supported `Uint` bound for sharded `--emit-proof-tree-bundle` (10^45).
pub fn proof_tree_bundle_max_bound() -> Uint {
    Uint::from_u32(10).pow(PROOF_TREE_BUNDLE_MAX_LOG10)
}

/// Structured errors returned during bounded or sharded proof-tree emission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofTreeError {
    Interrupted {
        nodes_visited: u64,
        leaves_pruned: u64,
    },
    ArithmeticOverflow {
        context: &'static str,
    },
    IoError {
        message: String,
    },
}

impl std::fmt::Display for ProofTreeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Interrupted {
                nodes_visited,
                leaves_pruned,
            } => write!(
                f,
                "proof-tree emission interrupted by signal (nodes_visited={}, leaves_pruned={})",
                nodes_visited, leaves_pruned
            ),
            Self::ArithmeticOverflow { context } => {
                write!(
                    f,
                    "U512 arithmetic overflow during proof-tree emission ({})",
                    context
                )
            }
            Self::IoError { message } => {
                write!(f, "I/O error during proof-tree emission: {}", message)
            }
        }
    }
}

impl std::error::Error for ProofTreeError {}

pub(super) fn cert_sigma_prime_pow(p: u64, k: u32) -> Option<Uint> {
    let p_u = Uint::from_u64(p);
    let mut acc = Uint::one();
    for _ in 0..k {
        acc = acc.checked_mul(p_u)?.checked_add(Uint::one())?;
    }
    Some(acc)
}

pub(super) fn cert_sigma_nat_u128(n: u128) -> Option<Uint> {
    if n == 0 {
        return Some(Uint::zero());
    }
    let mut sum = Uint::zero();
    let mut d = 1u128;
    while d.checked_mul(d).is_some_and(|sq| sq <= n) {
        if n.is_multiple_of(d) {
            sum = sum.checked_add(Uint::from_u128(d))?;
            let q = n / d;
            if q != d {
                sum = sum.checked_add(Uint::from_u128(q))?;
            }
        }
        d = d.checked_add(1)?;
    }
    Some(sum)
}

pub(super) fn cert_find_bad_mod8_prime_factor(s: Uint) -> Option<u64> {
    if s <= Uint::one() {
        return None;
    }
    let _witness_guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
    let res = crate::math::factorization::quick_factor_u256(s);
    let factors = match &res {
        crate::math::factorization::FactorizationResult::Complete(f) => f.as_slice(),
        crate::math::factorization::FactorizationResult::Partial { known_factors, .. } => {
            known_factors.as_slice()
        }
        crate::math::factorization::FactorizationResult::Failure(_) => return None,
    };
    factors
        .iter()
        .filter_map(|f| f.try_as_u64())
        .filter(|&q| q != 2 && (q % 8 == 5 || q % 8 == 7))
        .min()
}

#[inline]
pub(super) fn cert_next_odd(n: u64) -> u64 {
    if n % 2 == 1 {
        n
    } else {
        n.saturating_add(1)
    }
}

pub(super) fn cert_uint_isqrt(n: Uint) -> Uint {
    if n <= Uint::one() {
        return n;
    }
    let bit_len = (512usize).saturating_sub(n.leading_zeros() as usize);
    let mut x = Uint::one() << bit_len.div_ceil(2);
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

#[inline]
pub(super) fn cert_uint_iroot4(n: Uint) -> Uint {
    cert_uint_isqrt(cert_uint_isqrt(n))
}

#[derive(Clone, Debug)]
pub(super) struct CertBranchState {
    exact_vals: Vec<(u64, u32)>,
    pub(super) prefix_prod: Uint,
    sigma_prefix: Uint,
    excluded: Vec<u64>,
    pub(super) higher_divs: Vec<(u64, u32)>,
    pub(super) min_prime: u64,
}

impl CertBranchState {
    pub(super) fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: Uint::one(),
            sigma_prefix: Uint::one(),
            excluded: Vec::new(),
            higher_divs: Vec::new(),
            min_prime: 3,
        }
    }

    pub(super) fn to_cert_branch_ctx(&self) -> crate::proof_tree_io::CertBranchCtx {
        crate::proof_tree_io::CertBranchCtx {
            exact_vals: self.exact_vals.clone(),
            prefix_prod: self.prefix_prod.to_string(),
            sigma_prefix: self.sigma_prefix.to_string(),
            excluded: self.excluded.clone(),
            higher_divs: self.higher_divs.clone(),
            min_prime: self.min_prime,
            fixed_suffix: None,
        }
    }

    pub(super) fn forced_div(&self) -> Option<Uint> {
        let mut acc = self.prefix_prod;
        for &(p, k) in &self.higher_divs {
            let pk = Uint::from_u64(p).checked_pow(k)?;
            acc = acc.checked_mul(pk)?;
        }
        Some(acc)
    }

    fn has_exact_prime(&self, p: u64) -> bool {
        self.exact_vals.iter().any(|&(q, _)| q == p)
    }

    fn has_any_higher_prime(&self, p: u64) -> bool {
        self.higher_divs.iter().any(|&(q, _)| q == p)
    }

    fn has_excluded(&self, p: u64) -> bool {
        self.excluded.contains(&p)
    }

    fn prime_divides(&self, p: u64) -> bool {
        self.has_exact_prime(p) || self.has_any_higher_prime(p)
    }

    fn all_odd_primes_decided_below(&self, p: u64) -> bool {
        let mut q = cert_next_odd(self.min_prime);
        while q < p {
            if cert_is_prime(q)
                && !self.has_exact_prime(q)
                && !self.has_any_higher_prime(q)
                && !self.has_excluded(q)
            {
                return false;
            }
            match q.checked_add(2) {
                Some(nq) => q = nq,
                None => break,
            }
        }
        true
    }

    fn advance_min_prime(&self, p: u64) -> u64 {
        if p >= self.min_prime && self.all_odd_primes_decided_below(p) {
            p.saturating_add(2)
        } else {
            self.min_prime
        }
    }

    pub(super) fn with_excluded(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        // Prepend to match Lean 4 `p :: ctx.excluded`.
        next.excluded.insert(0, p);
        next
    }

    pub(super) fn with_exact(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "with_exact exponent 2*e",
        })?;
        let p_pow =
            Uint::from_u64(p)
                .checked_pow(two_e)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact p^(2e)",
                })?;
        let prefix_prod =
            self.prefix_prod
                .checked_mul(p_pow)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact prefix_prod * p^(2e)",
                })?;
        let sigma_pe =
            cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
                context: "with_exact sigma(p^(2e))",
            })?;
        let sigma_prefix =
            self.sigma_prefix
                .checked_mul(sigma_pe)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact sigma_prefix * sigma(p^(2e))",
                })?;

        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        // Prepend to match Lean 4 `(p, e) :: ctx.exactVals`.
        next.exact_vals.insert(0, (p, e));
        next.prefix_prod = prefix_prod;
        next.sigma_prefix = sigma_prefix;
        next.higher_divs.retain(|&(q, _)| q != p);
        Ok(next)
    }

    pub(super) fn with_higher(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let next_exp = e.checked_mul(2).and_then(|v| v.checked_add(2)).ok_or(
            ProofTreeError::ArithmeticOverflow {
                context: "with_higher exponent 2*e + 2",
            },
        )?;
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        next.higher_divs.retain(|&(q, _)| q != p);
        // Prepend to match Lean 4 `setHigherDiv`.
        next.higher_divs.insert(0, (p, next_exp));
        Ok(next)
    }

    fn with_min_prime_choice(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.higher_divs.retain(|&(q, _)| q != p);
        // Prepend to match Lean 4 `setHigherDiv`.
        next.higher_divs.insert(0, (p, 2));
        next.min_prime = self.min_prime.max(p.saturating_add(2));
        next
    }

    pub(super) fn with_min_prime(&self, new_min: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.min_prime.max(new_min);
        next
    }
}

/// Checks whether prime-filtered `AbundancyTailBound { qs, threshold }` holds for `state`
/// at `bound` using exact 512-bit integer arithmetic matching `checkAbundancyStarvation` in Lean 4.
/// Returns `Some((qs, threshold))` where `qs` is the sorted list of unassigned odd primes in
/// `[nextOdd(min_prime), threshold)`.
pub(super) fn cert_find_abundancy_tail_kmax(
    state: &CertBranchState,
    bound: Uint,
) -> Option<(Vec<u64>, u64)> {
    const MAX_WITNESS_PRIMES: usize = 64;
    const MAX_COMP_SCAN: u64 = 4096;

    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let forced = state.forced_div()?;
    if forced > bound {
        return None;
    }

    let mut qs: Vec<u64> = Vec::new();
    let mut sq_prod = forced;
    let mut cand = m;
    let threshold;

    // Collect unassigned odd primes `q >= m` until `forced * (∏ q^2) * T^2 > bound`.
    loop {
        if cand.saturating_sub(m) > MAX_COMP_SCAN {
            return None;
        }
        let cand_u = Uint::from_u64(cand);
        let cand_sq_exceeds = cand_u
            .checked_mul(cand_u)
            .and_then(|c2| sq_prod.checked_mul(c2))
            .is_none_or(|n| n > bound);
        if cand_sq_exceeds {
            threshold = cand;
            break;
        }
        if cert_is_prime(cand)
            && !state.has_exact_prime(cand)
            && !state.has_any_higher_prime(cand)
            && !state.has_excluded(cand)
        {
            if qs.len() >= MAX_WITNESS_PRIMES {
                return None;
            }
            let cand_sq = cand_u.checked_mul(cand_u)?;
            sq_prod = sq_prod.checked_mul(cand_sq)?;
            qs.push(cand);
            // Check whether the immediate even successor `cand + 1` already exceeds `bound`
            // so `checkCompOutside` scans the minimum possible range `[m, cand + 1)`.
            if let Some(even_next) = cand.checked_add(1) {
                let even_u = Uint::from_u64(even_next);
                let even_exceeds = even_u
                    .checked_mul(even_u)
                    .and_then(|e2| sq_prod.checked_mul(e2))
                    .is_none_or(|n| n > bound);
                if even_exceeds {
                    threshold = even_next;
                    break;
                }
            }
        }
        cand = cand.checked_add(2)?;
    }

    let mut a_num = state.sigma_prefix;
    let mut a_den = state.prefix_prod;
    for &(p, _) in &state.higher_divs {
        a_num = a_num.checked_mul(Uint::from_u64(p))?;
        a_den = a_den.checked_mul(Uint::from_u64(p - 1))?;
    }
    for &q in &qs {
        a_num = a_num.checked_mul(Uint::from_u64(q))?;
        a_den = a_den.checked_mul(Uint::from_u64(q - 1))?;
    }

    let two_den = a_den.checked_mul(Uint::from_u64(2))?;
    if a_num <= two_den {
        Some((qs, threshold))
    } else {
        None
    }
}

/// Exact single-prime quadratic refutation matching `noSinglePrimeSquareSolution` in Lean 4.
pub(super) fn cert_no_single_prime_square_solution(
    state: &CertBranchState,
    bound: Uint,
    m: u64,
) -> Option<bool> {
    let s = state.sigma_prefix;
    if s == Uint::zero() {
        return Some(false);
    }
    let two_nl = state.prefix_prod.checked_mul(Uint::from_u64(2))?;
    if s >= two_nl {
        return Some(true);
    }
    let a = two_nl - s;
    let disc = s.checked_mul(s)?.checked_add(
        Uint::from_u64(4)
            .checked_mul(a)?
            .checked_mul(s - Uint::one())?,
    )?;
    let r = cert_uint_isqrt(disc);
    if r * r != disc {
        return Some(true);
    }
    let two_a = Uint::from_u64(2).checked_mul(a)?;
    let numer = s.checked_add(r)?;
    if numer % two_a != Uint::zero() {
        return Some(true);
    }
    let q_u = numer / two_a;
    let q_sq_exceeds = q_u
        .checked_mul(q_u)
        .and_then(|q2| state.prefix_prod.checked_mul(q2))
        .is_none_or(|n| n > bound);
    if q_sq_exceeds {
        return Some(true);
    }
    let q = q_u.try_as_u64()?;
    Some(
        q < m
            || !(cert_is_prime(q) && q % 2 == 1)
            || state.has_exact_prime(q)
            || state.has_excluded(q),
    )
}

/// Checks whether `SinglePrimeQuadratic` holds for `state` at `bound`.
pub(super) fn cert_check_single_prime_quadratic(state: &CertBranchState, bound: Uint) -> bool {
    if !state.higher_divs.is_empty() {
        return false;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return false;
    }
    let m_u = Uint::from_u64(m);
    let m4_exceeds = m_u
        .checked_pow(4)
        .and_then(|m4| state.prefix_prod.checked_mul(m4))
        .is_none_or(|n| n > bound);
    if !m4_exceeds {
        return false;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(Uint::from_u64(2))
        .and_then(|v| v.checked_add(Uint::one()))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    not_self_qpn && cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false)
}

/// Strict abundancy overflow check matching `isAbundantNat` in `Core.lean`:
/// `l_num / l_den > 2 + 1 / p_min`.
fn cert_is_abundant_nat(l_num: Uint, l_den: Uint, p_min: Uint) -> bool {
    let Some(two_den) = l_den.checked_mul(Uint::from_u64(2)) else {
        return false;
    };
    if l_num <= two_den {
        return false;
    }
    let diff = l_num - two_den;
    diff.checked_mul(p_min).is_none_or(|lhs| lhs > l_den)
}

/// Computes the abundancy-clamped lower bound `p_lo >= m` where any `p < p_lo`
/// forces `sigma(prefixProd * p^2) / (prefixProd * p^2) > 2 + 1 / (prefixProd * m^4)`.
fn cert_clamp_terminal_p_lo(state: &CertBranchState, m: u64, p_hi: u64) -> u64 {
    let m_u = Uint::from_u64(m);
    let m4_min = m_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v));
    let is_abund_at = |x: u64| -> bool {
        let x_u = Uint::from_u64(x);
        let Some(x2) = x_u.checked_mul(x_u) else {
            return false;
        };
        let Some(s_x2) = x2.checked_add(x_u).and_then(|v| v.checked_add(Uint::one())) else {
            return false;
        };
        let Some(l_num) = state.sigma_prefix.checked_mul(s_x2) else {
            return false;
        };
        let Some(l_den) = state.prefix_prod.checked_mul(x2) else {
            return false;
        };
        match m4_min {
            Some(p_min) => cert_is_abundant_nat(l_num, l_den, p_min),
            None => l_den
                .checked_mul(Uint::from_u64(2))
                .is_some_and(|two_den| l_num > two_den),
        }
    };
    if p_hi < m || !is_abund_at(m) {
        return m;
    }
    if is_abund_at(p_hi) {
        return p_hi.saturating_add(1);
    }
    // Binary search for largest `lm` in `[m, p_hi)` where `is_abund_at(lm)` holds.
    let mut lo = m;
    let mut hi = p_hi;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if is_abund_at(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo.saturating_add(1)
}

/// Computes the abundancy-clamped upper bound `p_hi <= p_mag` where `p >= p_hi + 1`
/// forces `sigmaPrefix * (p_hi + 1)^k <= 2 * prefixProd * p_hi^k` (for `k ∈ {2, 3}`).
fn cert_clamp_terminal_p_hi(state: &CertBranchState, p_mag: u64, k: u32) -> u64 {
    let Some(two_nl) = state.prefix_prod.checked_mul(Uint::from_u64(2)) else {
        return p_mag;
    };
    if state.sigma_prefix >= two_nl || p_mag == 0 {
        return p_mag;
    }
    let is_starved_above = |h: u64| -> bool {
        if h == 0 {
            return false;
        }
        let Some(h_next) = h.checked_add(1) else {
            return false;
        };
        let Some(lhs) = Uint::from_u64(h_next)
            .checked_pow(k)
            .and_then(|v| state.sigma_prefix.checked_mul(v))
        else {
            return false;
        };
        let Some(rhs) = Uint::from_u64(h)
            .checked_pow(k)
            .and_then(|v| two_nl.checked_mul(v))
        else {
            return false;
        };
        lhs <= rhs
    };
    if !is_starved_above(p_mag) {
        return p_mag;
    }
    let mut lo = 1u64;
    let mut hi = p_mag;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if is_starved_above(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Checks whether a single candidate prime `p` passes the 2-prime terminal checks
/// (`p^2 * q^2` and `p^4`) matching `checkTwoPrimeCand` in `Core.lean`.
fn cert_check_two_prime_cand(state: &CertBranchState, bound: Uint, p: u64) -> Option<bool> {
    let child_state = state.with_exact(p, 1).ok()?;
    if !cert_no_single_prime_square_solution(&child_state, bound, p.checked_add(2)?)
        .unwrap_or(false)
    {
        return Some(false);
    }
    let p4_u = Uint::from_u64(p).checked_pow(4);
    let p4_ok = match p4_u.and_then(|v| state.prefix_prod.checked_mul(v)) {
        None => true,
        Some(n_p4) if n_p4 > bound => true,
        Some(n_p4) => {
            let s_p4 = cert_sigma_prime_pow(p, 4)?;
            let lhs = state.sigma_prefix.checked_mul(s_p4);
            let rhs = n_p4
                .checked_mul(Uint::from_u64(2))
                .and_then(|v| v.checked_add(Uint::one()));
            lhs != rhs
        }
    };
    Some(p4_ok)
}

/// Checks whether `TwoPrimeTerminal { p_lo, p_hi }` holds for `state` at `bound`
/// with abundancy clamping `[p_lo, p_hi]` and `p_hi.saturating_sub(p_lo) <= max_span`.
pub(super) fn cert_check_two_prime_terminal(
    state: &CertBranchState,
    bound: Uint,
    max_span: u64,
) -> Option<(u64, u64)> {
    if !state.higher_divs.is_empty() {
        return None;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let m_u = Uint::from_u64(m);
    let m6_exceeds = m_u
        .checked_pow(6)
        .and_then(|m6| state.prefix_prod.checked_mul(m6))
        .is_none_or(|n| n > bound);
    if !m6_exceeds {
        return None;
    }
    let p_mag = cert_uint_iroot4(bound / state.prefix_prod).try_as_u64()?;
    let p_hi = cert_clamp_terminal_p_hi(state, p_mag, 2);
    let p_lo = cert_clamp_terminal_p_lo(state, m, p_hi);
    if p_hi >= p_lo && p_hi - p_lo > max_span {
        return None;
    }
    // Verify the upper-bound witness condition matching `checkTwoPrimeCore`.
    let p_next_u = Uint::from_u64(p_hi.checked_add(1)?);
    let p_next4_exceeds = p_next_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v))
        .is_none_or(|n| n > bound);
    let abund_hi_ok = p_hi >= 1
        && p_next_u
            .checked_pow(2)
            .and_then(|v| state.sigma_prefix.checked_mul(v))
            .zip(
                Uint::from_u64(p_hi)
                    .checked_pow(2)
                    .and_then(|v| state.prefix_prod.checked_mul(v))
                    .and_then(|v| v.checked_mul(Uint::from_u64(2))),
            )
            .is_some_and(|(lhs, rhs)| lhs <= rhs);
    if !p_next4_exceeds && !abund_hi_ok {
        return None;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(Uint::from_u64(2))
        .and_then(|v| v.checked_add(Uint::one()))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    if !not_self_qpn || !cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false) {
        return None;
    }

    let mut p = cert_next_odd(p_lo);
    while p <= p_hi {
        if cert_is_prime(p)
            && !state.has_exact_prime(p)
            && !state.has_excluded(p)
            && !cert_check_two_prime_cand(state, bound, p)?
        {
            return None;
        }
        match p.checked_add(2) {
            Some(np) => p = np,
            None => break,
        }
    }
    Some((p_lo, p_hi))
}

/// Mirrors `checkTwoPrimeWindowAuto` in `Core.lean` for a child state `child` (`p^2 || N`)
/// with all remaining primes `>= m1`, returning `Some(inner_span)` if it passes and
/// `inner_span <= max_inner_span`.
fn cert_check_two_prime_window_auto(
    child: &CertBranchState,
    bound: Uint,
    m1: u64,
    max_inner_span: u64,
) -> Option<u64> {
    let n1 = child.prefix_prod;
    let s1 = child.sigma_prefix;
    let two_n1 = n1.checked_mul(Uint::from_u64(2))?;
    if s1 >= two_n1 {
        return Some(0);
    }
    if !child.higher_divs.is_empty() || m1 < 3 {
        return None;
    }
    let m1_u = Uint::from_u64(m1);
    let m1_6_exceeds = m1_u
        .checked_pow(6)
        .and_then(|m6| n1.checked_mul(m6))
        .is_none_or(|n| n > bound);
    if !m1_6_exceeds {
        return None;
    }
    let d = two_n1 - s1;
    let q_hi_mag = cert_uint_iroot4(bound / n1).try_as_u64()?;
    let q_hi_abund_u =
        (s1.checked_add(cert_uint_isqrt(two_n1.checked_mul(s1)?))? / d).checked_add(Uint::one())?;
    let q_hi = q_hi_abund_u
        .try_as_u64()
        .map_or(q_hi_mag, |qa| qa.min(q_hi_mag));

    let disc_lo = s1
        .checked_mul(s1)?
        .checked_add(Uint::from_u64(4).checked_mul(d)?.checked_mul(s1)?)?;
    let lm_cand_u = s1.checked_add(cert_uint_isqrt(disc_lo))? / d.checked_mul(Uint::from_u64(2))?;
    let m1_4_min = m1_u.checked_pow(4).and_then(|v| n1.checked_mul(v));
    let q_lo = match lm_cand_u.try_as_u64() {
        Some(lm_cand) if lm_cand >= m1 => {
            let lm_u = Uint::from_u64(lm_cand);
            let lm2 = lm_u.checked_mul(lm_u)?;
            let s_lm2 = lm2.checked_add(lm_u)?.checked_add(Uint::one())?;
            let l_num = s1.checked_mul(s_lm2)?;
            let l_den = n1.checked_mul(lm2)?;
            let abund_ok = match m1_4_min {
                Some(p_min) => cert_is_abundant_nat(l_num, l_den, p_min),
                None => l_den
                    .checked_mul(Uint::from_u64(2))
                    .is_some_and(|two_den| l_num > two_den),
            };
            if abund_ok {
                lm_cand.checked_add(1)?
            } else {
                m1
            }
        }
        _ => m1,
    };

    let span = q_hi.saturating_sub(q_lo);
    if span > max_inner_span {
        return None;
    }

    // Verify `checkTwoPrimeCore child bound m1 q_lo q_hi` conditions.
    let q_next_u = Uint::from_u64(q_hi.checked_add(1)?);
    let q_next4_exceeds = q_next_u
        .checked_pow(4)
        .and_then(|v| n1.checked_mul(v))
        .is_none_or(|n| n > bound);
    let abund_hi_ok = q_hi >= 1
        && q_next_u
            .checked_pow(2)
            .and_then(|v| s1.checked_mul(v))
            .zip(
                Uint::from_u64(q_hi)
                    .checked_pow(2)
                    .and_then(|v| n1.checked_mul(v))
                    .and_then(|v| v.checked_mul(Uint::from_u64(2))),
            )
            .is_some_and(|(lhs, rhs)| lhs <= rhs);
    if !q_next4_exceeds && !abund_hi_ok {
        return None;
    }
    let not_self_qpn = two_n1.checked_add(Uint::one()).is_none_or(|rhs| s1 != rhs);
    if !not_self_qpn || !cert_no_single_prime_square_solution(child, bound, m1).unwrap_or(false) {
        return None;
    }

    let mut q = cert_next_odd(q_lo);
    while q <= q_hi {
        if cert_is_prime(q)
            && !child.has_exact_prime(q)
            && !child.has_excluded(q)
            && !cert_check_two_prime_cand(child, bound, q)?
        {
            return None;
        }
        match q.checked_add(2) {
            Some(nq) => q = nq,
            None => break,
        }
    }
    Some(span)
}

/// Checks whether `ThreePrimeTerminal { p_lo, p_hi }` holds for `state` at `bound`
/// when `prefix_prod * m^8 > bound`, clamping `[p_lo, p_hi]` via three-prime abundancy
/// bounds and verifying each surviving prime `p` identically to `checkThreePrimeCore` in Lean 4.
pub(super) fn cert_check_three_prime_terminal(
    state: &CertBranchState,
    bound: Uint,
    max_span: u64,
) -> Option<(u64, u64)> {
    const MAX_INNER_SPAN_PER_PRIME: u64 = 500;
    const MAX_TOTAL_INNER_SPAN: u64 = 2500;

    if !state.higher_divs.is_empty() {
        return None;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let m_u = Uint::from_u64(m);
    let m8_exceeds = m_u
        .checked_pow(8)
        .and_then(|m8| state.prefix_prod.checked_mul(m8))
        .is_none_or(|n| n > bound);
    if !m8_exceeds {
        return None;
    }
    let p_mag = cert_uint_iroot4(bound / state.prefix_prod).try_as_u64()?;
    let p_hi = cert_clamp_terminal_p_hi(state, p_mag, 3);
    let p_lo = cert_clamp_terminal_p_lo(state, m, p_hi);
    if p_hi >= p_lo && p_hi - p_lo > max_span {
        return None;
    }
    // Verify the upper-bound witness condition matching `checkThreePrimeCore`.
    let p_next_u = Uint::from_u64(p_hi.checked_add(1)?);
    let p_next4_exceeds = p_next_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v))
        .is_none_or(|n| n > bound);
    let abund_hi_ok = p_hi >= 1
        && p_next_u
            .checked_pow(3)
            .and_then(|v| state.sigma_prefix.checked_mul(v))
            .zip(
                Uint::from_u64(p_hi)
                    .checked_pow(3)
                    .and_then(|v| state.prefix_prod.checked_mul(v))
                    .and_then(|v| v.checked_mul(Uint::from_u64(2))),
            )
            .is_some_and(|(lhs, rhs)| lhs <= rhs);
    if !p_next4_exceeds && !abund_hi_ok {
        return None;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(Uint::from_u64(2))
        .and_then(|v| v.checked_add(Uint::one()))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    if !not_self_qpn || !cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false) {
        return None;
    }

    let mut total_inner_span = 0u64;
    let mut p = cert_next_odd(p_lo);
    while p <= p_hi {
        if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
            let p_next = p.checked_add(2)?;
            let child_p1 = state.with_exact(p, 1).ok()?;
            let inner_span = cert_check_two_prime_window_auto(
                &child_p1,
                bound,
                p_next,
                MAX_INNER_SPAN_PER_PRIME,
            )?;
            total_inner_span = total_inner_span.saturating_add(inner_span);
            if total_inner_span > MAX_TOTAL_INNER_SPAN {
                return None;
            }

            let p_u = Uint::from_u64(p);
            let p4_u = p_u.checked_pow(4);
            let p4_ok = match p4_u.and_then(|v| state.prefix_prod.checked_mul(v)) {
                None => true,
                Some(n_p4) if n_p4 > bound => true,
                Some(n_p4) => {
                    let s_p4 = cert_sigma_prime_pow(p, 4)?;
                    let lhs = state.sigma_prefix.checked_mul(s_p4);
                    let rhs = n_p4
                        .checked_mul(Uint::from_u64(2))
                        .and_then(|v| v.checked_add(Uint::one()));
                    lhs != rhs
                }
            };
            if !p4_ok {
                return None;
            }

            let p4_r2_exceeds = p4_u
                .and_then(|p4| {
                    Uint::from_u64(p_next)
                        .checked_pow(2)
                        .and_then(|r2| p4.checked_mul(r2))
                })
                .and_then(|v| state.prefix_prod.checked_mul(v))
                .is_none_or(|n| n > bound);
            if !p4_r2_exceeds {
                let child_p2 = state.with_exact(p, 2).ok()?;
                if !cert_no_single_prime_square_solution(&child_p2, bound, p_next).unwrap_or(false)
                {
                    return None;
                }
            }

            let p6_ok = match p_u
                .checked_pow(6)
                .and_then(|v| state.prefix_prod.checked_mul(v))
            {
                None => true,
                Some(n_p6) if n_p6 > bound => true,
                Some(n_p6) => {
                    let s_p6 = cert_sigma_prime_pow(p, 6)?;
                    let lhs = state.sigma_prefix.checked_mul(s_p6);
                    let rhs = n_p6
                        .checked_mul(Uint::from_u64(2))
                        .and_then(|v| v.checked_add(Uint::one()));
                    lhs != rhs
                }
            };
            if !p6_ok {
                return None;
            }
        }
        match p.checked_add(2) {
            Some(np) => p = np,
            None => break,
        }
    }
    Some((p_lo, p_hi))
}

/// Computes the dynamic next-prime upper bound `p_max` where setting `min_prime = p_max + 1`
/// immediately closes the remaining infinite tail via `AbundancyTailBound`.
/// Returns `Some(p_max)` when `p_max >= m` and `p_max - m <= max_span`.
pub(super) fn cert_dynamic_next_prime_upper_bound(
    state: &CertBranchState,
    bound: Uint,
    max_span: u64,
) -> Option<u64> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 || !state.higher_divs.is_empty() {
        return None;
    }
    let z_max_u = cert_uint_isqrt(bound / state.prefix_prod);
    let span_cap = Uint::from_u64(m.saturating_add(max_span));
    let hi_cap = z_max_u.min(span_cap).try_as_u64()?;
    if hi_cap < m {
        return None;
    }
    // Check if the tail at `hi_cap + 1` closes via `AbundancyTailBound`.
    cert_find_abundancy_tail_kmax(&state.with_min_prime(hi_cap.saturating_add(1)), bound)?;
    // Binary search for the smallest `p_max` in `[m, hi_cap]` whose tail closes.
    let mut lo = m;
    let mut hi = hi_cap;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if cert_find_abundancy_tail_kmax(&state.with_min_prime(mid.saturating_add(1)), bound)
            .is_some()
        {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    // Tighten `lo` down to the largest odd integer <= lo (if lo is even, lo - 1 has the same nextOdd).
    let p_max = if lo.is_multiple_of(2) && lo > m {
        lo - 1
    } else {
        lo
    };
    if cert_find_abundancy_tail_kmax(&state.with_min_prime(p_max.saturating_add(1)), bound)
        .is_some()
    {
        Some(p_max)
    } else {
        Some(lo)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CachedSieveEntry {
    div_by_5: bool,
    div_by_3: bool,
    bad_mod8: Option<u64>,
}

pub(super) struct ProofTreeBuildCtx<'a> {
    shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
    nodes_visited: u64,
    leaves_pruned: u64,
    eliminated_branches: u64,
    start_time: std::time::Instant,
    last_progress_log: std::time::Instant,
    progress_interval: std::time::Duration,
    emit_progress: bool,
    sieve_cache: HashMap<(u64, u32), CachedSieveEntry>,
    #[cfg(test)]
    sieve_cache_hits: u64,
}

impl<'a> ProofTreeBuildCtx<'a> {
    pub(super) fn new(
        shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
        emit_progress: bool,
    ) -> Self {
        let now = std::time::Instant::now();
        Self {
            shutdown_flag,
            nodes_visited: 0,
            leaves_pruned: 0,
            eliminated_branches: 0,
            start_time: now,
            last_progress_log: now,
            progress_interval: std::time::Duration::from_secs(2),
            emit_progress,
            sieve_cache: HashMap::new(),
            #[cfg(test)]
            sieve_cache_hits: 0,
        }
    }

    #[cfg(test)]
    pub(super) fn sieve_cache_len(&self) -> usize {
        self.sieve_cache.len()
    }

    #[cfg(test)]
    pub(super) fn sieve_cache_hits(&self) -> u64 {
        self.sieve_cache_hits
    }

    #[cfg(test)]
    pub(super) fn eliminated_branches(&self) -> u64 {
        self.eliminated_branches
    }

    #[inline]
    fn check_cancelled(&self) -> Result<(), ProofTreeError> {
        if let Some(flag) = self.shutdown_flag {
            if flag.load(std::sync::atomic::Ordering::Relaxed) {
                return Err(ProofTreeError::Interrupted {
                    nodes_visited: self.nodes_visited,
                    leaves_pruned: self.leaves_pruned,
                });
            }
        }
        Ok(())
    }

    #[inline]
    fn tick(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        if self.emit_progress {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    fn record_visit(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        self.nodes_visited = self.nodes_visited.saturating_add(1);
        if self.emit_progress && (self.nodes_visited & 0x3FF) == 0 {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    fn record_leaf(&mut self) {
        self.leaves_pruned = self.leaves_pruned.saturating_add(1);
    }

    #[inline]
    pub(super) fn record_eliminated_branches(&mut self, count: u64) {
        self.eliminated_branches = self.eliminated_branches.saturating_add(count);
    }

    fn maybe_emit_progress(&mut self) {
        let now = std::time::Instant::now();
        if now.duration_since(self.last_progress_log) >= self.progress_interval {
            eprintln!(
                "[proof-tree] progress: nodes_visited={} leaves_pruned={} elapsed={:.1}s",
                self.nodes_visited,
                self.leaves_pruned,
                now.duration_since(self.start_time).as_secs_f64()
            );
            self.last_progress_log = now;
        }
    }
}

pub(super) fn cert_bipartition_leaf_reason(
    z: u64,
    prefix_prod: Uint,
    sigma_prefix: Uint,
) -> Result<crate::proof_tree_io::CertLeafReason, ProofTreeError> {
    use crate::proof_tree_io::CertLeafReason;

    if sigma_prefix == Uint::zero() {
        return Err(ProofTreeError::ArithmeticOverflow {
            context: "bipartition sigma_prefix is zero",
        });
    }
    let z_u = Uint::from_u64(z);
    let z_sq = z_u
        .checked_mul(z_u)
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z^2",
        })?;
    let two_n_plus_one = z_sq
        .checked_mul(Uint::from_u64(2))
        .and_then(|v| v.checked_mul(prefix_prod))
        .and_then(|v| v.checked_add(Uint::one()))
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition 2 * z^2 * prefix_prod + 1",
        })?;
    if two_n_plus_one % sigma_prefix != Uint::zero() {
        Ok(CertLeafReason::SuffixCongruence)
    } else {
        let s_total = if z == 1 {
            sigma_prefix
        } else {
            let z_sq_u128 = z_sq
                .try_as_u128()
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "bipartition z^2 u128",
                })?;
            let sigma_z_sq =
                cert_sigma_nat_u128(z_sq_u128).ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "bipartition sigma(z^2)",
                })?;
            sigma_prefix
                .checked_mul(sigma_z_sq)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "bipartition sigma_prefix * sigma(z^2)",
                })?
        };
        let mod24 = (s_total % Uint::from_u64(24)).as_u64();
        if mod24 != 3 && mod24 != 19 {
            Ok(CertLeafReason::TouchardMod24)
        } else {
            Ok(CertLeafReason::DirectCheck)
        }
    }
}

/// Counts the number of odd integer candidates in `[min_odd, z_max]`, saturating at `u64::MAX`.
fn count_odd_candidates_in_range(min_odd: u64, z_max: Uint) -> u64 {
    let min_u = Uint::from_u64(min_odd);
    if z_max < min_u {
        return 0;
    }
    let half: Uint = (z_max - min_u) >> 1u32;
    half.try_as_u64().unwrap_or(u64::MAX).saturating_add(1)
}

/// Computes the number of candidate branches eliminated by a closed leaf rule,
/// using saturating `u64` arithmetic to avoid overflow on large bounds.
pub(super) fn count_leaf_eliminated_branches(
    state: &CertBranchState,
    bound: Uint,
    reason: &crate::proof_tree_io::CertLeafReason,
) -> u64 {
    use crate::proof_tree_io::CertLeafReason;

    match reason {
        CertLeafReason::SinglePrimeQuadratic => {
            let m = cert_next_odd(state.min_prime);
            let z_max = cert_uint_isqrt(bound / state.prefix_prod);
            1u64.saturating_add(count_odd_candidates_in_range(m, z_max))
        }
        CertLeafReason::TwoPrimeTerminal { p_lo, p_hi } => {
            let m = cert_next_odd(state.min_prime);
            let z_max = cert_uint_isqrt(bound / state.prefix_prod);
            let mut total = 1u64.saturating_add(count_odd_candidates_in_range(m, z_max));
            let mut p = cert_next_odd((*p_lo).max(m));
            while p <= *p_hi {
                if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                    // Refutes p^4 as well as all p^2 * q^2 for odd q >= p + 2.
                    total = total.saturating_add(1);
                    if let Some(prefix_p2) = Uint::from_u64(p)
                        .checked_mul(Uint::from_u64(p))
                        .and_then(|p2| state.prefix_prod.checked_mul(p2))
                    {
                        if prefix_p2 <= bound {
                            let q_max = cert_uint_isqrt(bound / prefix_p2);
                            let q_min = p.saturating_add(2);
                            total =
                                total.saturating_add(count_odd_candidates_in_range(q_min, q_max));
                        }
                    }
                }
                match p.checked_add(2) {
                    Some(np) => p = np,
                    None => break,
                }
            }
            total
        }
        CertLeafReason::ThreePrimeTerminal { p_lo, p_hi } => {
            let m = cert_next_odd(state.min_prime);
            let z_max = cert_uint_isqrt(bound / state.prefix_prod);
            let mut total = 1u64.saturating_add(count_odd_candidates_in_range(m, z_max));
            let mut p = cert_next_odd((*p_lo).max(m));
            while p <= *p_hi {
                if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                    // Refutes p^4, p^6, p^4 * r^2, and all 2/3-prime extensions starting at p.
                    total = total.saturating_add(2);
                    if let Some(prefix_p2) = Uint::from_u64(p)
                        .checked_mul(Uint::from_u64(p))
                        .and_then(|p2| state.prefix_prod.checked_mul(p2))
                    {
                        if prefix_p2 <= bound {
                            let q_max = cert_uint_isqrt(bound / prefix_p2);
                            let q_min = p.saturating_add(2);
                            total =
                                total.saturating_add(count_odd_candidates_in_range(q_min, q_max));
                        }
                    }
                }
                match p.checked_add(2) {
                    Some(np) => p = np,
                    None => break,
                }
            }
            total
        }
        _ => 1,
    }
}

/// Evaluates all sound leaf refutation rules for `state` at `bound`.
/// Returns `Ok(Some(reason))` if the branch closes immediately as a leaf,
/// recording the eliminated-branch count in `ctx`.
fn try_close_as_leaf(
    state: &CertBranchState,
    bound: Uint,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<Option<crate::proof_tree_io::CertLeafReason>, ProofTreeError> {
    let Some(reason) = evaluate_leaf_reason(state, bound, ctx)? else {
        return Ok(None);
    };
    let eliminated = count_leaf_eliminated_branches(state, bound, &reason);
    ctx.record_eliminated_branches(eliminated);
    Ok(Some(reason))
}

fn evaluate_leaf_reason(
    state: &CertBranchState,
    bound: Uint,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<Option<crate::proof_tree_io::CertLeafReason>, ProofTreeError> {
    use crate::proof_tree_io::CertLeafReason;

    // 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
    // `None` means `forced_div()` exceeded `Uint::MAX`, which strictly exceeds any `bound: Uint`.
    if state.forced_div().is_none_or(|d| d > bound) {
        return Ok(Some(CertLeafReason::TargetBound));
    }

    // 2. Prefix abundancy overflow (`sigma(N_L) >= 2 * N_L + 2`).
    if state
        .prefix_prod
        .checked_mul(Uint::from_u64(2))
        .and_then(|v| v.checked_add(Uint::from_u64(2)))
        .is_some_and(|rhs| state.sigma_prefix >= rhs)
    {
        return Ok(Some(CertLeafReason::AbundancyOverflow));
    }

    // 3. Direct mod-8 exponent bounds (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`,
    //    `qpn_exp_mod8_1`) and modular sieve obstructions on assigned exact
    //    prime-power valuations.
    let div_by_3 = state.prime_divides(3);
    for &(p, e) in &state.exact_vals {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "sieve exponent 2*e",
        })?;
        if (p % 8 == 3 && !two_e.is_multiple_of(4))
            || (p % 8 == 5 && two_e % 8 != 0 && two_e % 8 != 6)
            || (p % 8 == 1 && two_e % 8 != 0 && two_e % 8 != 2)
        {
            return Ok(Some(CertLeafReason::Mod8ExpBound { p, e }));
        }
        let entry = if let Some(&cached) = ctx.sieve_cache.get(&(p, e)) {
            #[cfg(test)]
            {
                ctx.sieve_cache_hits = ctx.sieve_cache_hits.saturating_add(1);
            }
            cached
        } else {
            let s_pe =
                cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "sieve sigma(p^(2e))",
                })?;
            let div_by_5 = s_pe % Uint::from_u64(5) == Uint::zero();
            let div_by_3_pe = s_pe % Uint::from_u64(3) == Uint::zero();
            let bad_mod8 = if div_by_5 {
                None
            } else {
                cert_find_bad_mod8_prime_factor(s_pe)
            };
            let computed = CachedSieveEntry {
                div_by_5,
                div_by_3: div_by_3_pe,
                bad_mod8,
            };
            ctx.sieve_cache.insert((p, e), computed);
            computed
        };
        if entry.div_by_5 {
            return Ok(Some(CertLeafReason::SieveMod5 { p, e }));
        }
        if div_by_3 && entry.div_by_3 {
            return Ok(Some(CertLeafReason::SieveMod3 { p, e }));
        }
        if let Some(q) = entry.bad_mod8 {
            return Ok(Some(CertLeafReason::SieveMod8 { p, e, q }));
        }
    }

    // 3b. Partition-aware Euler ceiling (`qpn_totient_bound*`).
    {
        let (c_num, c_den) = if state.has_excluded(3) && state.has_excluded(5) {
            (
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_NUM),
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_DEN),
            )
        } else if state.has_excluded(3) {
            (
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_NUM),
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_DEN),
            )
        } else {
            (
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_3_NUM),
                Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_3_DEN),
            )
        };
        let mut prod_num = Uint::one();
        let mut prod_den = Uint::one();
        let mut euler_overflow = false;
        for p in state
            .exact_vals
            .iter()
            .map(|&(p, _)| p)
            .chain(state.higher_divs.iter().map(|&(p, _)| p))
        {
            match (
                prod_num.checked_mul(Uint::from_u64(p)),
                prod_den.checked_mul(Uint::from_u64(p - 1)),
            ) {
                (Some(nn), Some(dd)) => {
                    prod_num = nn;
                    prod_den = dd;
                }
                _ => {
                    euler_overflow = true;
                    break;
                }
            }
        }
        if !euler_overflow {
            if let (Some(lhs), Some(rhs)) =
                (prod_num.checked_mul(c_den), prod_den.checked_mul(c_num))
            {
                if lhs >= rhs {
                    return Ok(Some(CertLeafReason::EulerCeiling));
                }
            }
        }
    }

    // 4. Global Touchard mod-24 reachability (`reachability_soundness`).
    let sigma_mod_24 = (state.sigma_prefix % Uint::from_u64(24)).as_u64();
    let touchard_dead = (0u64..24).all(|r| {
        let m = (sigma_mod_24 * r) % 24;
        m != 3 && m != 19
    });
    if touchard_dead {
        return Ok(Some(CertLeafReason::TouchardMod24));
    }

    // 5. Sound prime-filtered asymptotic abundancy tail bound (replaces odd-integer bounds).
    if let Some((qs, threshold)) = cert_find_abundancy_tail_kmax(state, bound) {
        return Ok(Some(CertLeafReason::AbundancyTailBound { qs, threshold }));
    }

    // 5b. Partition-matched omega bounds:
    //     - gcd(N, 15) = 1: Prasad-Sunitha (`ω(N) ≥ 15`)
    //     - 3 ∤ N:          Coprime3Omega8 (`ω(N) ≥ 8`)
    //     - 3 ∣ N:          Div3Omega7     (`ω(N) ≥ 7`)
    let omega_target: Option<usize> = if state.has_excluded(3) && state.has_excluded(5) {
        Some(crate::manifest_constants::PRASAD_SUNITHA_PROOF_BOUND as usize)
    } else if state.has_excluded(3) {
        Some(crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize)
    } else if div_by_3 {
        Some(crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND as usize)
    } else {
        None
    };

    if let Some(required_omega) = omega_target {
        if let Some(z_max) = cert_uint_isqrt(bound / state.prefix_prod).try_as_u64() {
            let mut components: Vec<u64> = state.exact_vals.iter().map(|&(p, _)| p).collect();
            let mut q = 3u64;
            let mut iter = 0u64;
            while q <= z_max && components.len() < required_omega {
                iter += 1;
                if (iter & 0x3FF) == 0 {
                    ctx.tick()?;
                }
                if cert_is_prime(q) && !state.has_excluded(q) && !components.contains(&q) {
                    components.push(q);
                }
                match q.checked_add(2) {
                    Some(next_q) => q = next_q,
                    None => break,
                }
            }
            if components.len() < required_omega {
                components.sort_unstable();
                let reason = if state.has_excluded(3) && state.has_excluded(5) {
                    CertLeafReason::PrasadSunitha {
                        prime_limit: z_max,
                        components,
                    }
                } else if state.has_excluded(3) {
                    CertLeafReason::Coprime3Omega8 {
                        prime_limit: z_max,
                        components,
                    }
                } else {
                    CertLeafReason::Div3Omega7 {
                        prime_limit: z_max,
                        components,
                    }
                };
                return Ok(Some(reason));
            }
        }
    }

    // 6. Exact 1-prime, 2-prime, and 3-prime terminal refutations.
    if cert_check_single_prime_quadratic(state, bound) {
        return Ok(Some(CertLeafReason::SinglePrimeQuadratic));
    }
    if let Some((p_lo, p_hi)) = cert_check_two_prime_terminal(state, bound, 2000) {
        return Ok(Some(CertLeafReason::TwoPrimeTerminal { p_lo, p_hi }));
    }
    if let Some((p_lo, p_hi)) = cert_check_three_prime_terminal(state, bound, 400) {
        return Ok(Some(CertLeafReason::ThreePrimeTerminal { p_lo, p_hi }));
    }

    Ok(None)
}

pub(super) fn build_proof_tree_node(
    state: &CertBranchState,
    bound: Uint,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<crate::proof_tree_io::CertTreeNode, ProofTreeError> {
    use crate::proof_tree_io::{
        CertBipartitionChild, CertLeafReason, CertMinPrimeChild, CertTreeNode,
    };

    ctx.record_visit()?;

    if let Some(reason) = try_close_as_leaf(state, bound, ctx)? {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf { reason });
    }

    // 7. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`
    //    (handles unbounded even exponents 2e = 2, 4, 6, 8, 10, ... without any max_exponent cap).
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div: Box::new(CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            }),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 8. Dynamic next-prime upper bound split (`SplitMinPrime`) when the abundancy + magnitude
    //    budget bounds the smallest remaining prime factor to a compact window `[m, p_max]`.
    if let Some(p_max) = cert_dynamic_next_prime_upper_bound(state, bound, 48) {
        let m = cert_next_odd(state.min_prime);
        let no_more_reason =
            cert_bipartition_leaf_reason(1, state.prefix_prod, state.sigma_prefix)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let no_more = CertTreeNode::Leaf {
            reason: no_more_reason,
        };

        let mut children = Vec::new();
        let mut p = m;
        while p <= p_max {
            ctx.tick()?;
            if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                let child_state = state.with_min_prime_choice(p);
                let tree = build_proof_tree_node(&child_state, bound, ctx)?;
                children.push(CertMinPrimeChild { p, tree });
            }
            match p.checked_add(2) {
                Some(np) => p = np,
                None => break,
            }
        }

        let tail_state = state.with_min_prime(p_max.saturating_add(1));
        let tail = build_proof_tree_node(&tail_state, bound, ctx)?;
        return Ok(CertTreeNode::SplitMinPrime {
            p_max,
            no_more: Box::new(no_more),
            children,
            tail: Box::new(tail),
        });
    }

    // 9. Otherwise, split on the smallest unassigned odd prime `p >= min_prime`
    //    using `SplitPrimePower` (`not_div`, `exact p^2 || N`, `higher p^4 | N`),
    //    advancing `min_prime` monotonically across all three subtrees.
    let z_max_u = cert_uint_isqrt(bound / state.prefix_prod);
    let mut cand = cert_next_odd(state.min_prime);
    let mut split_prime = None;
    let mut iter = 0u64;
    while Uint::from_u64(cand) <= z_max_u {
        iter += 1;
        if (iter & 0x3FF) == 0 {
            ctx.tick()?;
        }
        if cert_is_prime(cand) && !state.has_exact_prime(cand) && !state.has_excluded(cand) {
            split_prime = Some(cand);
            break;
        }
        match cand.checked_add(2) {
            Some(next_cand) => cand = next_cand,
            None => break,
        }
    }

    if let Some(p) = split_prime {
        let not_div = build_proof_tree_node(&state.with_excluded(p), bound, ctx)?;
        let exact_state = state.with_exact(p, 1)?;
        let higher_state = state.with_higher(p, 1)?;
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e: 1,
            not_div: Box::new(not_div),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 10. Fallback exhaustive coprime prefix-suffix bipartition (only for tiny `z_max`).
    let z_max = z_max_u
        .try_as_u64()
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z_max u64",
        })?;
    let mut children = Vec::new();
    let mut z = 1u64;
    while z <= z_max {
        ctx.check_cancelled()?;
        let admissible = state.exact_vals.iter().all(|&(p, _)| !z.is_multiple_of(p))
            && state.excluded.iter().all(|&p| !z.is_multiple_of(p));
        if admissible {
            let reason = cert_bipartition_leaf_reason(z, state.prefix_prod, state.sigma_prefix)?;
            ctx.record_visit()?;
            ctx.record_leaf();
            ctx.record_eliminated_branches(1);
            children.push(CertBipartitionChild {
                z,
                tree: CertTreeNode::Leaf { reason },
            });
        }
        match z.checked_add(2) {
            Some(next_z) => z = next_z,
            None => break,
        }
    }

    Ok(CertTreeNode::SplitBipartition { z_max, children })
}

pub(super) struct PendingShard {
    pub(super) shard_id: String,
    pub(super) rel_file: String,
    pub(super) state: CertBranchState,
}

pub(super) fn build_skeleton_node(
    state: &CertBranchState,
    bound: Uint,
    depth: usize,
    shard_depth: usize,
    next_shard_idx: &mut usize,
    pending_shards: &mut Vec<PendingShard>,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<crate::proof_tree_io::CertTreeNode, ProofTreeError> {
    use crate::proof_tree_io::{
        CertBipartitionChild, CertLeafReason, CertMinPrimeChild, CertTreeNode,
    };

    ctx.record_visit()?;

    if let Some(reason) = try_close_as_leaf(state, bound, ctx)? {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf { reason });
    }

    if depth >= shard_depth {
        let shard_id = format!("shard_{:06}", *next_shard_idx);
        *next_shard_idx += 1;
        let rel_file = format!("shards/{}.json", shard_id);
        pending_shards.push(PendingShard {
            shard_id: shard_id.clone(),
            rel_file,
            state: state.clone(),
        });
        return Ok(CertTreeNode::ShardRef { shard_id });
    }

    // 7. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`.
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let exact = build_skeleton_node(
            &exact_state,
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        let higher = build_skeleton_node(
            &higher_state,
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div: Box::new(CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            }),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 8. Dynamic next-prime upper bound split (`SplitMinPrime`).
    if let Some(p_max) = cert_dynamic_next_prime_upper_bound(state, bound, 48) {
        let m = cert_next_odd(state.min_prime);
        let no_more_reason =
            cert_bipartition_leaf_reason(1, state.prefix_prod, state.sigma_prefix)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let no_more = CertTreeNode::Leaf {
            reason: no_more_reason,
        };

        let mut children = Vec::new();
        let mut p = m;
        while p <= p_max {
            ctx.tick()?;
            if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                let child_state = state.with_min_prime_choice(p);
                let tree = build_skeleton_node(
                    &child_state,
                    bound,
                    depth + 1,
                    shard_depth,
                    next_shard_idx,
                    pending_shards,
                    ctx,
                )?;
                children.push(CertMinPrimeChild { p, tree });
            }
            match p.checked_add(2) {
                Some(np) => p = np,
                None => break,
            }
        }

        let tail_state = state.with_min_prime(p_max.saturating_add(1));
        let tail = build_skeleton_node(
            &tail_state,
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        return Ok(CertTreeNode::SplitMinPrime {
            p_max,
            no_more: Box::new(no_more),
            children,
            tail: Box::new(tail),
        });
    }

    // 9. Split on the smallest unassigned odd prime `p >= min_prime`.
    let z_max_u = cert_uint_isqrt(bound / state.prefix_prod);
    let mut cand = cert_next_odd(state.min_prime);
    let mut split_prime = None;
    let mut iter = 0u64;
    while Uint::from_u64(cand) <= z_max_u {
        iter += 1;
        if (iter & 0x3FF) == 0 {
            ctx.tick()?;
        }
        if cert_is_prime(cand) && !state.has_exact_prime(cand) && !state.has_excluded(cand) {
            split_prime = Some(cand);
            break;
        }
        match cand.checked_add(2) {
            Some(next_cand) => cand = next_cand,
            None => break,
        }
    }

    if let Some(p) = split_prime {
        let not_div = build_skeleton_node(
            &state.with_excluded(p),
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        let exact_state = state.with_exact(p, 1)?;
        let higher_state = state.with_higher(p, 1)?;
        let exact = build_skeleton_node(
            &exact_state,
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        let higher = build_skeleton_node(
            &higher_state,
            bound,
            depth + 1,
            shard_depth,
            next_shard_idx,
            pending_shards,
            ctx,
        )?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e: 1,
            not_div: Box::new(not_div),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 10. Fallback exhaustive coprime prefix-suffix bipartition.
    let z_max = z_max_u
        .try_as_u64()
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z_max u64",
        })?;
    let mut children = Vec::new();
    let mut z = 1u64;
    while z <= z_max {
        ctx.check_cancelled()?;
        let admissible = state.exact_vals.iter().all(|&(p, _)| !z.is_multiple_of(p))
            && state.excluded.iter().all(|&p| !z.is_multiple_of(p));
        if admissible {
            let reason = cert_bipartition_leaf_reason(z, state.prefix_prod, state.sigma_prefix)?;
            ctx.record_visit()?;
            ctx.record_leaf();
            ctx.record_eliminated_branches(1);
            children.push(CertBipartitionChild {
                z,
                tree: CertTreeNode::Leaf { reason },
            });
        }
        match z.checked_add(2) {
            Some(next_z) => z = next_z,
            None => break,
        }
    }

    Ok(CertTreeNode::SplitBipartition { z_max, children })
}

/// Summary of a successfully emitted sharded proof-tree bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardedBundleSummary {
    pub bound: String,
    pub shard_count: usize,
    pub total_nodes: u64,
    pub total_leaves: u64,
    pub eliminated_branches: u64,
    pub manifest_path: PathBuf,
    pub root_sha256: String,
    pub manifest_sha256: String,
}

impl ShardedBundleSummary {
    /// Returns the ratio of eliminated candidate branches to total emitted proof-tree nodes.
    pub fn compression_ratio(&self) -> f64 {
        if self.total_nodes == 0 {
            0.0
        } else {
            self.eliminated_branches as f64 / self.total_nodes as f64
        }
    }
}

/// Deterministically emits a SHA-256-indexed sharded proof-tree certificate bundle
/// into `out_dir` (`root.json`, `shards/shard_XXXXXX.json`, `bundle_manifest.json`)
/// using Rayon parallelism across independent shards and atomic file staging.
pub fn emit_sharded_proof_tree_bundle(
    bound: Uint,
    out_dir: &Path,
    shard_depth: usize,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<ShardedBundleSummary, ProofTreeError> {
    let dir = crate::proof_tree_io::preflight_proof_tree_bundle_dir(out_dir).map_err(|e| {
        ProofTreeError::IoError {
            message: format!(
                "failed to prepare bundle directory '{}': {}",
                out_dir.display(),
                e
            ),
        }
    })?;

    let mut skeleton_ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let mut next_shard_idx = 0usize;
    let mut pending_shards = Vec::new();
    let skeleton_tree = build_skeleton_node(
        &CertBranchState::root(),
        bound,
        0,
        shard_depth,
        &mut next_shard_idx,
        &mut pending_shards,
        &mut skeleton_ctx,
    )?;

    let bound_str = bound.to_string();
    let root_cert = crate::proof_tree_io::ProofTreeCertificate {
        bound: bound_str.clone(),
        tree: skeleton_tree,
    };
    let root_path = dir.join("root.json");
    let root_sha256 = crate::proof_tree_io::write_json_atomic_with_sha256(&root_path, &root_cert)
        .map_err(|e| ProofTreeError::IoError {
        message: format!("failed to write '{}': {}", root_path.display(), e),
    })?;

    if emit_progress {
        eprintln!(
            "[proof-tree-bundle] skeleton written (shards={}, root_sha256={})",
            pending_shards.len(),
            root_sha256
        );
    }

    // Build and write each shard in parallel; Rayon preserves the deterministic
    // order of `pending_shards` in the collected results.
    let _witness_guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
    let shard_outputs: Vec<(crate::proof_tree_io::ProofTreeShardSpec, u64, u64, u64)> =
        pending_shards
            .par_iter()
            .map(|pending| {
                let mut local_ctx = ProofTreeBuildCtx::new(shutdown_flag, false);
                let subtree = build_proof_tree_node(&pending.state, bound, &mut local_ctx)?;
                let expected_ctx = pending.state.to_cert_branch_ctx();
                let shard_file = crate::proof_tree_io::ProofTreeShardFile {
                    shard_id: pending.shard_id.clone(),
                    bound: bound_str.clone(),
                    ctx: expected_ctx.clone(),
                    tree: subtree,
                };
                let shard_path = dir.join(&pending.rel_file);
                let sha256 =
                    crate::proof_tree_io::write_json_atomic_with_sha256(&shard_path, &shard_file)
                        .map_err(|e| ProofTreeError::IoError {
                        message: format!("failed to write '{}': {}", shard_path.display(), e),
                    })?;
                Ok((
                    crate::proof_tree_io::ProofTreeShardSpec {
                        shard_id: pending.shard_id.clone(),
                        file: pending.rel_file.clone(),
                        sha256,
                        expected_ctx,
                    },
                    local_ctx.nodes_visited,
                    local_ctx.leaves_pruned,
                    local_ctx.eliminated_branches,
                ))
            })
            .collect::<Result<Vec<_>, ProofTreeError>>()?;

    let mut total_nodes = skeleton_ctx.nodes_visited;
    let mut total_leaves = skeleton_ctx.leaves_pruned;
    let mut eliminated_branches = skeleton_ctx.eliminated_branches;
    let mut shard_specs = Vec::with_capacity(shard_outputs.len());
    for (spec, nodes, leaves, eliminated) in shard_outputs {
        total_nodes = total_nodes.saturating_add(nodes);
        total_leaves = total_leaves.saturating_add(leaves);
        eliminated_branches = eliminated_branches.saturating_add(eliminated);
        shard_specs.push(spec);
    }

    let manifest = crate::proof_tree_io::ProofTreeBundleManifest {
        bound: bound_str.clone(),
        root_file: "root.json".to_string(),
        root_sha256: root_sha256.clone(),
        shards: shard_specs,
    };
    let manifest_path = dir.join("bundle_manifest.json");
    let manifest_sha256 =
        crate::proof_tree_io::write_json_atomic_with_sha256(&manifest_path, &manifest).map_err(
            |e| ProofTreeError::IoError {
                message: format!("failed to write '{}': {}", manifest_path.display(), e),
            },
        )?;

    Ok(ShardedBundleSummary {
        bound: bound_str,
        shard_count: manifest.shards.len(),
        total_nodes,
        total_leaves,
        eliminated_branches,
        manifest_path,
        root_sha256,
        manifest_sha256,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`, with
/// cooperative cancellation and optional throttled progress logging to `stderr`.
pub fn emit_bounded_proof_tree_checked(
    bound: u128,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<crate::proof_tree_io::ProofTreeCertificate, ProofTreeError> {
    let mut ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let tree = build_proof_tree_node(&CertBranchState::root(), Uint::from_u128(bound), &mut ctx)?;
    Ok(crate::proof_tree_io::ProofTreeCertificate {
        bound: bound.to_string(),
        tree,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_bounded_proof_tree(bound: u128) -> crate::proof_tree_io::ProofTreeCertificate {
    emit_bounded_proof_tree_checked(bound, None, false)
        .expect("bounded proof-tree emission failed unexpectedly")
}
