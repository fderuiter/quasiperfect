use super::state::CertBranchState;
use crate::types::{Uint, UintExt};

pub(in crate::dfs_tree) fn cert_is_prime(n: u64) -> bool {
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

pub(in crate::dfs_tree) fn cert_sigma_prime_pow(p: u64, k: u32) -> Option<Uint> {
    let p_u = Uint::from_u64(p);
    let mut acc = Uint::one();
    for _ in 0..k {
        acc = acc.checked_mul(p_u)?.checked_add(Uint::one())?;
    }
    Some(acc)
}

pub(in crate::dfs_tree) fn cert_sigma_nat_u128(n: u128) -> Option<Uint> {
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

pub(in crate::dfs_tree) fn cert_find_bad_mod8_prime_factor(s: Uint) -> Option<u64> {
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
pub(in crate::dfs_tree) fn cert_next_odd(n: u64) -> u64 {
    if n % 2 == 1 {
        n
    } else {
        n.saturating_add(1)
    }
}

pub(in crate::dfs_tree) fn cert_uint_isqrt(n: Uint) -> Uint {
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
pub(in crate::dfs_tree) fn cert_uint_iroot4(n: Uint) -> Uint {
    cert_uint_isqrt(cert_uint_isqrt(n))
}

/// Checks whether `AbundancyTailBound { k_max }` holds for `state` at `bound`
/// using exact 512-bit integer arithmetic matching `UALBF.Certificate.checkLeaf`.
pub(in crate::dfs_tree) fn cert_find_abundancy_tail_kmax(
    state: &CertBranchState,
    bound: Uint,
) -> Option<u32> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let forced = state.forced_div()?;
    if forced > bound {
        return None;
    }

    let mut sq_prod = forced;
    let mut k_max: u32 = 0;

    // Find smallest k_max such that forced * oddSqProd(m, k_max + 1) > bound.
    loop {
        let odd_val = m.checked_add(2u64.checked_mul(u64::from(k_max))?)?;
        let odd_sq = Uint::from_u64(odd_val) * Uint::from_u64(odd_val);
        let next_sq = sq_prod.checked_mul(odd_sq)?;
        if next_sq > bound {
            break;
        }
        sq_prod = next_sq;
        k_max = k_max.checked_add(1)?;
        if k_max > 64 {
            return None;
        }
    }

    let mut a_num = state.sigma_prefix;
    let mut a_den = state.prefix_prod;
    for &(p, _) in &state.higher_divs {
        a_num = a_num.checked_mul(Uint::from_u64(p))?;
        a_den = a_den.checked_mul(Uint::from_u64(p - 1))?;
    }
    for j in 0..k_max {
        let odd_val = m.checked_add(2u64.checked_mul(u64::from(j))?)?;
        a_num = a_num.checked_mul(Uint::from_u64(odd_val))?;
        a_den = a_den.checked_mul(Uint::from_u64(odd_val - 1))?;
    }

    let two_den = a_den.checked_mul(Uint::from_u64(2))?;
    if a_num <= two_den {
        Some(k_max)
    } else {
        None
    }
}

/// Exact single-prime quadratic refutation matching `noSinglePrimeSquareSolution` in Lean 4.
pub(in crate::dfs_tree) fn cert_no_single_prime_square_solution(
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
pub(in crate::dfs_tree) fn cert_check_single_prime_quadratic(
    state: &CertBranchState,
    bound: Uint,
) -> bool {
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

/// Checks whether `TwoPrimeTerminal { p_max }` holds for `state` at `bound`
/// when `p_max - m <= max_span`.
pub(in crate::dfs_tree) fn cert_check_two_prime_terminal(
    state: &CertBranchState,
    bound: Uint,
    max_span: u64,
) -> Option<u64> {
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
    let p_max = cert_uint_iroot4(bound / state.prefix_prod).try_as_u64()?;
    if p_max >= m && p_max - m > max_span {
        return None;
    }
    // Verify `(p_max + 1)^4 * prefix_prod > bound`.
    let p_next_u = Uint::from_u64(p_max.checked_add(1)?);
    let p_next4_exceeds = p_next_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v))
        .is_none_or(|n| n > bound);
    if !p_next4_exceeds {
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

    let mut p = m;
    while p <= p_max {
        if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
            let child_state = state.with_exact(p, 1).ok()?;
            if !cert_no_single_prime_square_solution(&child_state, bound, p + 2).unwrap_or(false) {
                return None;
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
            if !p4_ok {
                return None;
            }
        }
        match p.checked_add(2) {
            Some(np) => p = np,
            None => break,
        }
    }
    Some(p_max)
}

/// Computes the dynamic next-prime upper bound `p_max` where setting `min_prime = p_max + 1`
/// immediately closes the remaining infinite tail via `AbundancyTailBound`.
/// Returns `Some(p_max)` when `p_max >= m` and `p_max - m <= max_span`.
pub(in crate::dfs_tree) fn cert_dynamic_next_prime_upper_bound(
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

/// Mirrors Lean 4 `noOddPrimeFitsAux` (fuel = 64) for `Mod16Conservation`.
pub(super) fn cert_no_odd_prime_fits(state: &CertBranchState, bound: Uint) -> bool {
    let Some(forced_div) = state.forced_div() else {
        return true;
    };
    let mut q = cert_next_odd(state.min_prime.max(3));
    for _ in 0..64 {
        let fits = Uint::from_u64(q)
            .checked_mul(Uint::from_u64(q))
            .and_then(|q2| forced_div.checked_mul(q2))
            .is_some_and(|prod| prod <= bound);
        if !fits {
            return true;
        }
        if cert_is_prime(q) && !state.has_exact_prime(q) && !state.has_excluded(q) {
            return false;
        }
        match q.checked_add(2) {
            Some(nq) => q = nq,
            None => return true,
        }
    }
    let fits = Uint::from_u64(q)
        .checked_mul(Uint::from_u64(q))
        .and_then(|q2| forced_div.checked_mul(q2))
        .is_some_and(|prod| prod <= bound);
    !fits
}

#[inline]
fn cert_next_mod4_eq1(m: u64) -> u64 {
    match m % 4 {
        1 => m,
        0 => m.saturating_add(1),
        2 => m.saturating_add(3),
        _ => m.saturating_add(2),
    }
}

/// Mirrors Lean 4 `noMod4Eq1PrimeFitsAux` (fuel = 64) for `SpecialFactorParity`.
pub(super) fn cert_no_mod4_eq1_prime_fits(state: &CertBranchState, bound: Uint) -> bool {
    let Some(forced_div) = state.forced_div() else {
        return true;
    };
    let mut q = cert_next_mod4_eq1(state.min_prime.max(5));
    for _ in 0..64 {
        let fits = Uint::from_u64(q)
            .checked_mul(Uint::from_u64(q))
            .and_then(|q2| forced_div.checked_mul(q2))
            .is_some_and(|prod| prod <= bound);
        if !fits {
            return true;
        }
        if cert_is_prime(q) && !state.has_exact_prime(q) && !state.has_excluded(q) {
            return false;
        }
        match q.checked_add(4) {
            Some(nq) => q = nq,
            None => return true,
        }
    }
    let fits = Uint::from_u64(q)
        .checked_mul(Uint::from_u64(q))
        .and_then(|q2| forced_div.checked_mul(q2))
        .is_some_and(|prod| prod <= bound);
    !fits
}
