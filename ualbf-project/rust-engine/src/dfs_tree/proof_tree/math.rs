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

/// Checks whether prime-filtered `AbundancyTailBound { qs, threshold }` holds for `state`
/// at `bound` using exact 512-bit integer arithmetic matching `checkAbundancyStarvation` in Lean 4.
/// Returns `Some((qs, threshold))` where `qs` is the sorted list of unassigned odd primes in
/// `[nextOdd(min_prime), threshold)`.
pub(in crate::dfs_tree) fn cert_find_abundancy_tail_kmax(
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
pub(in crate::dfs_tree) fn cert_check_two_prime_terminal(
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
pub(in crate::dfs_tree) fn cert_check_three_prime_terminal(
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

#[inline]
pub(super) fn cert_count_special_exact(exact_vals: &[(u64, u32)]) -> usize {
    exact_vals
        .iter()
        .filter(|&&(p, e)| p % 4 == 1 && e % 2 == 1)
        .count()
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
