use crate::types::{Uint, UintExt};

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

pub(super) fn cert_isqrt_u128(n: u128) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as u128;
    while (x + 1).saturating_mul(x + 1) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x as u64
}

/// Maximum supported in-memory bound for `--emit-proof-tree` (10^18).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000_000_000;

/// Structured errors returned during bounded proof-tree emission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofTreeError {
    Interrupted {
        nodes_visited: u64,
        leaves_pruned: u64,
    },
    ArithmeticOverflow {
        context: &'static str,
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
                    "u128 arithmetic overflow during proof-tree emission ({})",
                    context
                )
            }
        }
    }
}

impl std::error::Error for ProofTreeError {}

pub(super) fn cert_sigma_prime_pow(p: u64, k: u32) -> Option<u128> {
    let mut acc = 1u128;
    for _ in 0..k {
        acc = acc.checked_mul(u128::from(p))?.checked_add(1)?;
    }
    Some(acc)
}

pub(super) fn cert_sigma_nat(n: u128) -> Option<u128> {
    if n == 0 {
        return Some(0);
    }
    let mut sum = 0u128;
    let mut d = 1u128;
    while d.checked_mul(d).is_some_and(|sq| sq <= n) {
        if n.is_multiple_of(d) {
            sum = sum.checked_add(d)?;
            let q = n / d;
            if q != d {
                sum = sum.checked_add(q)?;
            }
        }
        d = d.checked_add(1)?;
    }
    Some(sum)
}

pub(super) fn cert_find_bad_mod8_prime_factor(mut s: u128) -> Option<u64> {
    let mut d = 2u128;
    while d.saturating_mul(d) <= s {
        if s.is_multiple_of(d) {
            let q = d as u64;
            if q != 2 && (q % 8 == 5 || q % 8 == 7) {
                return Some(q);
            }
            while s.is_multiple_of(d) {
                s /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if s > 1 && s <= u64::MAX as u128 {
        let q = s as u64;
        if q != 2 && (q % 8 == 5 || q % 8 == 7) {
            return Some(q);
        }
    }
    None
}

#[inline]
pub(super) fn cert_next_odd(n: u64) -> u64 {
    if n % 2 == 1 {
        n
    } else {
        n.saturating_add(1)
    }
}

#[inline]
pub(super) fn cert_iroot4_u128(n: u128) -> u64 {
    let s = cert_isqrt_u128(n);
    cert_isqrt_u128(u128::from(s))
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

#[derive(Clone, Debug)]
pub(super) struct CertBranchState {
    exact_vals: Vec<(u64, u32)>,
    pub(super) prefix_prod: u128,
    sigma_prefix: u128,
    excluded: Vec<u64>,
    pub(super) higher_divs: Vec<(u64, u32)>,
    pub(super) min_prime: u64,
}

impl CertBranchState {
    pub(super) fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: 1,
            sigma_prefix: 1,
            excluded: Vec::new(),
            higher_divs: Vec::new(),
            min_prime: 3,
        }
    }

    pub(super) fn forced_div(&self) -> Option<u128> {
        let mut acc = self.prefix_prod;
        for &(p, k) in &self.higher_divs {
            let pk = u128::from(p).checked_pow(k)?;
            acc = acc.checked_mul(pk)?;
        }
        Some(acc)
    }

    fn has_exact_prime(&self, p: u64) -> bool {
        self.exact_vals.iter().any(|&(q, _)| q == p)
    }

    fn has_excluded(&self, p: u64) -> bool {
        self.excluded.contains(&p)
    }

    fn prime_divides(&self, p: u64) -> bool {
        self.has_exact_prime(p) || self.higher_divs.iter().any(|&(q, _)| q == p)
    }

    fn all_odd_primes_decided_below(&self, p: u64) -> bool {
        let mut q = cert_next_odd(self.min_prime);
        while q < p {
            if cert_is_prime(q) && !self.has_exact_prime(q) && !self.has_excluded(q) {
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
        next.excluded.push(p);
        next
    }

    pub(super) fn with_exact(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "with_exact exponent 2*e",
        })?;
        let p_pow = u128::from(p)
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
        next.exact_vals.push((p, e));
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
        next.higher_divs.push((p, next_exp));
        Ok(next)
    }

    fn with_min_prime_choice(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.higher_divs.retain(|&(q, _)| q != p);
        next.higher_divs.push((p, 2));
        next.min_prime = self.min_prime.max(p.saturating_add(2));
        next
    }

    pub(super) fn with_min_prime(&self, new_min: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.min_prime.max(new_min);
        next
    }
}

/// Checks whether `AbundancyTailBound { k_max }` holds for `state` at `bound`
/// using exact 512-bit integer arithmetic matching `UALBF.Certificate.checkLeaf`.
pub(super) fn cert_find_abundancy_tail_kmax(state: &CertBranchState, bound: u128) -> Option<u32> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let forced = state.forced_div()?;
    if forced > bound {
        return None;
    }

    let bound_u = Uint::from_u128(bound);
    let mut sq_prod = Uint::from_u128(forced);
    let mut k_max: u32 = 0;

    // Find smallest k_max such that forced * oddSqProd(m, k_max + 1) > bound.
    loop {
        let odd_val = m.checked_add(2u64.checked_mul(u64::from(k_max))?)?;
        let odd_sq = Uint::from_u64(odd_val) * Uint::from_u64(odd_val);
        let next_sq = sq_prod.checked_mul(odd_sq)?;
        if next_sq > bound_u {
            break;
        }
        sq_prod = next_sq;
        k_max = k_max.checked_add(1)?;
        if k_max > 64 {
            return None;
        }
    }

    let mut a_num = Uint::from_u128(state.sigma_prefix);
    let mut a_den = Uint::from_u128(state.prefix_prod);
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
pub(super) fn cert_no_single_prime_square_solution(
    state: &CertBranchState,
    bound: u128,
    m: u64,
) -> Option<bool> {
    let s = state.sigma_prefix;
    if s == 0 {
        return Some(false);
    }
    let two_nl = state.prefix_prod.checked_mul(2)?;
    if s >= two_nl {
        return Some(true);
    }
    let a = two_nl - s;
    let s_u = Uint::from_u128(s);
    let a_u = Uint::from_u128(a);
    let disc = s_u.checked_mul(s_u)?.checked_add(
        Uint::from_u64(4)
            .checked_mul(a_u)?
            .checked_mul(Uint::from_u128(s - 1))?,
    )?;
    let r = cert_uint_isqrt(disc);
    if r * r != disc {
        return Some(true);
    }
    let two_a = Uint::from_u64(2).checked_mul(a_u)?;
    let numer = s_u.checked_add(r)?;
    if numer % two_a != Uint::zero() {
        return Some(true);
    }
    let q_u = numer / two_a;
    let q = match q_u.try_as_u64() {
        Some(v) => v,
        None => return Some(true),
    };
    let q_sq_exceeds = u128::from(q)
        .checked_mul(u128::from(q))
        .and_then(|q2| state.prefix_prod.checked_mul(q2))
        .is_none_or(|n| n > bound);
    Some(
        q < m
            || q_sq_exceeds
            || !(cert_is_prime(q) && q % 2 == 1)
            || state.has_exact_prime(q)
            || state.has_excluded(q),
    )
}

/// Checks whether `SinglePrimeQuadratic` holds for `state` at `bound`.
pub(super) fn cert_check_single_prime_quadratic(state: &CertBranchState, bound: u128) -> bool {
    if !state.higher_divs.is_empty() {
        return false;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return false;
    }
    let m_u128 = u128::from(m);
    let m4_exceeds = m_u128
        .checked_pow(4)
        .and_then(|m4| state.prefix_prod.checked_mul(m4))
        .is_none_or(|n| n > bound);
    if !m4_exceeds {
        return false;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    not_self_qpn && cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false)
}

/// Checks whether `TwoPrimeTerminal { p_max }` holds for `state` at `bound`
/// when `p_max - m <= max_span`.
pub(super) fn cert_check_two_prime_terminal(
    state: &CertBranchState,
    bound: u128,
    max_span: u64,
) -> Option<u64> {
    if !state.higher_divs.is_empty() {
        return None;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let m_u128 = u128::from(m);
    let m6_exceeds = m_u128
        .checked_pow(6)
        .and_then(|m6| state.prefix_prod.checked_mul(m6))
        .is_none_or(|n| n > bound);
    if !m6_exceeds {
        return None;
    }
    let p_max = cert_iroot4_u128(bound / state.prefix_prod);
    if p_max >= m && p_max - m > max_span {
        return None;
    }
    // Verify `(p_max + 1)^4 * prefix_prod > bound`.
    let p_next_u = u128::from(p_max.checked_add(1)?);
    let p_next4_exceeds = p_next_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v))
        .is_none_or(|n| n > bound);
    if !p_next4_exceeds {
        return None;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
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
            let p4_u = u128::from(p).checked_pow(4);
            let p4_ok = match p4_u.and_then(|v| state.prefix_prod.checked_mul(v)) {
                None => true,
                Some(n_p4) if n_p4 > bound => true,
                Some(n_p4) => {
                    let s_p4 = cert_sigma_prime_pow(p, 4)?;
                    let lhs = state.sigma_prefix.checked_mul(s_p4);
                    let rhs = n_p4.checked_mul(2).and_then(|v| v.checked_add(1));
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
pub(super) fn cert_dynamic_next_prime_upper_bound(
    state: &CertBranchState,
    bound: u128,
    max_span: u64,
) -> Option<u64> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 || !state.higher_divs.is_empty() {
        return None;
    }
    let z_max = cert_isqrt_u128(bound / state.prefix_prod);
    let hi_cap = z_max.min(m.saturating_add(max_span));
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

pub(super) struct ProofTreeBuildCtx<'a> {
    shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
    nodes_visited: u64,
    leaves_pruned: u64,
    start_time: std::time::Instant,
    last_progress_log: std::time::Instant,
    progress_interval: std::time::Duration,
    emit_progress: bool,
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
            start_time: now,
            last_progress_log: now,
            progress_interval: std::time::Duration::from_secs(2),
            emit_progress,
        }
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
    prefix_prod: u128,
    sigma_prefix: u128,
) -> Result<crate::trace::CertLeafReason, ProofTreeError> {
    use crate::trace::CertLeafReason;

    if sigma_prefix == 0 {
        return Err(ProofTreeError::ArithmeticOverflow {
            context: "bipartition sigma_prefix is zero",
        });
    }
    let z_u128 = u128::from(z);
    let z_sq = z_u128
        .checked_mul(z_u128)
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z^2",
        })?;
    let two_n_plus_one = z_sq
        .checked_mul(2)
        .and_then(|v| v.checked_mul(prefix_prod))
        .and_then(|v| v.checked_add(1))
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition 2 * z^2 * prefix_prod + 1",
        })?;
    if !two_n_plus_one.is_multiple_of(sigma_prefix) {
        Ok(CertLeafReason::SuffixCongruence)
    } else {
        let s_total = if z == 1 {
            sigma_prefix
        } else {
            let sigma_z_sq = cert_sigma_nat(z_sq).ok_or(ProofTreeError::ArithmeticOverflow {
                context: "bipartition sigma(z^2)",
            })?;
            sigma_prefix
                .checked_mul(sigma_z_sq)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "bipartition sigma_prefix * sigma(z^2)",
                })?
        };
        if s_total % 24 != 3 && s_total % 24 != 19 {
            Ok(CertLeafReason::TouchardMod24)
        } else {
            Ok(CertLeafReason::DirectCheck)
        }
    }
}

pub(super) fn build_proof_tree_node(
    state: &CertBranchState,
    bound: u128,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<crate::trace::CertTreeNode, ProofTreeError> {
    use crate::trace::{CertBipartitionChild, CertLeafReason, CertMinPrimeChild, CertTreeNode};

    ctx.record_visit()?;

    // 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
    // `None` means `forced_div()` exceeded `u128::MAX`, which strictly exceeds any `bound: u128`.
    if state.forced_div().is_none_or(|d| d > bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        });
    }

    // 2. Prefix abundancy overflow (`sigma(N_L) >= 2 * N_L + 2`).
    if state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(2))
        .is_some_and(|rhs| state.sigma_prefix >= rhs)
    {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::AbundancyOverflow,
        });
    }

    // 3. Direct mod-8 exponent bounds (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`) and
    //    modular sieve obstructions on assigned exact prime-power valuations.
    let div_by_3 = state.prime_divides(3);
    for &(p, e) in &state.exact_vals {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "sieve exponent 2*e",
        })?;
        if (p % 8 == 3 && !two_e.is_multiple_of(4))
            || (p % 8 == 5 && two_e % 8 != 0 && two_e % 8 != 6)
        {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::Mod8ExpBound { p, e },
            });
        }
        let s_pe = cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "sieve sigma(p^(2e))",
        })?;
        if s_pe.is_multiple_of(5) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod5 { p, e },
            });
        }
        if div_by_3 && s_pe.is_multiple_of(3) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod3 { p, e },
            });
        }
        if let Some(q) = cert_find_bad_mod8_prime_factor(s_pe) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod8 { p, e, q },
            });
        }
    }

    // 3b. Partition-aware Euler ceiling (`qpn_totient_bound*`).
    {
        let (c_num, c_den) = if state.has_excluded(3) && state.has_excluded(5) {
            (
                u128::from(crate::manifest_constants::EULER_CEILING_NUM),
                u128::from(crate::manifest_constants::EULER_CEILING_DEN),
            )
        } else if state.has_excluded(3) {
            (
                u128::from(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_NUM),
                u128::from(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_DEN),
            )
        } else {
            (
                u128::from(crate::manifest_constants::EULER_CEILING_DIV_3_NUM),
                u128::from(crate::manifest_constants::EULER_CEILING_DIV_3_DEN),
            )
        };
        let mut prod_num = 1u128;
        let mut prod_den = 1u128;
        let mut euler_overflow = false;
        for p in state
            .exact_vals
            .iter()
            .map(|&(p, _)| p)
            .chain(state.higher_divs.iter().map(|&(p, _)| p))
        {
            match (
                prod_num.checked_mul(u128::from(p)),
                prod_den.checked_mul(u128::from(p - 1)),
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
                    ctx.record_leaf();
                    return Ok(CertTreeNode::Leaf {
                        reason: CertLeafReason::EulerCeiling,
                    });
                }
            }
        }
    }

    // 4. Global Touchard mod-24 reachability (`reachability_soundness`).
    let sigma_mod_24 = state.sigma_prefix % 24;
    let touchard_dead = (0u128..24).all(|r| {
        let m = (sigma_mod_24 * r) % 24;
        m != 3 && m != 19
    });
    if touchard_dead {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TouchardMod24,
        });
    }

    // 5. Sound asymptotic abundancy tail bound (replaces conditional starvation prunes).
    if let Some(k_max) = cert_find_abundancy_tail_kmax(state, bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::AbundancyTailBound { k_max },
        });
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
        let z_max = cert_isqrt_u128(bound / state.prefix_prod);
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
            ctx.record_leaf();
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
            return Ok(CertTreeNode::Leaf { reason });
        }
    }

    // 6. Exact 1-prime and 2-prime terminal refutations (replaces phase4_exact_ray_casting).
    if cert_check_single_prime_quadratic(state, bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::SinglePrimeQuadratic,
        });
    }
    if let Some(p_max) = cert_check_two_prime_terminal(state, bound, 2000) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TwoPrimeTerminal { p_max },
        });
    }

    // 7. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`
    //    (handles unbounded even exponents 2e = 2, 4, 6, 8, 10, ... without any max_exponent cap).
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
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
        ctx.record_leaf();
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
    let z_max = cert_isqrt_u128(bound / state.prefix_prod);
    let mut cand = cert_next_odd(state.min_prime);
    let mut split_prime = None;
    let mut iter = 0u64;
    while cand <= z_max {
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
    let mut children = Vec::new();
    let mut z = 1u64;
    while z <= z_max {
        ctx.check_cancelled()?;
        let admissible = state.exact_vals.iter().all(|&(p, _)| !z.is_multiple_of(p))
            && state.excluded.iter().all(|&p| !z.is_multiple_of(p));
        if admissible {
            let reason = cert_bipartition_leaf_reason(z, state.prefix_prod, state.sigma_prefix)?;
            ctx.record_leaf();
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

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`, with
/// cooperative cancellation and optional throttled progress logging to `stderr`.
pub fn emit_bounded_proof_tree_checked(
    bound: u128,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<crate::trace::ProofTreeCertificate, ProofTreeError> {
    let mut ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let tree = build_proof_tree_node(&CertBranchState::root(), bound, &mut ctx)?;
    Ok(crate::trace::ProofTreeCertificate {
        bound: bound.to_string(),
        tree,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_bounded_proof_tree(bound: u128) -> crate::trace::ProofTreeCertificate {
    emit_bounded_proof_tree_checked(bound, None, false)
        .expect("bounded proof-tree emission failed unexpectedly")
}
