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

/// Maximum supported in-memory bound for `--emit-proof-tree` (10^12).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000;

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

#[derive(Clone, Debug)]
pub(super) struct CertBranchState {
    exact_vals: Vec<(u64, u32)>,
    pub(super) prefix_prod: u128,
    sigma_prefix: u128,
    excluded: Vec<u64>,
    pub(super) higher_divs: Vec<(u64, u32)>,
}

impl CertBranchState {
    pub(super) fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: 1,
            sigma_prefix: 1,
            excluded: Vec::new(),
            higher_divs: Vec::new(),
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

    fn with_excluded(&self, p: u64) -> Self {
        let mut next = self.clone();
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
        next.higher_divs.retain(|&(q, _)| q != p);
        next.higher_divs.push((p, next_exp));
        Ok(next)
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
    use crate::trace::{CertBipartitionChild, CertLeafReason, CertTreeNode};

    ctx.record_visit()?;

    // 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
    // `None` means `forced_div()` exceeded `u128::MAX`, which strictly exceeds any `bound: u128`.
    if state.forced_div().is_none_or(|d| d > bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        });
    }

    // 2. Direct mod-8 exponent bounds (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`) and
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

    // 2b. Partition-aware Euler ceiling (`qpn_totient_bound*`).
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

    // 3. Global Touchard mod-24 reachability (`reachability_soundness`).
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

    let z_max = cert_isqrt_u128(bound / state.prefix_prod);

    // 4. Partition-matched omega bounds:
    //    - gcd(N, 15) = 1: Prasad-Sunitha (`ω(N) ≥ 15`)
    //    - 3 ∤ N:          Coprime3Omega8 (`ω(N) ≥ 8`)
    //    - 3 ∣ N:          Div3Omega7     (`ω(N) ≥ 7`)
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

    // 5. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`.
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
        ctx.record_leaf();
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

    // 6. Split on small odd primes 3, 5 first (unlocks mod-3 sieve and Prasad-Sunitha),
    //    and keep splitting while `z_max` is large.
    let split_prime: Option<u64> = if !state.has_exact_prime(3) && !state.has_excluded(3) {
        Some(3)
    } else if state.has_excluded(3) && !state.has_exact_prime(5) && !state.has_excluded(5) {
        Some(5)
    } else if z_max > 64 {
        let mut cand = 3u64;
        let mut chosen = None;
        let mut iter = 0u64;
        while cand <= z_max {
            iter += 1;
            if (iter & 0x3FF) == 0 {
                ctx.tick()?;
            }
            if cert_is_prime(cand) && !state.has_exact_prime(cand) && !state.has_excluded(cand) {
                chosen = Some(cand);
                break;
            }
            match cand.checked_add(2) {
                Some(next_cand) => cand = next_cand,
                None => break,
            }
        }
        chosen
    } else {
        None
    };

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

    // 7. Exhaustive coprime prefix-suffix bipartition (`UALBF.Bipartition` / `no_solution_no_qpn`).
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
