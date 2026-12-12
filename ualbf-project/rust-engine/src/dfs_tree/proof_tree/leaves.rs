use super::math::{
    cert_check_single_prime_quadratic, cert_check_two_prime_terminal,
    cert_find_abundancy_tail_kmax, cert_find_bad_mod8_prime_factor, cert_is_prime, cert_next_odd,
    cert_no_mod4_eq1_prime_fits, cert_no_odd_prime_fits, cert_sigma_prime_pow, cert_uint_isqrt,
};
use super::state::CertBranchState;
use super::{ProofTreeError, TRIAL_DIV_PRIME_THRESHOLD, TRIAL_DIV_SUFFIX_THRESHOLD};
use crate::math::factorization::{generate_pocklington_certificate, PrimalityCertificate};
use crate::proof_tree_io::{CertFactorizationWitness, CertLeafReason};
use crate::types::{Uint, UintExt};
use std::collections::HashMap;

/// Conservative per-node serialized JSON byte estimate used to trip `byte_budget`
/// before allocating oversized subtrees in memory.
const ESTIMATED_BYTES_PER_NODE: u64 = 128;

/// Emits a Pocklington/BLS primality certificate for `p` when `p >= TRIAL_DIV_PRIME_THRESHOLD`.
/// Returns `Ok(None)` for small primes below the Lean 4 trial-division threshold.
pub fn build_primality_cert_if_needed(
    p: u64,
) -> Result<Option<PrimalityCertificate>, ProofTreeError> {
    if p < TRIAL_DIV_PRIME_THRESHOLD {
        return Ok(None);
    }
    let cert = generate_pocklington_certificate(Uint::from_u64(p)).ok_or(
        ProofTreeError::ArithmeticOverflow {
            context: "failed to generate Pocklington/BLS primality certificate",
        },
    )?;
    Ok(Some(cert))
}

/// Factors a positive `u64` into strictly increasing `(prime, exponent)` pairs.
fn factorize_u64_strictly_increasing(mut n: u64) -> Vec<(u64, u32)> {
    let mut factors = Vec::new();
    if n <= 1 {
        return factors;
    }
    let mut d = 2u64;
    let mut e = 0u32;
    while n.is_multiple_of(d) {
        n /= d;
        e += 1;
    }
    if e > 0 {
        factors.push((d, e));
    }
    d = 3;
    while d.saturating_mul(d) <= n {
        let mut exp = 0u32;
        while n.is_multiple_of(d) {
            n /= d;
            exp += 1;
        }
        if exp > 0 {
            factors.push((d, exp));
        }
        if n > 1 && cert_is_prime(n) {
            factors.push((n, 1));
            return factors;
        }
        match d.checked_add(2) {
            Some(nd) => d = nd,
            None => break,
        }
    }
    if n > 1 {
        factors.push((n, 1));
    }
    factors
}

/// Emits a complete prime-power `CertFactorizationWitness` for suffix root `z` when
/// `z >= TRIAL_DIV_SUFFIX_THRESHOLD`, or `Ok(None)` below the threshold.
pub fn build_factorization_witness_if_needed(
    z: u64,
) -> Result<Option<CertFactorizationWitness>, ProofTreeError> {
    if z < TRIAL_DIV_SUFFIX_THRESHOLD {
        return Ok(None);
    }
    let factors = factorize_u64_strictly_increasing(z);
    let mut prime_certs = Vec::with_capacity(factors.len());
    for &(p, _) in &factors {
        let cert = if p < TRIAL_DIV_PRIME_THRESHOLD {
            PrimalityCertificate::SmallPrime { n: p.to_string() }
        } else {
            generate_pocklington_certificate(Uint::from_u64(p)).ok_or(
                ProofTreeError::ArithmeticOverflow {
                    context: "failed to generate factorization prime certificate",
                },
            )?
        };
        prime_certs.push(cert);
    }
    Ok(Some(CertFactorizationWitness {
        z: z.to_string(),
        factors,
        prime_certs,
    }))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CachedSieveEntry {
    div_by_5: bool,
    div_by_3: bool,
    bad_mod8: Option<u64>,
}

pub(in crate::dfs_tree) struct ProofTreeBuildCtx<'a> {
    shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
    pub(super) nodes_visited: u64,
    pub(super) leaves_pruned: u64,
    pub(super) eliminated_branches: u64,
    pub(super) estimated_bytes: u64,
    node_budget: Option<u64>,
    byte_budget: Option<u64>,
    start_time: std::time::Instant,
    last_progress_log: std::time::Instant,
    progress_interval: std::time::Duration,
    emit_progress: bool,
    sieve_cache: HashMap<(u64, u32), CachedSieveEntry>,
    #[cfg(test)]
    sieve_cache_hits: u64,
}

impl<'a> ProofTreeBuildCtx<'a> {
    pub(in crate::dfs_tree) fn new(
        shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
        emit_progress: bool,
    ) -> Self {
        Self::with_budgets(shutdown_flag, emit_progress, None, None)
    }

    pub(in crate::dfs_tree) fn with_budgets(
        shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
        emit_progress: bool,
        node_budget: Option<u64>,
        byte_budget: Option<u64>,
    ) -> Self {
        let now = std::time::Instant::now();
        Self {
            shutdown_flag,
            nodes_visited: 0,
            leaves_pruned: 0,
            eliminated_branches: 0,
            estimated_bytes: 0,
            node_budget,
            byte_budget,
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
    pub(in crate::dfs_tree) fn sieve_cache_len(&self) -> usize {
        self.sieve_cache.len()
    }

    #[cfg(test)]
    pub(in crate::dfs_tree) fn sieve_cache_hits(&self) -> u64 {
        self.sieve_cache_hits
    }

    #[cfg(test)]
    pub(in crate::dfs_tree) fn eliminated_branches(&self) -> u64 {
        self.eliminated_branches
    }

    #[inline]
    pub(super) fn check_cancelled(&self) -> Result<(), ProofTreeError> {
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
    pub(super) fn tick(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        if self.emit_progress {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    pub(super) fn record_visit(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        self.nodes_visited = self.nodes_visited.saturating_add(1);
        self.estimated_bytes = self
            .estimated_bytes
            .saturating_add(ESTIMATED_BYTES_PER_NODE);
        if let Some(max_nodes) = self.node_budget {
            if max_nodes > 0 && self.nodes_visited > max_nodes {
                return Err(ProofTreeError::ShardBudgetExceeded {
                    nodes_visited: self.nodes_visited,
                    estimated_bytes: self.estimated_bytes,
                });
            }
        }
        if let Some(max_bytes) = self.byte_budget {
            if max_bytes > 0 && self.estimated_bytes > max_bytes {
                return Err(ProofTreeError::ShardBudgetExceeded {
                    nodes_visited: self.nodes_visited,
                    estimated_bytes: self.estimated_bytes,
                });
            }
        }
        if self.emit_progress && (self.nodes_visited & 0x3FF) == 0 {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    pub(super) fn record_leaf(&mut self) {
        self.leaves_pruned = self.leaves_pruned.saturating_add(1);
    }

    #[inline]
    pub(in crate::dfs_tree) fn record_eliminated_branches(&mut self, count: u64) {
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
pub(in crate::dfs_tree) fn count_leaf_eliminated_branches(
    state: &CertBranchState,
    bound: Uint,
    reason: &CertLeafReason,
) -> u64 {
    match reason {
        CertLeafReason::SinglePrimeQuadratic => {
            let m = cert_next_odd(state.min_prime);
            let z_max = cert_uint_isqrt(bound / state.prefix_prod);
            1u64.saturating_add(count_odd_candidates_in_range(m, z_max))
        }
        CertLeafReason::TwoPrimeTerminal { p_max } => {
            let m = cert_next_odd(state.min_prime);
            let z_max = cert_uint_isqrt(bound / state.prefix_prod);
            let mut total = 1u64.saturating_add(count_odd_candidates_in_range(m, z_max));
            let mut p = m;
            while p <= *p_max {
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
        _ => 1,
    }
}

/// Evaluates all sound leaf refutation rules for `state` at `bound`.
/// Returns `Ok(Some(reason))` if the branch closes immediately as a leaf,
/// recording the eliminated-branch count in `ctx`.
pub(super) fn try_close_as_leaf(
    state: &CertBranchState,
    bound: Uint,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<Option<CertLeafReason>, ProofTreeError> {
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
) -> Result<Option<CertLeafReason>, ProofTreeError> {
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
            let q_cert = build_primality_cert_if_needed(q)?;
            return Ok(Some(CertLeafReason::SieveMod8 { p, e, q, q_cert }));
        }
    }

    // 3a. Prefix-sigma coprimality (`gcd(N_L, σ(N_L)) = 1` for QPNs):
    //     if any assigned prime `p` in `exact_vals` divides `sigma_prefix`, refute immediately.
    for &(p, _) in &state.exact_vals {
        if p > 1 && state.sigma_prefix % Uint::from_u64(p) == Uint::zero() {
            return Ok(Some(CertLeafReason::PrefixSigmaCoprime { d: p }));
        }
    }

    // 3b. Partition-aware Euler ceiling (`qpn_totient_bound*`), mirroring
    //     `BranchCtx.eulerCeilingRat` in `UALBF/Certificate/Core.lean`.
    {
        let prime_divides = |q: u64| {
            state.exact_vals.iter().any(|&(p, _)| p == q)
                || state.higher_divs.iter().any(|&(p, _)| p == q)
        };
        let (c_num, c_den) =
            if state.has_excluded(3) && state.has_excluded(5) && state.has_excluded(7) {
                (
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_COPRIME_105_NUM),
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_COPRIME_105_DEN),
                )
            } else if state.has_excluded(3) && prime_divides(19) {
                (
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_COPRIME_3_DIV_19_NUM),
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_COPRIME_3_DIV_19_DEN),
                )
            } else if state.has_excluded(3) && state.has_excluded(5) {
                (
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_NUM),
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_DEN),
                )
            } else if state.has_excluded(3) {
                (
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_NUM),
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_5_COPRIME_3_DEN),
                )
            } else if prime_divides(3) && prime_divides(11) {
                (
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_33_NUM),
                    Uint::from_u64(crate::manifest_constants::EULER_CEILING_DIV_33_DEN),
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

    // 4. Partition-conditioned modular reachability (`touchardMod72` / `touchardMod24` / `mod5Reachability`).
    if div_by_3 {
        let sigma_mod_72 = (state.sigma_prefix % Uint::from_u64(72)).as_u64();
        let mod72_dead = (0u64..72).all(|r| (sigma_mod_72 * r) % 72 != 19);
        if mod72_dead {
            return Ok(Some(CertLeafReason::TouchardMod72 { z_witness: None }));
        }
    } else if state.has_excluded(3) {
        let sigma_mod_24 = (state.sigma_prefix % Uint::from_u64(24)).as_u64();
        let mod24_dead = (0u64..24).all(|r| (sigma_mod_24 * r) % 24 != 3);
        if mod24_dead {
            return Ok(Some(CertLeafReason::TouchardMod72 { z_witness: None }));
        }
    } else {
        let sigma_mod_24 = (state.sigma_prefix % Uint::from_u64(24)).as_u64();
        let touchard_dead = (0u64..24).all(|r| {
            let m = (sigma_mod_24 * r) % 24;
            m != 3 && m != 19
        });
        if touchard_dead {
            return Ok(Some(CertLeafReason::TouchardMod24 { z_witness: None }));
        }
    }

    // 4b. Mod-5 reachability (`qpn_mod_5_eq_1`, `qpn_mod_5_neq`).
    let sigma_mod_5 = (state.sigma_prefix % Uint::from_u64(5)).as_u64();
    if sigma_mod_5 == 0 {
        return Ok(Some(CertLeafReason::Mod5Reachability { z_witness: None }));
    }

    // 4c. ℤ/4ℤ mod-16 conservation (`qpn_mod16_conservation`, `qpn_mod_16_eq_3`):
    //     when `sigma_prefix % 16 != 3` and either no unassigned odd prime fits or
    //     `sigma_prefix % 4 == 1` with no prime `p ≡ 1 (mod 4)` pending or fitting below `bound`.
    if (state.sigma_prefix % Uint::from_u64(16)).as_u64() != 3 {
        let no_unassigned_fits =
            state.higher_divs.is_empty() && cert_no_odd_prime_fits(state, bound);
        let mod4_eq1_blocked = (state.sigma_prefix % Uint::from_u64(4)).as_u64() == 1
            && state.higher_divs.iter().all(|&(p, _)| p % 4 != 1)
            && cert_no_mod4_eq1_prime_fits(state, bound);
        if no_unassigned_fits || mod4_eq1_blocked {
            return Ok(Some(CertLeafReason::Mod16Conservation { z_witness: None }));
        }
    }

    // 5. Sound asymptotic abundancy tail bound (replaces conditional starvation prunes).
    if let Some(k_max) = cert_find_abundancy_tail_kmax(state, bound) {
        return Ok(Some(CertLeafReason::AbundancyTailBound { k_max }));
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

    // 6. Exact 1-prime and 2-prime terminal refutations (replaces phase4_exact_ray_casting).
    if cert_check_single_prime_quadratic(state, bound) {
        return Ok(Some(CertLeafReason::SinglePrimeQuadratic));
    }
    if let Some(p_max) = cert_check_two_prime_terminal(state, bound, 2000) {
        return Ok(Some(CertLeafReason::TwoPrimeTerminal { p_max }));
    }

    Ok(None)
}
