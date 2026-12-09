//! Shared branching decision classifier and exhaustive certificate search engine.

use super::config::{OmegaCertError, OmegaSearchConfig};
use super::model::{BranchChild, CertBTree, ExpWitness, MultilinearLift, OmegaCert, OmegaEntry};
use super::prime_table::OmegaPrimeTable;
use super::verifier::{
    check_p5_fast, has_prime, is_abundant_nat, is_abundant_with_x2, is_composite, is_small_comp,
    l_den_of, l_num_of, p5_pmin_cap, prepend_entry, prime_window_products, u_den_of, u_num_of,
    update_entry,
};
use super::EXACT_IS_COMPOSITE_MAX;
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive};
use std::sync::atomic::{AtomicBool, Ordering};

/// Planned exponent split on an unfixed entry in `es`.
#[derive(Clone, Debug)]
pub(crate) struct SplitPlan {
    pub idx: usize,
    pub e_next: u32,
    pub wits: Vec<(u32, ExpWitness)>,
    pub es_eq: Vec<OmegaEntry>,
    pub es_ge: Vec<OmegaEntry>,
}

/// Prepared candidate prime child for a `BranchNext` node.
#[derive(Clone, Debug)]
pub(crate) struct BranchCandidate {
    pub p: u64,
    pub e_init: u32,
    pub wits: Vec<(u32, ExpWitness)>,
    pub child_es: Vec<OmegaEntry>,
}

/// Lower and upper abundancy fractions for the current search state.
#[derive(Clone, Debug)]
pub(crate) struct AbundancyBounds {
    pub l_num: BigUint,
    pub l_den: BigUint,
    pub u_num: BigUint,
    pub u_den: BigUint,
}

/// Unified branching decision shared by exhaustive search (`build_omega_cert_inner`)
/// and skeleton construction (`build_skeleton`).
#[derive(Clone, Debug)]
pub(crate) enum BranchDecision {
    Abundant,
    MultilinearResolve {
        lifts: Vec<MultilinearLift>,
    },
    Deficient {
        qs: Vec<u64>,
        t: u64,
    },
    Split(SplitPlan),
    BranchNext {
        t: u64,
        tail_qs: Vec<u64>,
        candidates: Vec<BranchCandidate>,
    },
    TerminalRem1(AbundancyBounds),
    SweepRem2(AbundancyBounds),
    NoSplitAvailable,
}

#[derive(Clone, Copy)]
struct SearchCtx<'a> {
    cfg: &'a OmegaSearchConfig,
    table: &'a OmegaPrimeTable,
    shutdown_flag: Option<&'a AtomicBool>,
}

/// Chooses the unfixed entry in `es` whose fixing reduces the upper-to-lower abundancy gap the most.
fn choose_split_idx(es: &[OmegaEntry]) -> Option<usize> {
    let mut best_idx = None;
    let mut best_log_gap: f64 = f64::NEG_INFINITY;
    for (idx, x) in es.iter().enumerate() {
        if x.fixed {
            continue;
        }
        // Gap between Euler factor p/(p-1) and lower bound sigma(p^e)/p^e is ~ 1 / ((p-1) * p^e).
        let p_f = x.p as f64;
        let log_gap = -((p_f - 1.0).ln() + (x.e as f64) * p_f.ln());
        if log_gap > best_log_gap {
            best_log_gap = log_gap;
            best_idx = Some(idx);
        }
    }
    best_idx
}

pub(crate) fn plan_split_best_entry(
    es: &[OmegaEntry],
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
) -> Option<SplitPlan> {
    let idx = choose_split_idx(es)?;
    let x = &es[idx];
    let (e_next, wits) = table.find_min_valid_exp(es, x.p, x.e + 2, cfg.max_exp);
    let es_eq = update_entry(es, idx, x.e, true);
    let es_ge = update_entry(es, idx, e_next, false);
    Some(SplitPlan {
        idx,
        e_next,
        wits,
        es_eq,
        es_ge,
    })
}

fn try_multilinear_resolve(
    es: &[OmegaEntry],
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
) -> Option<Vec<MultilinearLift>> {
    let mut lifts = Vec::new();
    let mut cur_es = es.to_vec();
    for idx in 0..cur_es.len() {
        if cur_es[idx].fixed {
            continue;
        }
        let p = cur_es[idx].p;
        let start_e = cur_es[idx].e;
        let (e_next, wits) = table.find_min_valid_exp(&cur_es, p, start_e, cfg.max_exp);
        if e_next > start_e {
            lifts.push((idx, e_next, wits));
            cur_es = update_entry(&cur_es, idx, e_next, false);
        }
    }
    if !lifts.is_empty() {
        let ln_next = l_num_of(&cur_es);
        let ld_next = l_den_of(&cur_es);
        if is_abundant_nat(&ln_next, &ld_next, &ld_next) {
            return Some(lifts);
        }
    }
    None
}

/// Binary searches for the smallest `lo > last_p` such that
/// `lo - 1 <= last_p || is_abundant_nat(l_num * ((lo-1)^2 + (lo-1) + 1), l_den * (lo-1)^2, p_min)`.
fn compute_abundant_lo(
    l_num: &BigUint,
    l_den: &BigUint,
    p_min: &BigUint,
    last_p: u64,
    hi_cap: u64,
) -> u64 {
    let is_ab_at = |x: u64| is_abundant_with_x2(l_num, l_den, p_min, x);
    let start = last_p + 1;
    if !is_ab_at(start) {
        return start;
    }
    let mut lo = start;
    let mut hi = hi_cap.max(start);
    if is_ab_at(hi) {
        return hi + 1;
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if is_ab_at(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Computes the smallest `hi >= 2` such that `un * (hi + 1)^2 <= 2 * ud * hi^2`.
fn compute_p5_hi(un: &BigUint, ud: &BigUint) -> Option<u64> {
    let two_ud = ud << 1usize;
    if un >= &two_ud {
        return None;
    }
    let check = |h: u64| -> bool {
        let hb = BigUint::from(h);
        let h1 = &hb + BigUint::one();
        un * &h1 * &h1 <= &two_ud * &hb * &hb
    };
    let mut hi: u64 = 2;
    while !check(hi) {
        hi = hi.checked_mul(2)?;
        if hi > 1_000_000_000 {
            return None;
        }
    }
    let mut lo = hi / 2;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if check(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// Finds the smallest prime threshold `T > last_p` such that taking the `rem` smallest primes `>= T`
/// satisfies the `Deficient` inequality.
fn find_deficient_tail_threshold(
    table: &OmegaPrimeTable,
    u_num: &BigUint,
    u_den: &BigUint,
    last_p: u64,
    rem: usize,
    max_primes: usize,
) -> Option<(u64, Vec<u64>)> {
    let two_ud = u_den << 1usize;
    if u_num >= &two_ud || rem == 0 {
        return None;
    }
    let primes = table.first_k_primes_gt(last_p, max_primes + rem + 1);
    for i in 0..=max_primes {
        let window = &primes[i..i + rem];
        let (prod_q, prod_qm1) = prime_window_products(window);
        if u_num * prod_q <= &two_ud * prod_qm1 {
            return Some((window[0], window.to_vec()));
        }
    }
    None
}

fn build_branch_candidates(
    es: &[OmegaEntry],
    primes: Vec<u64>,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
) -> Vec<BranchCandidate> {
    primes
        .into_iter()
        .map(|p| {
            let (e_init, wits) = table.find_min_valid_exp(es, p, 2, cfg.max_exp);
            let child_es = prepend_entry(es, p, e_init);
            BranchCandidate {
                p,
                e_init,
                wits,
                child_es,
            }
        })
        .collect()
}

fn classify_general_branch(
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    u_num: &BigUint,
    u_den: &BigUint,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
) -> BranchDecision {
    if let Some((t, tail_qs)) =
        find_deficient_tail_threshold(table, u_num, u_den, last_p, rem, cfg.max_branch_primes)
    {
        let primes = table.primes_in_open(last_p, t);
        if !primes.is_empty() {
            let candidates = build_branch_candidates(es, primes, cfg, table);
            return BranchDecision::BranchNext {
                t,
                tail_qs,
                candidates,
            };
        }
    }
    match plan_split_best_entry(es, cfg, table) {
        Some(plan) => BranchDecision::Split(plan),
        None => BranchDecision::NoSplitAvailable,
    }
}

/// Shared branching step classifier used by both `build_omega_cert_inner` (`allow_special_rem = true`)
/// and `build_skeleton` (`allow_special_rem = false`).
pub(crate) fn classify_branch_step(
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    allow_special_rem: bool,
) -> BranchDecision {
    let l_num = l_num_of(es);
    let l_den = l_den_of(es);
    if is_abundant_nat(&l_num, &l_den, &l_den) {
        return BranchDecision::Abundant;
    }

    if allow_special_rem {
        if let Some(lifts) = try_multilinear_resolve(es, cfg, table) {
            return BranchDecision::MultilinearResolve { lifts };
        }
    }

    let u_num = u_num_of(es);
    let u_den = u_den_of(es);
    let two_ud = &u_den << 1usize;

    if rem == 0 {
        if u_num <= two_ud {
            return BranchDecision::Deficient {
                qs: Vec::new(),
                t: last_p + 1,
            };
        }
    } else {
        let qs = table.first_k_primes_gt(last_p, rem);
        let (prod_q, prod_qm1) = prime_window_products(&qs);
        if &u_num * prod_q <= &two_ud * prod_qm1 {
            let t = qs[rem - 1] + 1;
            return BranchDecision::Deficient { qs, t };
        }
    }

    if u_num >= two_ud {
        return match plan_split_best_entry(es, cfg, table) {
            Some(plan) => BranchDecision::Split(plan),
            None => BranchDecision::NoSplitAvailable,
        };
    }

    if allow_special_rem && rem == 1 {
        return BranchDecision::TerminalRem1(AbundancyBounds {
            l_num,
            l_den,
            u_num,
            u_den,
        });
    }

    if allow_special_rem && rem == 2 && last_p >= 6 {
        return BranchDecision::SweepRem2(AbundancyBounds {
            l_num,
            l_den,
            u_num,
            u_den,
        });
    }

    classify_general_branch(es, last_p, rem, &u_num, &u_den, cfg, table)
}

/// Exhaustively constructs a verified `OmegaCert` refuting all quasiperfect numbers
/// matching `(es, last_p, rem)`.
pub fn build_omega_cert(
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    shutdown_flag: Option<&AtomicBool>,
) -> Result<OmegaCert, OmegaCertError> {
    let ctx = SearchCtx {
        cfg,
        table,
        shutdown_flag,
    };
    build_omega_cert_inner(es, last_p, rem, 0, ctx)
}

fn solve_split_plan(
    plan: SplitPlan,
    last_p: u64,
    rem: usize,
    depth: usize,
    ctx: SearchCtx<'_>,
) -> Result<OmegaCert, OmegaCertError> {
    let c_eq = build_omega_cert_inner(&plan.es_eq, last_p, rem, depth + 1, ctx)?;
    let c_ge = build_omega_cert_inner(&plan.es_ge, last_p, rem, depth + 1, ctx)?;
    Ok(OmegaCert::SplitExp {
        idx: plan.idx,
        e_next: plan.e_next,
        wits: plan.wits,
        c_eq: Box::new(c_eq),
        c_ge: Box::new(c_ge),
    })
}

fn solve_branch_next(
    t: u64,
    tail_qs: Vec<u64>,
    candidates: Vec<BranchCandidate>,
    rem: usize,
    depth: usize,
    ctx: SearchCtx<'_>,
) -> Result<OmegaCert, OmegaCertError> {
    let mut ps = Vec::with_capacity(candidates.len());
    for cand in candidates {
        let child = build_omega_cert_inner(&cand.child_es, cand.p, rem - 1, depth + 1, ctx)?;
        ps.push(BranchChild {
            p: cand.p,
            e_init: cand.e_init,
            wits: cand.wits,
            child,
        });
    }
    let tail_t = tail_qs[rem - 1] + 1;
    let c_tail = OmegaCert::Deficient {
        qs: tail_qs,
        t: tail_t,
    };
    Ok(OmegaCert::BranchNext {
        ps,
        t,
        c_tail: Box::new(c_tail),
    })
}

fn solve_terminal_rem1(
    es: &[OmegaEntry],
    last_p: u64,
    depth: usize,
    bounds: &AbundancyBounds,
    ctx: SearchCtx<'_>,
) -> Result<OmegaCert, OmegaCertError> {
    let two_ud = &bounds.u_den << 1usize;
    let gap = &two_ud - &bounds.u_num;
    let hi_big = bounds.u_num.div_ceil(&gap);
    if let Some(hi) = hi_big.to_u64() {
        let lo = compute_abundant_lo(&bounds.l_num, &bounds.l_den, &bounds.l_den, last_p, hi);
        if hi < lo {
            if hi <= last_p || is_abundant_with_x2(&bounds.l_num, &bounds.l_den, &bounds.l_den, hi)
            {
                return Ok(OmegaCert::LastPrimeRange {
                    lo,
                    hi,
                    wits: Vec::new(),
                });
            }
        } else if hi - lo <= ctx.cfg.max_last_prime_span {
            let mut wits = Vec::new();
            let mut all_ok = true;
            for x in lo..=hi {
                if is_small_comp(x) || is_composite(x) {
                    continue;
                }
                if let Some(w) = ctx.table.find_p6_witness(
                    es,
                    &bounds.l_num,
                    &bounds.l_den,
                    &bounds.u_num,
                    &bounds.u_den,
                    x,
                ) {
                    wits.push((x, w));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                return Ok(OmegaCert::LastPrimeRange { lo, hi, wits });
            }
        }
    }

    if let Some(plan) = plan_split_best_entry(es, ctx.cfg, ctx.table) {
        return solve_split_plan(plan, last_p, 1, depth, ctx);
    }

    if let Some(hi) = hi_big.to_u64() {
        let t = hi + 1;
        let primes = ctx.table.primes_in_open(last_p, t);
        let candidates = build_branch_candidates(es, primes, ctx.cfg, ctx.table);
        let q_tail = ctx.table.next_prime_gt(t - 1);
        return solve_branch_next(t, vec![q_tail], candidates, 1, depth, ctx);
    }

    Err(OmegaCertError::SearchExhausted(format!(
        "rem=1 failed with all entries fixed at last_p={}",
        last_p
    )))
}

fn try_solve_p5_sweep(
    es: &[OmegaEntry],
    last_p: u64,
    depth: usize,
    bounds: &AbundancyBounds,
    ctx: SearchCtx<'_>,
) -> Result<Option<OmegaCert>, OmegaCertError> {
    let scale = BigUint::from(1_000_000_000_000u64);
    let ln_approx = (&bounds.l_num * &scale) / &bounds.l_den;
    let ld_approx = scale.clone();
    let (un_approx, ud_approx) = if bounds.u_den <= scale {
        (bounds.u_num.clone(), bounds.u_den.clone())
    } else {
        ((&bounds.u_num * &scale).div_ceil(&bounds.u_den), scale)
    };
    let Some(hi) = compute_p5_hi(&un_approx, &ud_approx) else {
        return Ok(None);
    };
    if hi > EXACT_IS_COMPOSITE_MAX {
        return Ok(None);
    }
    let lo = compute_abundant_lo(&ln_approx, &ld_approx, &bounds.l_den, last_p, hi).max(7);
    if lo > hi || hi - lo > ctx.cfg.max_p5_sweep_span {
        return Ok(None);
    }
    let base0 = 30 * (lo / 30);
    let mut wheel_depth = 0u32;
    while base0 + 30 * (1u64 << wheel_depth) <= hi {
        wheel_depth += 1;
    }
    let p_min = p5_pmin_cap(&bounds.l_den);
    let div3 = has_prime(3, es);
    let wheel_offsets = [1u64, 7, 11, 13, 17, 19, 23, 29];
    let blocks = 1u64 << wheel_depth;
    let mut exc_items = Vec::new();
    for b in 0..blocks {
        let base = base0 + 30 * b;
        if base > hi {
            break;
        }
        for &off in &wheel_offsets {
            let x = base + off;
            if x < lo || x > hi {
                continue;
            }
            if check_p5_fast(
                div3, &ln_approx, &ld_approx, &un_approx, &ud_approx, &p_min, x,
            ) {
                continue;
            }
            let (e_init, wits) = ctx.table.find_min_valid_exp(es, x, 2, ctx.cfg.max_exp);
            let child_es = prepend_entry(es, x, e_init);
            let child = build_omega_cert_inner(&child_es, x, 1, depth + 1, ctx)?;
            exc_items.push((x, (e_init, wits, child)));
        }
    }
    Ok(Some(OmegaCert::P5Sweep {
        ln: ln_approx.to_string(),
        ld: ld_approx.to_string(),
        un: un_approx.to_string(),
        ud: ud_approx.to_string(),
        lo,
        hi,
        depth: wheel_depth,
        exceptions: Box::new(CertBTree::from_sorted_slice(exc_items)),
    }))
}

fn dispatch_general_decision(
    decision: BranchDecision,
    last_p: u64,
    rem: usize,
    depth: usize,
    ctx: SearchCtx<'_>,
) -> Result<OmegaCert, OmegaCertError> {
    match decision {
        BranchDecision::Split(plan) => solve_split_plan(plan, last_p, rem, depth, ctx),
        BranchDecision::BranchNext {
            t,
            tail_qs,
            candidates,
        } => solve_branch_next(t, tail_qs, candidates, rem, depth, ctx),
        _ => Err(OmegaCertError::SearchExhausted(format!(
            "no unfixed entry available to split at last_p={}, rem={}",
            last_p, rem
        ))),
    }
}

fn build_omega_cert_inner(
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    depth: usize,
    ctx: SearchCtx<'_>,
) -> Result<OmegaCert, OmegaCertError> {
    if depth > 48 {
        return Err(OmegaCertError::SearchExhausted(format!(
            "max recursion depth exceeded at depth={}, last_p={}, rem={}, es={:?}",
            depth,
            last_p,
            rem,
            es.iter().map(|x| (x.p, x.e, x.fixed)).collect::<Vec<_>>()
        )));
    }
    if ctx.shutdown_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
        return Err(OmegaCertError::Interrupted);
    }

    match classify_branch_step(es, last_p, rem, ctx.cfg, ctx.table, true) {
        BranchDecision::Abundant => Ok(OmegaCert::Abundant),
        BranchDecision::MultilinearResolve { lifts } => Ok(OmegaCert::MultilinearResolve { lifts }),
        BranchDecision::Deficient { qs, t } => Ok(OmegaCert::Deficient { qs, t }),
        BranchDecision::TerminalRem1(bounds) => {
            solve_terminal_rem1(es, last_p, depth, &bounds, ctx)
        }
        BranchDecision::SweepRem2(bounds) => {
            if let Some(cert) = try_solve_p5_sweep(es, last_p, depth, &bounds, ctx)? {
                return Ok(cert);
            }
            let general = classify_general_branch(
                es,
                last_p,
                rem,
                &bounds.u_num,
                &bounds.u_den,
                ctx.cfg,
                ctx.table,
            );
            dispatch_general_decision(general, last_p, rem, depth, ctx)
        }
        other => dispatch_general_decision(other, last_p, rem, depth, ctx),
    }
}
