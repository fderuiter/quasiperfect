use crate::math_utils::{SigmaCache, TrialSieve};
use crate::trace::{PruneReason, TraceEvent};
use crate::types::UintExt;
use crate::types::{PrimePower, Uint};
use crossbeam_channel::Sender;
use primal::Sieve;
use rayon::prelude::*;
use smallvec::SmallVec;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
#[cfg(test)]
use std::sync::Mutex;

const TELEMETRY_UNINITIALIZED: u64 = u64::MAX;
static LAST_TELEMETRY: AtomicU64 = AtomicU64::new(TELEMETRY_UNINITIALIZED);
static TELEMETRY_EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

fn telemetry_now_ms() -> u64 {
    TELEMETRY_EPOCH
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_millis() as u64
}

pub(crate) fn should_emit_sieve_telemetry_with<F>(
    current_count: usize,
    last_telemetry: &AtomicU64,
    interval_ms: u64,
    now_ms_fn: F,
) -> bool
where
    F: FnOnce() -> u64,
{
    if !current_count.is_multiple_of(128) {
        return false;
    }
    let now_ms = now_ms_fn();
    let last = last_telemetry.load(Ordering::Relaxed);
    let elapsed_ok = last == TELEMETRY_UNINITIALIZED || now_ms.saturating_sub(last) >= interval_ms;
    elapsed_ok
        && last_telemetry
            .compare_exchange(last, now_ms, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
}

fn merge_sigma_cache(dst: &mut SigmaCache, mut src: SigmaCache) {
    if dst.len() < src.len() {
        std::mem::swap(dst, &mut src);
    }
    dst.extend(src);
}

pub(crate) fn write_components_telemetry<'a, W: std::io::Write>(
    writer: &mut W,
    components: impl IntoIterator<Item = &'a PrimePower>,
) -> std::io::Result<()> {
    for comp in components {
        write!(
            writer,
            "DATA|COMP|{}|{}|{:.6}|",
            comp.p, comp.two_e, comp.abundance_fp
        )?;
        for (idx, factor) in comp.sigma_factors.iter().enumerate() {
            if idx > 0 {
                writer.write_all(b",")?;
            }
            write!(writer, "{}", factor)?;
        }
        writer.write_all(b"\n")?;
    }
    writer.flush()
}

pub(crate) fn maybe_export_components_to<'a, W: std::io::Write>(
    enabled: bool,
    writer: &mut W,
    components: impl IntoIterator<Item = &'a PrimePower>,
) -> std::io::Result<()> {
    if !enabled {
        return Ok(());
    }
    write_components_telemetry(writer, components)
}

fn maybe_export_components_stdout<'a>(
    enabled: bool,
    components: impl IntoIterator<Item = &'a PrimePower>,
) {
    if !enabled {
        return;
    }
    let stdout = std::io::stdout();
    let mut writer = std::io::BufWriter::new(stdout.lock());
    let _ = maybe_export_components_to(true, &mut writer, components);
}

/// Phase 1 sieve result: valid components + prebuilt sigma cache.
pub struct SieveResult {
    pub components: Vec<PrimePower>,
    pub sigma_cache: SigmaCache,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub pruned: usize,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub ecm_fallback: usize,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub trial_only: usize,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub execution_time_ms: u128,
}

/// Helper to safely compute the 1D index inside our stage2 bitset.
/// Prevents overflow during index calculations for high range searches.
fn get_sieve_index(p_mod_8: usize, max_e: u32, e: u32) -> Option<usize> {
    let term1 = p_mod_8.checked_mul((max_e as usize).checked_add(1)?)?;
    let idx = term1.checked_add(e as usize)?;
    Some(idx)
}

/// Safely checks the status of the sieve bit inside `stage2_bitset` with proper bounds validation.
/// Returns `Some(true)` if the bit is 1, `Some(false)` if the bit is 0, or `None` if out of bounds or overflowed.
fn check_sieve_bit(stage2_bitset: &[u64], p_mod_8: usize, max_e: u32, e: u32) -> Option<bool> {
    let idx = get_sieve_index(p_mod_8, max_e, e)?;
    let block = idx.checked_div(64)?;
    let bit = idx.checked_rem(64)?;
    if block < stage2_bitset.len() {
        Some((stage2_bitset[block] & (1u64 << bit)) != 0)
    } else {
        None
    }
}

/// Safely computes the asymptotic abundance ratio (scaled by 2^64) for prime p:
/// ceil(p * 2^64 / (p - 1)) = 2^64 + ceil(2^64 / (p - 1)).
/// Uses algebraic decomposition to prevent u128 multiplication overflow when p >= 2^64.
pub(crate) fn compute_asymptotic_abundance(p_u128: u128) -> u128 {
    if p_u128 > 1 {
        let den = p_u128 - 1;
        let base = 1u128 << 64;
        let mut val = base + (base / den);
        if !base.is_multiple_of(den) {
            val += 1;
        }
        val
    } else {
        0
    }
}

/// Derives the maximum half-exponent `e` dynamically for a prime `p` such that `p^(2e) <= target_bound`.
/// Returns 0 if `p < 2` or `p^2 > target_bound`.
pub fn max_exponent_for_prime(p: u64, target_bound: Uint) -> u32 {
    if p < 2 {
        return 0;
    }
    let p_u = Uint::from_u64(p);
    let Some(p_sq) = p_u.checked_mul(p_u) else {
        return 0;
    };
    if p_sq > target_bound {
        return 0;
    }
    let mut cur = Uint::one();
    let mut e = 0u32;
    while let Some(next) = cur.checked_mul(p_sq) {
        if next > target_bound {
            break;
        }
        cur = next;
        e += 1;
    }
    e
}

/// Computes the effective prefix-table prime limit required to cover all odd primes `p`
/// with `p^2 <= min(prefix_stop_threshold, target_bound)` so every single prime power above
/// the table already exceeds `prefix_stop_threshold` (or `target_bound`), keeping memory bounded.
/// When `configured_limit > 0`, that explicit limit is used.
pub fn compute_effective_sieve_limit(
    configured_limit: usize,
    prefix_stop_threshold: Uint,
    target_bound: Uint,
) -> usize {
    if configured_limit > 0 {
        return configured_limit;
    }
    let effective_bound = if prefix_stop_threshold > Uint::zero() {
        prefix_stop_threshold.min(target_bound)
    } else {
        target_bound
    };
    let root = crate::raycast::isqrt_uint(effective_bound);
    root.try_as_usize().unwrap_or(usize::MAX).max(3)
}

fn build_stage2_bitset(global_max_e: u32) -> std::sync::Arc<Vec<u64>> {
    let max_index = 8 * (global_max_e as usize + 1);
    let num_blocks_stage2 = (max_index / 64) + 1;
    let mut stage2_bitset = vec![0u64; num_blocks_stage2];
    for p_mod_8 in 0..8 {
        for e in 1..=global_max_e {
            if !crate::obstruction::check_mod_8_native(p_mod_8 as u64, 2 * e) {
                if let Some(index) = get_sieve_index(p_mod_8 as usize, global_max_e, e) {
                    if index / 64 < stage2_bitset.len() {
                        stage2_bitset[index / 64] |= 1 << (index % 64);
                    }
                }
            }
        }
    }
    std::sync::Arc::new(stage2_bitset)
}

fn compute_val_and_sigma(p_bu: Uint, two_e: u32) -> (Uint, Uint, bool) {
    let val_opt = p_bu.checked_pow(two_e);
    let is_overflow = val_opt.is_none();
    let val = val_opt.unwrap_or(Uint::MAX);

    let mut sum: Uint = Uint::one();
    let mut p_pow: Uint = Uint::one();
    let mut manual_overflowed = false;

    if !is_overflow {
        for _ in 0..two_e {
            if let Some(next_pow) = p_pow.checked_mul(p_bu) {
                p_pow = next_pow;
            } else {
                manual_overflowed = true;
                break;
            }
            if let Some(next_sum) = sum.checked_add(p_pow) {
                sum = next_sum;
            } else {
                manual_overflowed = true;
                break;
            }
        }
    } else {
        manual_overflowed = true;
    }

    if is_overflow || manual_overflowed {
        (Uint::MAX, Uint::MAX, true)
    } else {
        (val, sum, false)
    }
}

fn compute_abundance_fp(p: u64, val: Uint, sigma: Uint) -> u128 {
    if val == Uint::MAX || sigma == Uint::MAX {
        compute_asymptotic_abundance(p as u128)
    } else {
        let shifted = sigma << 64;
        let div_res: Uint = shifted / val;
        let mut ab = div_res.as_u128();
        if shifted % val != Uint::zero() {
            ab += 1;
        }
        ab
    }
}

fn emit_static_rejection_trace(
    trace_tx: Option<&Sender<TraceEvent>>,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
    p: u64,
    two_e: u32,
    rejection: crate::obstruction::StaticRejectionReason,
) {
    if let Some(tx) = trace_tx {
        let step_idx = step_counter.fetch_add(1, Ordering::Relaxed);
        let mut factors = SmallVec::new();
        factors.push(p);
        factors.push(two_e as u64);
        let event = TraceEvent {
            work_unit_id: 0,
            step_index: step_idx,
            partition: Some(partition),
            factors,
            n_l: Uint::from_u64(p),
            s_l: Uint::from_u32(two_e),
            reason: PruneReason::StaticComponentObstruction {
                rule: rejection.rule_name(),
            },
            verification_status: rejection.lean_theorem_tag(),
        };
        let _ = crate::trace::send_trace_event(tx, event);
    }
}

enum FactorScreenOutcome {
    Overflow,
    Mod8Rejected,
    TrialOnly {
        factors: Vec<Uint>,
    },
    EcmFallback {
        factors: Vec<Uint>,
        needs_rho: Vec<Uint>,
    },
}

fn screen_component_cofactors(
    p: u64,
    two_e: u32,
    sigma_overflowed: bool,
    trial: &TrialSieve,
) -> FactorScreenOutcome {
    if sigma_overflowed {
        log_overflow(Uint::from_u64(p), two_e);
        return FactorScreenOutcome::Overflow;
    }

    let factor_result = crate::math_utils::factor_sigma_cyclotomic_with_sieve(p, two_e, trial);
    let factors = factor_result.factors();

    let filter = crate::obstruction::Mod8Obstruction;
    use crate::obstruction::Obstruction;

    for &q in factors {
        if filter.check_prime_factor(&q) {
            return FactorScreenOutcome::Mod8Rejected;
        }
    }

    let mut needs_rho = vec![];
    match factor_result {
        crate::math_utils::FactorizationResult::Complete(_) => FactorScreenOutcome::TrialOnly {
            factors: factors.to_vec(),
        },
        crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
            needs_rho.push(remaining);
            FactorScreenOutcome::EcmFallback {
                factors: factors.to_vec(),
                needs_rho,
            }
        }
        crate::math_utils::FactorizationResult::Failure(u) => {
            needs_rho.push(u);
            FactorScreenOutcome::EcmFallback {
                factors: factors.to_vec(),
                needs_rho,
            }
        }
    }
}

#[cfg(test)]
#[derive(Default)]
pub(crate) struct Phase1WorkMetrics {
    pub trial_sieve_builds: AtomicUsize,
    pub factored_candidates: Mutex<HashMap<(u64, u32), usize>>,
}

#[cfg_attr(not(test), allow(dead_code))]
pub fn phase1_global_annihilation_sieve(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    partition: crate::obstruction::Mod3Partition,
) -> SieveResult {
    phase1_global_annihilation_sieve_with_trace(limit, max_e, target_bound, partition, None, None)
}

#[cfg_attr(not(test), allow(dead_code))]
pub fn phase1_global_annihilation_sieve_with_trace(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    partition: crate::obstruction::Mod3Partition,
    trace_tx: Option<&Sender<TraceEvent>>,
    reporter: Option<&Sender<crate::events::SearchEvent>>,
) -> SieveResult {
    if let Some(r) = reporter {
        crate::events::send_event(
            r,
            crate::events::SearchEvent::Phase {
                phase: 1,
                name: format!("Legendre-Cattaneo Sieve ({})", partition.as_str()),
            },
        );
    }
    let phase1_start = std::time::Instant::now();
    let effective_limit = if limit == 0 {
        compute_effective_sieve_limit(0, Uint::zero(), target_bound)
    } else {
        limit
    };
    let global_max_e = if max_e == 0 {
        max_exponent_for_prime(3, target_bound)
    } else {
        max_e.min(max_exponent_for_prime(3, target_bound))
    };

    let sieve = Sieve::new(effective_limit);
    let pruned = AtomicUsize::new(0);
    let ecm_calls = AtomicUsize::new(0);
    let trial_only = AtomicUsize::new(0);
    let step_counter = AtomicU64::new(0);

    let total_primes = sieve.prime_pi(effective_limit);
    let count = AtomicUsize::new(0);

    let num_blocks = (effective_limit / 64) + 1;
    let mut stage1_bitset = vec![0u64; num_blocks];
    let min_prime = match partition {
        crate::obstruction::Mod3Partition::DivisibleBy3 => 3,
        crate::obstruction::Mod3Partition::CoprimeTo3 => 5,
    };

    for p in sieve.primes_from(min_prime) {
        let prime_max_e = if max_e == 0 {
            max_exponent_for_prime(p as u64, target_bound)
        } else {
            max_e.min(max_exponent_for_prime(p as u64, target_bound))
        };
        if prime_max_e == 0 {
            continue;
        }
        let mut any_valid = false;
        for e in 1..=prime_max_e {
            let two_e = 2 * e;
            if crate::obstruction::is_component_statically_rejected(p as u64, two_e, partition) {
                continue;
            }

            any_valid = true;
            break;
        }
        if any_valid {
            stage1_bitset[p / 64] |= 1 << (p % 64);
        }
    }

    let stage1_bitset = std::sync::Arc::new(stage1_bitset);

    let primes: Vec<usize> = sieve
        .primes_from(min_prime)
        .filter(|&p| (stage1_bitset[p / 64] & (1 << (p % 64))) != 0)
        .collect();

    let stage2_bitset = build_stage2_bitset(global_max_e);

    let trial_limit = crate::policy::get_safe_config().trial_division_limit as u64;
    println!(
        "Sieve|DIAG|Building trial sieve to {} ({} primes total to evaluate, effective_limit={}, global_max_e={})",
        trial_limit, total_primes, effective_limit, global_max_e
    );
    let trial_sieve = TrialSieve::new(trial_limit);
    println!(
        "Sieve|DIAG|Trial sieve ready: {} small primes loaded",
        trial_sieve.small_primes.len()
    );

    let total_factor_ns = AtomicU64::new(0);

    let total_eval_primes = primes.len();
    let max_bound = target_bound;

    let (mut valid_components, sigma_cache): (Vec<PrimePower>, SigmaCache) = primes
        .par_chunks(64)
        .fold(
            || (Vec::new(), HashMap::new()),
            |(mut local_components, mut local_cache), chunk| {
                let mut tasks: Vec<(u64, u32, Uint, Uint, bool)> = Vec::new();

                for &p in chunk {
                    let current_count = count.fetch_add(1, Ordering::Relaxed) + 1;
                    if let Some(r) = reporter {
                        if should_emit_sieve_telemetry_with(
                            current_count,
                            &LAST_TELEMETRY,
                            crate::profile::get_profile().engine_telemetry_interval_ms,
                            telemetry_now_ms,
                        ) {
                            let elapsed = phase1_start.elapsed().as_secs_f64();
                            let rate = if elapsed > 0.0 {
                                current_count as f64 / elapsed
                            } else {
                                0.0
                            };
                            let ecm_n = ecm_calls.load(Ordering::Relaxed);
                            let trial_n = trial_only.load(Ordering::Relaxed);
                            let factor_ms = total_factor_ns.load(Ordering::Relaxed) / 1_000_000;
                            crate::events::send_event(
                                r,
                                crate::events::SearchEvent::SieveProgress {
                                    current_count,
                                    total_primes: total_eval_primes,
                                    prime: p,
                                    rate,
                                    trial_only: trial_n,
                                    ecm_calls: ecm_n,
                                    factor_time_ms: factor_ms,
                                },
                            );
                        }
                    }
                    let p_bu = Uint::from_usize(p);
                    let prime_max_e = if max_e == 0 {
                        max_exponent_for_prime(p as u64, max_bound)
                    } else {
                        max_e.min(max_exponent_for_prime(p as u64, max_bound))
                    };

                    for e in 1..=prime_max_e {
                        // Stage 2 (Mod8) exponent filter in O(1).
                        // In stage2_bitset, a bit value of 0 (Some(false)) means the component is explicitly obstructed (pruned).
                        // Both Some(true) (allowed) and None (index lookup overflow / out of bounds) yield is_pruned = false
                        // for conservative fallback, preserving unverified candidate components for downstream checks.
                        let p_mod_8 = p & 7;
                        let is_pruned = matches!(
                            check_sieve_bit(&stage2_bitset, p_mod_8, global_max_e, e),
                            Some(false)
                        );
                        if is_pruned {
                            pruned.fetch_add(1, Ordering::Relaxed);
                            continue;
                        }

                        let two_e = 2 * e;

                        if let Some(rejection) = crate::obstruction::get_component_static_rejection(
                            p as u64, two_e, partition,
                        ) {
                            pruned.fetch_add(1, Ordering::Relaxed);
                            emit_static_rejection_trace(
                                trace_tx,
                                &step_counter,
                                partition,
                                p as u64,
                                two_e,
                                rejection,
                            );
                            continue;
                        }

                        let (val, sigma, overflowed) = compute_val_and_sigma(p_bu, two_e);

                        if overflowed {
                            local_cache.insert((p_bu, two_e), sigma);
                            tasks.push((p as u64, two_e, val, sigma, true));
                            break;
                        } else {
                            if val > max_bound {
                                break;
                            }
                            if sigma == Uint::zero() {
                                continue;
                            }
                            local_cache.insert((p_bu, two_e), sigma);
                            tasks.push((p as u64, two_e, val, sigma, false));
                        }
                    }
                }

                let t0 = std::time::Instant::now();

                for (p, two_e, val, sigma, sigma_overflowed) in tasks {
                    let (mut pending_factors, needs_rho) = match screen_component_cofactors(
                        p,
                        two_e,
                        sigma_overflowed,
                        &trial_sieve,
                    ) {
                        FactorScreenOutcome::Overflow => (vec![], vec![]),
                        FactorScreenOutcome::Mod8Rejected => {
                            pruned.fetch_add(1, Ordering::Relaxed);
                            continue;
                        }
                        FactorScreenOutcome::TrialOnly { factors } => {
                            trial_only.fetch_add(1, Ordering::Relaxed);
                            (factors, vec![])
                        }
                        FactorScreenOutcome::EcmFallback { factors, needs_rho } => {
                            ecm_calls.fetch_add(1, Ordering::Relaxed);
                            (factors, needs_rho)
                        }
                    };

                    pending_factors.sort_unstable();
                    let abundance_fp = compute_abundance_fp(p, val, sigma);

                    local_components.push(PrimePower {
                        p,
                        two_e,
                        val,
                        sigma,
                        sigma_factors: pending_factors,
                        needs_rho,
                        abundance_fp,
                    });
                }

                total_factor_ns.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);

                (local_components, local_cache)
            },
        )
        .reduce(
            || (Vec::new(), HashMap::new()),
            |(mut acc_components, mut acc_cache), (mut chunk_components, chunk_cache)| {
                acc_components.append(&mut chunk_components);
                merge_sigma_cache(&mut acc_cache, chunk_cache);
                (acc_components, acc_cache)
            },
        );

    let elapsed = phase1_start.elapsed();
    let ecm_n = ecm_calls.load(Ordering::Relaxed);
    let trial_n = trial_only.load(Ordering::Relaxed);
    if let Some(r) = reporter {
        let elapsed_secs = elapsed.as_secs_f64();
        let final_count = count.load(Ordering::Relaxed);
        let rate = if elapsed_secs > 0.0 {
            final_count as f64 / elapsed_secs
        } else {
            0.0
        };
        let factor_ms = total_factor_ns.load(Ordering::Relaxed) / 1_000_000;
        crate::events::send_event(
            r,
            crate::events::SearchEvent::SieveProgress {
                current_count: final_count,
                total_primes: total_eval_primes,
                prime: primes.last().copied().unwrap_or(0),
                rate,
                trial_only: trial_n,
                ecm_calls: ecm_n,
                factor_time_ms: factor_ms,
            },
        );
    }
    println!(
        "Sieve|DIAG|Phase 1 complete in {:.1}s | {} retained, {} pruned | trial={} ecm_fallback={}",
        elapsed.as_secs_f64(),
        valid_components.len(),
        pruned.load(Ordering::Relaxed),
        trial_n,
        ecm_n
    );

    // Sort by abundance ratio descending (small primes first — they have highest σ/val ratios)
    valid_components.sort_by_key(|a| std::cmp::Reverse(a.abundance_fp));
    println!(
        "Retained: {}, Pruned: {}",
        valid_components.len(),
        pruned.load(Ordering::Relaxed)
    );

    // Telemetry Export: Dump valid components when opt-in export is enabled
    maybe_export_components_stdout(
        crate::policy::get_safe_config().export_components,
        &valid_components,
    );

    SieveResult {
        components: valid_components,
        sigma_cache,
        pruned: pruned.into_inner(),
        ecm_fallback: ecm_calls.into_inner(),
        trial_only: trial_only.into_inner(),
        execution_time_ms: elapsed.as_millis(),
    }
}

/// Unified single-pass Phase 1 sieve that produces `(DivisibleBy3, CoprimeTo3)` results while
/// constructing `primal::Sieve`, `stage2_bitset`, and `TrialSieve` once and factoring each
/// surviving `p >= 5` candidate at most once across both partitions.
pub fn phase1_dual_partition_sieve_with_trace(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    trace_tx: Option<&Sender<TraceEvent>>,
    reporter: Option<&Sender<crate::events::SearchEvent>>,
) -> (SieveResult, SieveResult) {
    phase1_dual_partition_sieve_inner(
        limit,
        max_e,
        target_bound,
        trace_tx,
        reporter,
        #[cfg(test)]
        None,
    )
}

pub(crate) fn phase1_dual_partition_sieve_inner(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    trace_tx: Option<&Sender<TraceEvent>>,
    reporter: Option<&Sender<crate::events::SearchEvent>>,
    #[cfg(test)] metrics: Option<&Phase1WorkMetrics>,
) -> (SieveResult, SieveResult) {
    use crate::obstruction::{Mod3Partition, StaticRejectionReason};

    if let Some(r) = reporter {
        crate::events::send_event(
            r,
            crate::events::SearchEvent::Phase {
                phase: 1,
                name: "Legendre-Cattaneo Sieve (divisible_by_3 + coprime_to_3)".to_string(),
            },
        );
    }
    let phase1_start = std::time::Instant::now();
    let effective_limit = if limit == 0 {
        compute_effective_sieve_limit(0, Uint::zero(), target_bound)
    } else {
        limit
    };
    let global_max_e = if max_e == 0 {
        max_exponent_for_prime(3, target_bound)
    } else {
        max_e.min(max_exponent_for_prime(3, target_bound))
    };

    let sieve = Sieve::new(effective_limit);
    let div3_pruned = AtomicUsize::new(0);
    let coprime3_pruned = AtomicUsize::new(0);
    let div3_ecm_calls = AtomicUsize::new(0);
    let coprime3_ecm_calls = AtomicUsize::new(0);
    let div3_trial_only = AtomicUsize::new(0);
    let coprime3_trial_only = AtomicUsize::new(0);
    let step_counter = AtomicU64::new(0);

    let total_primes = sieve.prime_pi(effective_limit);
    let count = AtomicUsize::new(0);

    // Unified Stage 1 filter: track per-partition prime activity so primes rejected for all
    // exponents in DivisibleBy3 do not emit spurious DivisibleBy3 pruned counts or trace events.
    let mut primes: Vec<(usize, bool, bool)> = Vec::new();
    for p in sieve.primes_from(3) {
        let prime_max_e = if max_e == 0 {
            max_exponent_for_prime(p as u64, target_bound)
        } else {
            max_e.min(max_exponent_for_prime(p as u64, target_bound))
        };
        if prime_max_e == 0 {
            continue;
        }
        if p == 3 {
            let mut div3_any = false;
            for e in 1..=prime_max_e {
                if !crate::obstruction::is_component_statically_rejected(
                    3,
                    2 * e,
                    Mod3Partition::DivisibleBy3,
                ) {
                    div3_any = true;
                    break;
                }
            }
            if div3_any {
                primes.push((3, true, false));
            }
        } else {
            let mut div3_any = false;
            let mut coprime3_any = false;
            for e in 1..=prime_max_e {
                let two_e = 2 * e;
                if crate::obstruction::is_component_statically_rejected(
                    p as u64,
                    two_e,
                    Mod3Partition::CoprimeTo3,
                ) {
                    continue;
                }
                coprime3_any = true;
                if !div3_any && !crate::obstruction::check_mod_3_native(p as u64, two_e) {
                    div3_any = true;
                }
                if div3_any && coprime3_any {
                    break;
                }
            }
            if div3_any || coprime3_any {
                primes.push((p, div3_any, coprime3_any));
            }
        }
    }

    let stage2_bitset = build_stage2_bitset(global_max_e);

    let trial_limit = crate::policy::get_safe_config().trial_division_limit as u64;
    println!(
        "Sieve|DIAG|Building trial sieve to {} ({} primes total to evaluate, effective_limit={}, global_max_e={})",
        trial_limit, total_primes, effective_limit, global_max_e
    );
    #[cfg(test)]
    if let Some(m) = metrics {
        m.trial_sieve_builds.fetch_add(1, Ordering::Relaxed);
    }
    let trial_sieve = TrialSieve::new(trial_limit);
    println!(
        "Sieve|DIAG|Trial sieve ready: {} small primes loaded",
        trial_sieve.small_primes.len()
    );

    let total_factor_ns = AtomicU64::new(0);

    let total_eval_primes = primes.len();
    let max_bound = target_bound;

    struct DualTask {
        p: u64,
        two_e: u32,
        val: Uint,
        sigma: Uint,
        sigma_overflowed: bool,
        for_div3: bool,
        for_coprime3: bool,
    }

    #[derive(Default)]
    struct DualPartitionAcc {
        div3_components: Vec<PrimePower>,
        coprime3_components: Vec<PrimePower>,
        div3_sigma_cache: SigmaCache,
        coprime3_sigma_cache: SigmaCache,
    }

    let DualPartitionAcc {
        mut div3_components,
        mut coprime3_components,
        div3_sigma_cache,
        coprime3_sigma_cache,
    } = primes
        .par_chunks(64)
        .fold(DualPartitionAcc::default, |mut acc, chunk| {
            let mut tasks: Vec<DualTask> = Vec::new();

            for &(p, div3_active, coprime3_active) in chunk {
                let current_count = count.fetch_add(1, Ordering::Relaxed) + 1;
                if let Some(r) = reporter {
                    if should_emit_sieve_telemetry_with(
                        current_count,
                        &LAST_TELEMETRY,
                        crate::profile::get_profile().engine_telemetry_interval_ms,
                        telemetry_now_ms,
                    ) {
                        let elapsed = phase1_start.elapsed().as_secs_f64();
                        let rate = if elapsed > 0.0 {
                            current_count as f64 / elapsed
                        } else {
                            0.0
                        };
                        let ecm_n = div3_ecm_calls.load(Ordering::Relaxed)
                            + coprime3_ecm_calls.load(Ordering::Relaxed);
                        let trial_n = div3_trial_only.load(Ordering::Relaxed)
                            + coprime3_trial_only.load(Ordering::Relaxed);
                        let factor_ms = total_factor_ns.load(Ordering::Relaxed) / 1_000_000;
                        crate::events::send_event(
                            r,
                            crate::events::SearchEvent::SieveProgress {
                                current_count,
                                total_primes: total_eval_primes,
                                prime: p,
                                rate,
                                trial_only: trial_n,
                                ecm_calls: ecm_n,
                                factor_time_ms: factor_ms,
                            },
                        );
                    }
                }

                let p_bu = Uint::from_usize(p);
                let prime_max_e = if max_e == 0 {
                    max_exponent_for_prime(p as u64, max_bound)
                } else {
                    max_e.min(max_exponent_for_prime(p as u64, max_bound))
                };

                let mut div3_broken = !div3_active;
                let mut coprime3_broken = !coprime3_active;

                for e in 1..=prime_max_e {
                    if div3_broken && coprime3_broken {
                        break;
                    }

                    let p_mod_8 = p & 7;
                    let is_pruned = matches!(
                        check_sieve_bit(&stage2_bitset, p_mod_8, global_max_e, e),
                        Some(false)
                    );
                    if is_pruned {
                        if !div3_broken {
                            div3_pruned.fetch_add(1, Ordering::Relaxed);
                        }
                        if !coprime3_broken {
                            coprime3_pruned.fetch_add(1, Ordering::Relaxed);
                        }
                        continue;
                    }

                    let two_e = 2 * e;

                    let (div3_rejection, coprime3_rejection) = if p == 3 {
                        let d_rej = if !div3_broken {
                            crate::obstruction::get_component_static_rejection(
                                3,
                                two_e,
                                Mod3Partition::DivisibleBy3,
                            )
                        } else {
                            None
                        };
                        (d_rej, None)
                    } else {
                        let shared_rej = crate::obstruction::get_component_static_rejection(
                            p as u64,
                            two_e,
                            Mod3Partition::CoprimeTo3,
                        );
                        let d_rej = if !div3_broken {
                            if crate::obstruction::check_mod_3_native(p as u64, two_e) {
                                Some(StaticRejectionReason::Mod3)
                            } else {
                                shared_rej
                            }
                        } else {
                            None
                        };
                        let c_rej = if !coprime3_broken { shared_rej } else { None };
                        (d_rej, c_rej)
                    };

                    let wants_div3 = if !div3_broken {
                        if let Some(rejection) = div3_rejection {
                            div3_pruned.fetch_add(1, Ordering::Relaxed);
                            emit_static_rejection_trace(
                                trace_tx,
                                &step_counter,
                                Mod3Partition::DivisibleBy3,
                                p as u64,
                                two_e,
                                rejection,
                            );
                            false
                        } else {
                            true
                        }
                    } else {
                        false
                    };

                    let wants_coprime3 = if !coprime3_broken {
                        if let Some(rejection) = coprime3_rejection {
                            coprime3_pruned.fetch_add(1, Ordering::Relaxed);
                            emit_static_rejection_trace(
                                trace_tx,
                                &step_counter,
                                Mod3Partition::CoprimeTo3,
                                p as u64,
                                two_e,
                                rejection,
                            );
                            false
                        } else {
                            true
                        }
                    } else {
                        false
                    };

                    if !wants_div3 && !wants_coprime3 {
                        continue;
                    }

                    let (val, sigma, overflowed) = compute_val_and_sigma(p_bu, two_e);

                    if overflowed {
                        if wants_div3 {
                            acc.div3_sigma_cache.insert((p_bu, two_e), sigma);
                            div3_broken = true;
                        }
                        if wants_coprime3 {
                            acc.coprime3_sigma_cache.insert((p_bu, two_e), sigma);
                            coprime3_broken = true;
                        }
                        tasks.push(DualTask {
                            p: p as u64,
                            two_e,
                            val,
                            sigma,
                            sigma_overflowed: true,
                            for_div3: wants_div3,
                            for_coprime3: wants_coprime3,
                        });
                    } else {
                        if val > max_bound {
                            if wants_div3 {
                                div3_broken = true;
                            }
                            if wants_coprime3 {
                                coprime3_broken = true;
                            }
                            continue;
                        }
                        if sigma == Uint::zero() {
                            continue;
                        }
                        if wants_div3 {
                            acc.div3_sigma_cache.insert((p_bu, two_e), sigma);
                        }
                        if wants_coprime3 {
                            acc.coprime3_sigma_cache.insert((p_bu, two_e), sigma);
                        }
                        tasks.push(DualTask {
                            p: p as u64,
                            two_e,
                            val,
                            sigma,
                            sigma_overflowed: false,
                            for_div3: wants_div3,
                            for_coprime3: wants_coprime3,
                        });
                    }
                }
            }

            let t0 = std::time::Instant::now();

            for task in tasks {
                #[cfg(test)]
                if !task.sigma_overflowed {
                    if let Some(m) = metrics {
                        let mut guard = m.factored_candidates.lock().unwrap();
                        *guard.entry((task.p, task.two_e)).or_insert(0) += 1;
                    }
                }

                let (mut pending_factors, needs_rho) = match screen_component_cofactors(
                    task.p,
                    task.two_e,
                    task.sigma_overflowed,
                    &trial_sieve,
                ) {
                    FactorScreenOutcome::Overflow => (vec![], vec![]),
                    FactorScreenOutcome::Mod8Rejected => {
                        if task.for_div3 {
                            div3_pruned.fetch_add(1, Ordering::Relaxed);
                        }
                        if task.for_coprime3 {
                            coprime3_pruned.fetch_add(1, Ordering::Relaxed);
                        }
                        continue;
                    }
                    FactorScreenOutcome::TrialOnly { factors } => {
                        if task.for_div3 {
                            div3_trial_only.fetch_add(1, Ordering::Relaxed);
                        }
                        if task.for_coprime3 {
                            coprime3_trial_only.fetch_add(1, Ordering::Relaxed);
                        }
                        (factors, vec![])
                    }
                    FactorScreenOutcome::EcmFallback { factors, needs_rho } => {
                        if task.for_div3 {
                            div3_ecm_calls.fetch_add(1, Ordering::Relaxed);
                        }
                        if task.for_coprime3 {
                            coprime3_ecm_calls.fetch_add(1, Ordering::Relaxed);
                        }
                        (factors, needs_rho)
                    }
                };

                pending_factors.sort_unstable();
                let abundance_fp = compute_abundance_fp(task.p, task.val, task.sigma);

                let comp = PrimePower {
                    p: task.p,
                    two_e: task.two_e,
                    val: task.val,
                    sigma: task.sigma,
                    sigma_factors: pending_factors,
                    needs_rho,
                    abundance_fp,
                };

                if task.for_div3 && task.for_coprime3 {
                    acc.div3_components.push(comp.clone());
                    acc.coprime3_components.push(comp);
                } else if task.for_div3 {
                    acc.div3_components.push(comp);
                } else if task.for_coprime3 {
                    acc.coprime3_components.push(comp);
                }
            }

            total_factor_ns.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);

            acc
        })
        .reduce(DualPartitionAcc::default, |mut a, mut b| {
            a.div3_components.append(&mut b.div3_components);
            a.coprime3_components.append(&mut b.coprime3_components);
            merge_sigma_cache(&mut a.div3_sigma_cache, b.div3_sigma_cache);
            merge_sigma_cache(&mut a.coprime3_sigma_cache, b.coprime3_sigma_cache);
            a
        });

    let elapsed = phase1_start.elapsed();
    let div3_ecm_n = div3_ecm_calls.into_inner();
    let coprime3_ecm_n = coprime3_ecm_calls.into_inner();
    let div3_trial_n = div3_trial_only.into_inner();
    let coprime3_trial_n = coprime3_trial_only.into_inner();
    let div3_pruned_n = div3_pruned.into_inner();
    let coprime3_pruned_n = coprime3_pruned.into_inner();

    if let Some(r) = reporter {
        let elapsed_secs = elapsed.as_secs_f64();
        let final_count = count.load(Ordering::Relaxed);
        let rate = if elapsed_secs > 0.0 {
            final_count as f64 / elapsed_secs
        } else {
            0.0
        };
        let factor_ms = total_factor_ns.load(Ordering::Relaxed) / 1_000_000;
        crate::events::send_event(
            r,
            crate::events::SearchEvent::SieveProgress {
                current_count: final_count,
                total_primes: total_eval_primes,
                prime: primes.last().map(|&(p, _, _)| p).unwrap_or(0),
                rate,
                trial_only: div3_trial_n + coprime3_trial_n,
                ecm_calls: div3_ecm_n + coprime3_ecm_n,
                factor_time_ms: factor_ms,
            },
        );
    }

    println!(
        "Sieve|DIAG|Phase 1 complete in {:.1}s | div3={} coprime3={} retained, div3={} coprime3={} pruned | trial={} ecm_fallback={}",
        elapsed.as_secs_f64(),
        div3_components.len(),
        coprime3_components.len(),
        div3_pruned_n,
        coprime3_pruned_n,
        div3_trial_n + coprime3_trial_n,
        div3_ecm_n + coprime3_ecm_n
    );

    // Sort each partition by abundance ratio descending (small primes first — highest σ/val ratios)
    div3_components.sort_by_key(|a| std::cmp::Reverse(a.abundance_fp));
    coprime3_components.sort_by_key(|a| std::cmp::Reverse(a.abundance_fp));

    println!(
        "Retained: {}, Pruned: {}",
        div3_components.len() + coprime3_components.len(),
        div3_pruned_n + coprime3_pruned_n
    );

    // Telemetry Export: Dump valid components for both partitions when opt-in export is enabled
    maybe_export_components_stdout(
        crate::policy::get_safe_config().export_components,
        div3_components.iter().chain(coprime3_components.iter()),
    );

    let elapsed_ms = elapsed.as_millis();
    let div3_result = SieveResult {
        components: div3_components,
        sigma_cache: div3_sigma_cache,
        pruned: div3_pruned_n,
        ecm_fallback: div3_ecm_n,
        trial_only: div3_trial_n,
        execution_time_ms: elapsed_ms,
    };
    let coprime3_result = SieveResult {
        components: coprime3_components,
        sigma_cache: coprime3_sigma_cache,
        pruned: coprime3_pruned_n,
        ecm_fallback: coprime3_ecm_n,
        trial_only: coprime3_trial_n,
        execution_time_ms: elapsed_ms,
    };
    (div3_result, coprime3_result)
}

// ---------------------------------------------------------------------------
// Non-blocking / Highly Buffered Sidecar Logging & Offline Verification
// ---------------------------------------------------------------------------

pub static SIDECAR_ERROR: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

struct LoggerState {
    sender: Option<crossbeam_channel::Sender<crate::events::SearchEvent>>,
    join_handle: Option<std::thread::JoinHandle<()>>,
}

static LOGGER: std::sync::Mutex<LoggerState> = std::sync::Mutex::new(LoggerState {
    sender: None,
    join_handle: None,
});

pub fn init_sidecar_logger(path: &str) -> std::io::Result<()> {
    use std::fs::File;
    use std::io::BufWriter;
    use std::io::Write;

    let file = File::create(path)?;
    let mut writer = BufWriter::new(file);
    let (tx, rx) = crossbeam_channel::unbounded::<crate::events::SearchEvent>();

    let handle = std::thread::spawn(move || {
        for event in rx {
            let json = match serde_json::to_string(&event) {
                Ok(j) => j,
                Err(e) => {
                    eprintln!("FATAL: Failed to serialize sidecar SearchEvent: {}", e);
                    SIDECAR_ERROR.store(true, std::sync::atomic::Ordering::SeqCst);
                    break;
                }
            };
            if let Err(e) = writeln!(writer, "{}", json) {
                eprintln!("FATAL: Failed to write to sidecar log: {}", e);
                SIDECAR_ERROR.store(true, std::sync::atomic::Ordering::SeqCst);
                break;
            }
        }
        let _ = writer.flush();
    });

    let mut state = LOGGER.lock().unwrap();
    state.sender = Some(tx);
    state.join_handle = Some(handle);

    Ok(())
}

fn log_sidecar_event(event: crate::events::SearchEvent) {
    if SIDECAR_ERROR.load(std::sync::atomic::Ordering::SeqCst) {
        panic!("FATAL: Sidecar logging has failed previously. Halting execution to prevent unlogged overflows.");
    }
    let sender = {
        let state = LOGGER.lock().unwrap();
        state.sender.clone()
    };
    if let Some(sender) = sender {
        if sender.send(event).is_err() {
            eprintln!("FATAL: Sidecar logger channel disconnected.");
            SIDECAR_ERROR.store(true, std::sync::atomic::Ordering::SeqCst);
        }
    }
}

pub fn log_overflow(p: Uint, pow: u32) {
    log_sidecar_event(crate::events::SearchEvent::Overflow {
        p: p.to_string(),
        pow,
    });
}

pub fn log_unresolved_candidate(n_l: &str, z: &str, required_s_r: &str, reason: &str) {
    log_sidecar_event(crate::events::SearchEvent::UnresolvedCandidate {
        n_l: n_l.to_string(),
        z: z.to_string(),
        required_s_r: required_s_r.to_string(),
        reason: reason.to_string(),
    });
}

pub fn finalize_sidecar_logger() {
    let (sender, handle) = {
        let mut state = LOGGER.lock().unwrap();
        (state.sender.take(), state.join_handle.take())
    };

    drop(sender);

    if let Some(h) = handle {
        let _ = h.join();
    }

    if SIDECAR_ERROR.load(std::sync::atomic::Ordering::SeqCst) {
        panic!("FATAL: Sidecar log encountered an error during execution. Results may be incomplete or corrupted.");
    }
}

pub fn run_offline_verification(sidecar_path: &str) -> Result<(), Box<dyn std::error::Error>> {
    use num_bigint::BigUint;
    use num_traits::One;
    use std::fs::File;
    use std::io::BufRead;

    println!("=== Offline Sidecar Audit Utility ===");
    println!("Loading sidecar log from: {}", sidecar_path);
    let file = File::open(sidecar_path)?;
    let reader = std::io::BufReader::new(file);
    let mut count = 0;

    let target_max_log10 = crate::policy::get_safe_config().target_max_log10;
    let threshold_bound = BigUint::from(10u32).pow(target_max_log10);

    for line in reader.lines() {
        let line = line?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let event: crate::events::SearchEvent = match serde_json::from_str(trimmed) {
            Ok(ev) => ev,
            Err(e) => return Err(format!("Invalid JSON in sidecar log line: {}", e).into()),
        };

        let (p_str, pow_val) = match event {
            crate::events::SearchEvent::Overflow { p, pow } => (p, pow),
            crate::events::SearchEvent::UnresolvedCandidate {
                n_l,
                z,
                required_s_r,
                reason,
            } => {
                count += 1;
                let rec = crate::sidecar_resolver::UnresolvedCandidateRecord {
                    n_l,
                    z: z.clone(),
                    required_s_r: required_s_r.clone(),
                    reason,
                };
                let (outcome, witness_opt) =
                    crate::sidecar_resolver::resolve_candidate_with_witness(
                        &rec,
                        crate::sidecar_resolver::SidecarResolutionBudget::from_env(),
                    );
                println!(
                    "Audit Unresolved Candidate #{}: outcome = {:?}",
                    count, outcome
                );
                match outcome {
                    crate::biguint_verify::CandidateCheckOutcome::ProvenNonMatch => {
                        let Some(witness) = witness_opt else {
                            return Err(format!(
                                "Audit failed on unresolved candidate #{} (z={}): missing resolution witness.",
                                count, z
                            )
                            .into());
                        };
                        if witness.factors.len() != witness.prime_certs.len()
                            || witness.computed_s_r == witness.required_s_r
                        {
                            return Err(format!(
                                "Audit failed on unresolved candidate #{} (z={}): invalid resolution witness.",
                                count, z
                            )
                            .into());
                        }
                    }
                    crate::biguint_verify::CandidateCheckOutcome::Match => {
                        return Err(format!(
                            "Audit failed on unresolved candidate #{} (z={}): quasiperfect match detected (sigma(z^2) == {}).",
                            count, z, required_s_r
                        )
                        .into());
                    }
                    crate::biguint_verify::CandidateCheckOutcome::Unresolved { reason, .. } => {
                        return Err(format!(
                            "Audit failed on unresolved candidate #{} (z={}): candidate remains unresolved ({}).",
                            count, z, reason
                        )
                        .into());
                    }
                }
                continue;
            }
            _ => return Err(format!("Unexpected event in sidecar log line: {}", trimmed).into()),
        };

        let p: BigUint = match p_str.parse() {
            Ok(val) => val,
            Err(e) => return Err(format!("Invalid prime value in sidecar log: {}", e).into()),
        };

        if p <= BigUint::one() {
            return Err(format!("Invalid prime value in sidecar log: {}", p).into());
        }

        let p_pow = p.pow(pow_val);
        let p_pow_plus_1 = p.pow(pow_val + 1);
        let numerator = p_pow_plus_1 - BigUint::one();
        let denominator = &p - BigUint::one();
        let sigma = numerator / denominator;

        count += 1;
        println!("Audit Candidate #{}: p = {}, pow = {}", count, p, pow_val);
        println!(
            "  - p^pow size: {} bits ({} decimal digits)",
            p_pow.bits(),
            p_pow.to_str_radix(10).len()
        );
        println!("  - sigma(p^pow) size: {} bits", sigma.bits());

        let exceeds_512 = p_pow.bits() >= 512 || sigma.bits() >= 512;
        println!("  - 512-bit Limit Overflow Checked: {}", exceeds_512);

        let exceeds_bound = p_pow > threshold_bound;
        println!(
            "  - Exceeds target_bound (10^{}): {}",
            target_max_log10, exceeds_bound
        );

        if !exceeds_512 && !exceeds_bound {
            return Err(format!(
                "Audit failed on overflow candidate #{} (p={}, pow={}): failed both 512-bit overflow and target_bound (10^{}) checks.",
                count, p, pow_val, target_max_log10
            )
            .into());
        } else {
            println!("  - Status: MATHEMATICALLY AUDITED & VALIDATED (Pruned due to out-of-bounds/overflow)");
        }
    }

    println!("=== Audit Complete: {} candidates verified ===", count);
    Ok(())
}

// ---------------------------------------------------------------------------
// Two-pass mod-8 screening (implemented in math::factorization::screen_mod8_cyclotomic)
// ---------------------------------------------------------------------------

#[cfg(test)]
#[path = "sieve_tests.rs"]
mod tests;
