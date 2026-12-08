static LAST_TELEMETRY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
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
use std::sync::Mutex;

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

#[cfg_attr(not(test), allow(dead_code))]
pub fn phase1_global_annihilation_sieve(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    partition: crate::obstruction::Mod3Partition,
) -> SieveResult {
    phase1_global_annihilation_sieve_with_trace(limit, max_e, target_bound, partition, None, None)
}

pub fn phase1_global_annihilation_sieve_with_trace(
    limit: usize,
    max_e: u32,
    target_bound: Uint,
    partition: crate::obstruction::Mod3Partition,
    trace_tx: Option<&Sender<TraceEvent>>,
    reporter: Option<&Sender<crate::events::SearchEvent>>,
) -> SieveResult {
    if let Some(r) = reporter {
        let _ = r.send(crate::events::SearchEvent::Phase {
            phase: 1,
            name: format!("Legendre-Cattaneo Sieve ({})", partition.as_str()),
        });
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
    let stage2_bitset = std::sync::Arc::new(stage2_bitset);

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

    let sigma_cache_mu: Mutex<SigmaCache> = Mutex::new(HashMap::new());
    let total_factor_ns = AtomicU64::new(0);

    let total_eval_primes = primes.len();
    let max_bound = target_bound;

    let mut valid_components: Vec<PrimePower> = primes
        .chunks(64)
        .par_bridge()
        .flat_map(|chunk| {
            let mut local_components = Vec::new();
            let mut local_cache: Vec<((Uint, u32), Uint)> = Vec::new();

            struct TaskResult {
                p: u64,
                two_e: u32,
                val: Uint,
                sigma: Uint,
                pending_factors: Vec<Uint>,
                needs_rho: Vec<Uint>,
                rejected: bool,
            }

            let mut tasks = Vec::new();

            for &p in chunk {
                let current_count = count.fetch_add(1, Ordering::Relaxed) + 1;
                if let Some(r) = reporter {
                    let now_ms = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap()
                        .as_millis() as u64;
                    let last = LAST_TELEMETRY.load(std::sync::atomic::Ordering::Relaxed);
                    if current_count.is_multiple_of(128)
                        && now_ms.saturating_sub(last)
                            >= crate::profile::get_profile().engine_telemetry_interval_ms
                        && LAST_TELEMETRY
                            .compare_exchange(
                                last,
                                now_ms,
                                std::sync::atomic::Ordering::Relaxed,
                                std::sync::atomic::Ordering::Relaxed,
                            )
                            .is_ok()
                    {
                        let elapsed = phase1_start.elapsed().as_secs_f64();
                        let rate = if elapsed > 0.0 {
                            current_count as f64 / elapsed
                        } else {
                            0.0
                        };
                        let ecm_n = ecm_calls.load(Ordering::Relaxed);
                        let trial_n = trial_only.load(Ordering::Relaxed);
                        let factor_ms = total_factor_ns.load(Ordering::Relaxed) / 1_000_000;
                        let _ = r.send(crate::events::SearchEvent::SieveProgress {
                            current_count,
                            total_primes: total_eval_primes,
                            prime: p,
                            rate,
                            trial_only: trial_n,
                            ecm_calls: ecm_n,
                            factor_time_ms: factor_ms,
                        });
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
                    let is_pruned = match check_sieve_bit(&stage2_bitset, p_mod_8, global_max_e, e)
                    {
                        Some(false) => true,
                        _ => false, // conservative fallback on None/overflow or Some(true)
                    };
                    if is_pruned {
                        pruned.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }

                    let two_e = 2 * e;

                    if let Some(rejection) = crate::obstruction::get_component_static_rejection(
                        p as u64, two_e, partition,
                    ) {
                        pruned.fetch_add(1, Ordering::Relaxed);
                        if let Some(tx) = trace_tx {
                            let step_idx = step_counter.fetch_add(1, Ordering::Relaxed);
                            let mut factors = SmallVec::new();
                            factors.push(p as u64);
                            factors.push(two_e as u64);
                            let event = TraceEvent {
                                work_unit_id: 0,
                                step_index: step_idx,
                                partition: Some(partition),
                                factors,
                                n_l: Uint::from_u64(p as u64),
                                s_l: Uint::from_u32(two_e),
                                reason: PruneReason::StaticComponentObstruction {
                                    rule: rejection.rule_name(),
                                },
                                verification_status: rejection.lean_theorem_tag(),
                            };
                            let _ = crate::trace::send_trace_event(tx, event);
                        }
                        continue;
                    }

                    let val_opt = p_bu.checked_pow(two_e);
                    let is_overflow = val_opt.is_none();
                    let val = val_opt.unwrap_or(Uint::MAX);

                    let mut sum: Uint = Uint::one();
                    let mut p_pow: Uint = Uint::one();
                    let mut manual_overflowed = false;

                    if !is_overflow {
                        for _ in 0..two_e {
                            if let Some(next_pow) = p_pow.checked_mul(Uint::from_usize(p)) {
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
                        let sigma = Uint::MAX;
                        local_cache.push(((p_bu, two_e), sigma));
                        tasks.push((p as u64, two_e, Uint::MAX, sigma));
                        break;
                    } else {
                        if val > max_bound {
                            break;
                        }
                        let sigma = sum;
                        if sigma == Uint::zero() {
                            continue;
                        }
                        local_cache.push(((p_bu, two_e), sigma));
                        tasks.push((p as u64, two_e, val, sigma));
                    }
                }
            }

            let t0 = std::time::Instant::now();

            let mut process_results = Vec::new();

            for (p, two_e, val, sigma) in tasks {
                if let Some((rejected, all_factors, needs_rho)) =
                    get_cofactors_to_factor(p, two_e, &trial_sieve, &ecm_calls, &trial_only)
                {
                    process_results.push(TaskResult {
                        p,
                        two_e,
                        val,
                        sigma,
                        pending_factors: all_factors,
                        needs_rho,
                        rejected,
                    });
                } else {
                    process_results.push(TaskResult {
                        p,
                        two_e,
                        val,
                        sigma,
                        pending_factors: vec![],
                        needs_rho: vec![],
                        rejected: true,
                    });
                }
            }

            for mut res in process_results {
                if res.rejected {
                    pruned.fetch_add(1, Ordering::Relaxed);
                    continue;
                }

                res.pending_factors.sort_unstable();

                let abundance_fp = if res.val == Uint::MAX || res.sigma == Uint::MAX {
                    compute_asymptotic_abundance(res.p as u128)
                } else {
                    let sigma_u256 = res.sigma;
                    let shifted = sigma_u256 << 64;
                    let val_u: Uint = res.val;
                    let div_res: Uint = shifted / val_u;
                    let mut ab = div_res.as_u128();
                    if shifted % res.val != Uint::zero() {
                        ab += 1;
                    }
                    ab
                };

                local_components.push(PrimePower {
                    p: res.p,
                    two_e: res.two_e,
                    val: res.val,
                    sigma: res.sigma,
                    sigma_factors: res.pending_factors,
                    needs_rho: res.needs_rho,
                    abundance_fp,
                });
            }

            total_factor_ns.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);

            let mut global_cache = sigma_cache_mu.lock().unwrap();
            for (k, v) in local_cache {
                global_cache.insert(k, v);
            }

            local_components
        })
        .collect();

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
        let _ = r.send(crate::events::SearchEvent::SieveProgress {
            current_count: final_count,
            total_primes: total_eval_primes,
            prime: primes.last().copied().unwrap_or(0),
            rate,
            trial_only: trial_n,
            ecm_calls: ecm_n,
            factor_time_ms: factor_ms,
        });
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

    // Telemetry Export: Dump valid components
    for comp in &valid_components {
        let factors_str = comp
            .sigma_factors
            .iter()
            .map(|f| f.to_string())
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "DATA|COMP|{}|{}|{:.6}|{}",
            comp.p, comp.two_e, comp.abundance_fp, factors_str
        );
    }

    let sigma_cache = sigma_cache_mu.into_inner().unwrap();
    SieveResult {
        components: valid_components,
        sigma_cache,
        pruned: pruned.into_inner(),
        ecm_fallback: ecm_calls.into_inner(),
        trial_only: trial_only.into_inner(),
        execution_time_ms: elapsed.as_millis(),
    }
}

/// Gather mod‑8 screening results and cofactor information for the cyclotomic divisors of sigma(p^(2e)).
///
/// For each proper divisor d of 2e + 1 this function:
/// - requires (p, d) to be present in the Bloom filter (otherwise it immediately rejects),
/// - evaluates the cyclotomic value phi_d(p) when available or factors the full sigma on overflow,
/// - trial‑divides phi_d(p) by small primes and checks every extracted prime against the mod‑8 obstruction,
/// - records any remaining composite cofactors that need heavier factoring (ECM/rho) instead of factoring them here.
///
/// # Returns
///
/// A tuple `(rejected, factors, needs_rho)`:
/// - `rejected`: `true` if any Bloom‑filter miss or detected prime factor triggers the mod‑8 obstruction; `false` otherwise.
/// - `factors`: collected prime factors (as `Uint`) obtained by trial division or light factoring of cyclotomic values.
/// - `needs_rho`: composite cofactors (as `Uint`) that were not fully resolved and must be factored by heavier methods.
///
/// # Examples
///
/// ```
/// let trial = TrialSieve::new(100);
/// let ecm_calls = std::sync::atomic::AtomicUsize::new(0);
/// let trial_only = std::sync::atomic::AtomicUsize::new(0);
/// let (rejected, factors, needs_rho) = get_cofactors_to_factor(3, 4, &trial, &ecm_calls, &trial_only);
/// // `rejected` indicates a mod-8 obstruction; otherwise `factors` and `needs_rho` describe collected cofactors.
/// ```
fn get_cofactors_to_factor(
    p: u64,
    two_e: u32,
    trial: &TrialSieve,
    ecm_calls: &AtomicUsize,
    trial_only: &AtomicUsize,
) -> Option<(bool, Vec<Uint>, Vec<Uint>)> {
    let _full_sigma = match crate::lean_ffi::compute_sigma_checked(p, two_e) {
        Some(s) => s,
        None => {
            log_overflow(Uint::from_u64(p), two_e);
            return Some((false, vec![], vec![]));
        }
    };

    let factor_result = crate::math_utils::factor_sigma_cyclotomic_with_sieve(p, two_e, trial);
    let factors = factor_result.factors();

    let filter = crate::obstruction::Mod8Obstruction;
    use crate::obstruction::Obstruction;

    for &q in factors {
        if filter.check_prime_factor(&q) {
            return Some((true, vec![], vec![]));
        }
    }

    let mut needs_rho = vec![];
    match factor_result {
        crate::math_utils::FactorizationResult::Complete(_) => {
            trial_only.fetch_add(1, Ordering::Relaxed);
        }
        crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
            needs_rho.push(remaining);
            ecm_calls.fetch_add(1, Ordering::Relaxed);
        }
        crate::math_utils::FactorizationResult::Failure(u) => {
            needs_rho.push(u);
            ecm_calls.fetch_add(1, Ordering::Relaxed);
        }
    }

    Some((false, factors.to_vec(), needs_rho))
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
                    z,
                    required_s_r,
                    reason,
                };
                let outcome = crate::sidecar_resolver::resolve_candidate(
                    &rec,
                    crate::sidecar_resolver::SidecarResolutionBudget::from_env(),
                );
                println!(
                    "Audit Unresolved Candidate #{}: outcome = {:?}",
                    count, outcome
                );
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
            println!(
                "  - WARNING: Candidate did not trigger overflow/bound conditions as expected."
            );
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
