use crate::math_utils::SigmaCache;
use crate::raycast::{phase4_exact_ray_casting, RaycastOutcome};
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
#[cfg(test)]
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

#[cfg(test)]
use super::bounds::DfsTelemetry;
use super::bounds::{
    compute_dynamic_best_achievable_fp, get_div_5_coprime_3_bound, get_euler_ceiling,
    get_euler_ceiling_div_3, get_euler_ceiling_div_5_coprime_3, get_min_prime_factors,
    get_min_prime_factors_proof_bound, get_prasad_sunitha_bound, get_target_abundance_den,
    get_target_abundance_num, is_axiomatic_proof_mode, LAST_TELEMETRY, TELEMETRY_UNINITIALIZED,
};
use super::lean_callbacks::DfsContext;

static TELEMETRY_EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

fn telemetry_now_ms() -> u64 {
    TELEMETRY_EPOCH
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_millis() as u64
}

pub(super) fn should_emit_leaf_telemetry_with<F>(
    leaf_count: usize,
    last_telemetry: &AtomicU64,
    interval_ms: u64,
    now_ms_fn: F,
) -> bool
where
    F: FnOnce() -> u64,
{
    if !leaf_count.is_multiple_of(1024) {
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

#[cfg(test)]
pub(super) fn should_enable_trace(enable_trace_flag: bool) -> bool {
    cfg!(feature = "signing") || enable_trace_flag
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn phase2_and_4_fused_with_trace(
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    partition: crate::obstruction::Mod3Partition,
    trace_enabled: bool,
    trace_path: &str,
) -> DfsTelemetry {
    if let Some(r) = reporter {
        crate::events::send_event(
            r,
            crate::events::SearchEvent::Phase {
                phase: 2,
                name: format!(
                    "Fused DFS Construction & Ray-Casting ({})",
                    partition.as_str()
                ),
            },
        );
    }

    // Pre-compute the highest index where 3 and 5 appear in the sorted components
    // array. This turns the O(N) linear scan into an O(1) lookup inside explore_prefix.
    let max_idx_3 = components.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = components.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let total_weight_scaled: usize = components
        .iter()
        .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
        .sum();

    // Lock-free active-primes telemetry: fixed array of AtomicU64 slots.
    // Each parallel task claims a slot on entry and clears it on exit.
    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>();

    let trace_writer = trace_enabled.then(|| crate::trace::TraceWriter::new(trace_path));
    let trace_tx = trace_writer.as_ref().map(|tw| tw.sender.clone());
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let backbone = Arc::new(crate::backbone::SearchBackbone::new(
        components,
        &lazy_cache,
    ));

    // Top-level parallelism over components
    (0..components.len()).into_par_iter().for_each(|i| {
        let comp = &components[i];
        // In DivisibleBy3 mode, every candidate N must be divisible by 3, so every
        // root prefix must start with a p = 3 component (highest abundance, ordered first).
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            return;
        }
        // In CoprimeTo3 mode, p = 3 is excluded from the partition.
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            return;
        }

        let extra_factors = match resolve_lazy_factors(comp, &lazy_cache[i]) {
            Ok(factors) => factors,
            Err(LazyFactorError::Mod8Obstruction) => {
                let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
                completed_weight_scaled.fetch_add(w, Ordering::Relaxed);
                return;
            }
            Err(LazyFactorError::FactorizationIncomplete) => {
                math_interruptions.fetch_add(1, Ordering::Relaxed);
                let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
                completed_weight_scaled.fetch_add(w, Ordering::Relaxed);
                return;
            }
        };

        // Claim an active-prime slot (lock-free)
        let slot = claim_active_slot(&active_primes, comp.p);

        let mut curr = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors_u64: {
                let mut su = Vec::new();
                for sf in &comp.sigma_factors {
                    if *sf <= Uint::from_u128((u64::MAX) as u128) {
                        su.push(sf.as_u64());
                    }
                }
                for sf in extra_factors {
                    if *sf <= Uint::from_u128((u64::MAX) as u128) {
                        su.push(sf.as_u64());
                    }
                }
                su
            },
            sigma_factors: {
                let mut sf = comp.sigma_factors.clone();
                sf.extend_from_slice(extra_factors);
                sf
            },
            active_mask: backbone.compatibility_matrix[i].clone().into(),
            sigma_mod24: backbone.sigma_mod24[i] as u32,
            sigma_mod72: (comp.sigma % Uint::from_u64(72)).as_u32() as u8,
            sigma_mod5: (comp.sigma % Uint::from_u64(5)).as_u32() as u8,
            sigma_chi16: crate::pruning_dispatch::chi16_from_sigma(&comp.sigma),
            euler_num: Uint::from_u64(comp.p),
            euler_den: Uint::from_u64(comp.p - 1),
            euler_overflowed: false,
        };

        explore_prefix(
            None,
            None,
            &mut curr,
            components,
            stop_threshold,
            target_min,
            target_bound,
            illegal_valuations,
            suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &boundary_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            total_weight_scaled,
            &active_primes,
            0,
            sigma_cache,
            reporter,
            max_idx_3,
            max_idx_5,
            &lazy_cache,
            &backbone,
            trace_tx.as_ref(),
            i,
            partition,
        );

        let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
        completed_weight_scaled.fetch_add(w, Ordering::Relaxed);

        // Release active-prime slot (lock-free)
        release_active_slot(&active_primes, slot, comp.p);
    });

    let ap = abundance_pruned.load(Ordering::Relaxed);
    let total_branches = count.load(Ordering::Relaxed);
    let rp = pruned_count.load(Ordering::Relaxed);
    let bp = boundary_pruned.load(Ordering::Relaxed);
    drop(trace_tx);
    if let Some(tw) = trace_writer {
        let _ = tw.finish();
    }
    let density = (total_branches as f64) / (total_weight_scaled as f64 + 1.0); // simple proxy for density
    if let Some(r) = reporter {
        crate::events::send_event(
            r,
            crate::events::SearchEvent::DFSComplete {
                total_branches,
                ap,
                rp,
                bp,
                math_interruptions: math_interruptions.load(Ordering::Relaxed),
                range: crate::distributed::RangeWorkUnit {
                    partition,
                    start_bound: vec![],
                    end_bound: vec![],
                },
            },
        );
    }
    DfsTelemetry {
        total_branches,
        abundance_pruned: ap,
        raycast_pruned: rp,
        search_space_density: density,
        math_interruptions: math_interruptions.load(Ordering::Relaxed),
        boundary_pruned: bp,
    }
}

/// Claims the first available slot in the active-primes array.
/// Returns the slot index.
#[cfg(test)]
pub(super) fn claim_active_slot(slots: &[AtomicU64], prime: u64) -> usize {
    for (idx, slot) in slots.iter().enumerate() {
        if slot
            .compare_exchange(0, prime, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
        {
            return idx;
        }
    }
    // Fallback: if all slots are full (shouldn't happen with 64 slots), just overwrite last
    let last_idx = slots.len() - 1;
    slots[last_idx].store(prime, Ordering::Relaxed);
    last_idx
}

/// Releases a slot in the active-primes array.
#[cfg(test)]
pub(super) fn release_active_slot(slots: &[AtomicU64], idx: usize, prime: u64) {
    let _ = slots[idx].compare_exchange(prime, 0, Ordering::Relaxed, Ordering::Relaxed);
}

/// Collects the currently active primes from the lock-free array (for display).
pub(super) fn read_active_primes(slots: &[AtomicU64]) -> Vec<u64> {
    let mut primes: Vec<u64> = slots
        .iter()
        .map(|s| s.load(Ordering::Relaxed))
        .filter(|&v| v != 0)
        .collect();
    primes.sort_unstable();
    primes
}

/// Checks whether any remaining active component `j >= start_idx` in `mask` has `3 | σ(p^(2e))`
/// using a word-wise bitwise AND against the precomputed `sigma_div_by_3_mask` starting at `start_idx / 64`.
/// Used in the `CoprimeTo3` (`3 ∤ N`) partition where `σ(N) = 2N + 1 ≡ 0 (mod 3)` requires
/// at least one component with `3 | σ(p^(2e))` (`coprime_3_reachability_soundness`).
pub(super) fn can_reach_sigma_div_by_3(
    mask: &[u64],
    start_idx: usize,
    sigma_div_by_3_mask: &[u64],
) -> bool {
    let len = mask.len().min(sigma_div_by_3_mask.len());
    let start_word = start_idx / 64;
    if start_word >= len {
        return false;
    }
    if ((mask[start_word] & (!0u64 << (start_idx % 64))) & sigma_div_by_3_mask[start_word]) != 0 {
        return true;
    }
    for k in (start_word + 1)..len {
        if (mask[k] & sigma_div_by_3_mask[k]) != 0 {
            return true;
        }
    }
    false
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn emit_node_trace_event(
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    curr: &Prefix,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
    reason: crate::trace::PruneReason,
    verification_status: &'static str,
) {
    if let Some(tx) = trace_tx {
        let mut f_vec = smallvec::SmallVec::new();
        f_vec.extend_from_slice(&curr.factors);
        let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
        tx.emit_trace_event(crate::trace::TraceEvent {
            work_unit_id,
            step_index,
            partition: Some(partition),
            factors: f_vec,
            n_l: curr.n_l,
            s_l: curr.s_l,
            reason,
            verification_status,
        });
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_target_bound_and_direct_qpn(
    curr: &Prefix,
    target_min: &Uint,
    target_bound: &Uint,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    if curr.n_l > *target_bound {
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::TargetBound,
            "lean: UALBF.Engine.ruleA_safe",
        );
        return false;
    }

    // Direct QPN leaf check: if this prefix itself is in [target_min, target_bound] and
    // satisfies sigma(N) == 2N + 1, report it before any pruning or raycast fallback.
    if curr.n_l >= *target_min {
        let is_qpn = match curr
            .n_l
            .checked_mul(Uint::from_u32(2))
            .and_then(|v| v.checked_add(Uint::one()))
        {
            Some(two_n_plus_1) => curr.s_l == two_n_plus_1,
            None => {
                let n_big = crate::biguint_verify::uint_to_biguint(curr.n_l);
                let s_big = crate::biguint_verify::uint_to_biguint(curr.s_l);
                s_big == (&n_big << 1usize) + num_bigint::BigUint::from(1u32)
            }
        };
        if is_qpn {
            if let Some(r) = reporter {
                crate::events::send_event(
                    r,
                    crate::events::SearchEvent::Candidate {
                        len: curr.factors.len(),
                        factors_str: curr.n_l.to_string(),
                        rem_str: String::new(),
                    },
                );
            }
            return false;
        }
    }

    true
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_touchard_and_mod3_reachability(
    curr: &Prefix,
    components: &[PrimePower],
    target_bound: &Uint,
    abundance_pruned: &AtomicUsize,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    // Touchard mod-24 filter reachability check dispatched through proof mode guard
    if crate::pruning_dispatch::dispatch_touchard_reachability_check(
        curr.sigma_mod24,
        &curr.active_mask,
        curr.last_idx,
        components,
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::Touchard {
                sigma_mod24: curr.sigma_mod24,
            },
            "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
        );
        return false;
    }

    let next_omitted_p_val = backbone.max_prime_in_sieve.max(3).saturating_add(2);
    let next_omitted_p = Uint::from_u64(next_omitted_p_val);
    let omitted_prime_fits = next_omitted_p
        .checked_mul(next_omitted_p)
        .and_then(|sq| curr.n_l.checked_mul(sq))
        .is_some_and(|prod| prod <= *target_bound);

    // CoprimeTo3 (3 ∤ N) reachability check: N = m^2 ≡ 1 (mod 3) => σ(N) = 2N + 1 ≡ 0 (mod 3),
    // so if 3 ∤ σ(n_l), no omitted prime q > max_prime_in_sieve can fit within target_bound,
    // and no remaining active component satisfies 3 | σ(p^(2e)), prune.
    if partition == crate::obstruction::Mod3Partition::CoprimeTo3 {
        let s_l_mod3 = (curr.sigma_mod24 % 3) as u8;
        if s_l_mod3 != 0
            && !omitted_prime_fits
            && !can_reach_sigma_div_by_3(
                &curr.active_mask,
                curr.last_idx,
                &backbone.sigma_div_by_3_mask,
            )
        {
            abundance_pruned.fetch_add(1, Ordering::Relaxed);
            emit_node_trace_event(
                trace_tx,
                curr,
                work_unit_id,
                step_counter,
                partition,
                crate::trace::PruneReason::Mod3Reachability { s_l_mod3 },
                "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
            );
            return false;
        }
    }

    // Partition-conditioned mod-72 (3 | N => σ(N) ≡ 19 mod 72) / mod-24 (3 ∤ N => σ(N) ≡ 3 mod 24)
    // reachability check backed by `qpn_mod_9_eq_1` and `reachability_soundness`.
    let div_by_3_committed = curr.factors.contains(&3);
    if crate::pruning_dispatch::dispatch_conditioned_mod72_reachability_check(
        curr.sigma_mod72,
        partition,
        div_by_3_committed,
        omitted_prime_fits,
        &curr.active_mask,
        curr.last_idx,
        components,
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::Mod72Reachability {
                sigma_mod72: curr.sigma_mod72,
            },
            "lean: UALBF.QPN.Obstruction.qpn_mod_9_eq_1",
        );
        return false;
    }

    // Mod-5 reachability check backed by `qpn_mod_5_eq_1` and `qpn_mod_5_neq`.
    let div_by_5_committed = curr.factors.contains(&5);
    if crate::pruning_dispatch::dispatch_mod5_reachability_check(
        curr.sigma_mod5,
        div_by_5_committed,
        omitted_prime_fits,
        &curr.active_mask,
        curr.last_idx,
        components,
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::Mod5Reachability {
                sigma_mod5: curr.sigma_mod5,
            },
            "lean: UALBF.QPN.Obstruction.qpn_mod_5_neq",
        );
        return false;
    }

    // Full Z/4Z mod-16 conservation check backed by `qpn_mod16_conservation`.
    let next_omitted_any = Uint::from_u64(next_omitted_p_val.max(3));
    let omitted_any_prime_fits = next_omitted_any
        .checked_mul(next_omitted_any)
        .and_then(|sq| curr.n_l.checked_mul(sq))
        .is_some_and(|prod| prod <= *target_bound);
    let next_omitted_mod4_eq1_val = match next_omitted_p_val.max(5) % 4 {
        1 => next_omitted_p_val.max(5),
        0 => next_omitted_p_val.max(5).saturating_add(1),
        2 => next_omitted_p_val.max(5).saturating_add(3),
        _ => next_omitted_p_val.max(5).saturating_add(2),
    };
    let next_omitted_mod4_eq1 = Uint::from_u64(next_omitted_mod4_eq1_val);
    let omitted_mod4_eq1_fits = next_omitted_mod4_eq1
        .checked_mul(next_omitted_mod4_eq1)
        .and_then(|sq| curr.n_l.checked_mul(sq))
        .is_some_and(|prod| prod <= *target_bound);
    if crate::pruning_dispatch::dispatch_mod16_conservation_check(
        curr.sigma_chi16,
        omitted_any_prime_fits,
        omitted_mod4_eq1_fits,
        &curr.active_mask,
        curr.last_idx,
        components,
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::Mod16Conservation {
                sigma_chi16: curr.sigma_chi16,
            },
            "lean: UALBF.QPN.PrasadSunitha.qpn_mod16_conservation",
        );
        return false;
    }
    true
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_static_starvation_and_overflow(
    curr: &Prefix,
    suffix_abundance: &[u128],
    max_allowed_universe: usize,
    abundance_pruned: &AtomicUsize,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> Option<u128> {
    // Derive a sound lower bound on every odd prime factor remaining in the suffix
    // from the precomputed suffix minimum prime and the CoprimeTo3 partition rule.
    let mut min_suffix_p = backbone.min_suffix_prime(curr.last_idx).max(3);
    if partition == crate::obstruction::Mod3Partition::CoprimeTo3 {
        min_suffix_p = min_suffix_p.max(5);
    }

    // Only execute static unconditional starvation when the chosen bound table covers
    // max_allowed_universe (never clamp max_allowed_universe downward).
    // Preserve synthetic test overrides where suffix_abundance[0] != 2^64.
    let use_certified_offset_bounds = suffix_abundance.first() == Some(&(1u128 << 64));
    let (candidate_bound, starvation_status) = if !use_certified_offset_bounds {
        if max_allowed_universe < suffix_abundance.len() {
            (
                Some(suffix_abundance[max_allowed_universe]),
                "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
            )
        } else {
            (None, "")
        }
    } else if let Some(offset) = super::bounds::offset_index_for_min_prime(min_suffix_p) {
        if offset == 0 {
            if max_allowed_universe < suffix_abundance.len() {
                (
                    Some(suffix_abundance[max_allowed_universe]),
                    "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
                )
            } else {
                (None, "")
            }
        } else {
            let offset_table = super::bounds::get_static_suffix_bounds_offset_table();
            let row = &offset_table[offset];
            if max_allowed_universe < row.len() {
                (
                    Some(row[max_allowed_universe]),
                    "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional",
                )
            } else {
                (None, "")
            }
        }
    } else {
        // min_suffix_p >= PRIME_SPLIT_THRESHOLD (61): every remaining suffix prime q
        // satisfies q >= min_suffix_p > min_suffix_p - 1, justified by
        // abundancy_starvation_omitted_tail_unconditional and omittedTailBoundFPSat.
        let tail_mult_fp =
            super::bounds::compute_omitted_tail_multiplier_fp(min_suffix_p.saturating_sub(1));
        let bound = super::lean_callbacks::compute_pure_tail_best_achievable_fp(
            max_allowed_universe,
            tail_mult_fp,
        );
        (
            Some(bound),
            "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional",
        )
    };

    let static_best_remaining = if let Some(bound) = candidate_bound {
        let target_num = get_target_abundance_num();
        let target_den = get_target_abundance_den();

        let pruned = crate::pruning_dispatch::dispatch_starvation_check(
            curr.s_l, curr.n_l, bound, target_num, target_den,
        );

        if pruned {
            abundance_pruned.fetch_add(1, Ordering::Relaxed);
            if trace_tx.is_some() {
                let static_best_u256 = Uint::from_u128(bound);
                let target_num_u = Uint::from_u64(target_num);
                let target_den_u = Uint::from_u64(target_den);
                let lhs = curr.s_l * static_best_u256 * target_den_u;
                let rhs = (curr.n_l * target_num_u) << 64;
                emit_node_trace_event(
                    trace_tx,
                    curr,
                    work_unit_id,
                    step_counter,
                    partition,
                    crate::trace::PruneReason::UnconditionalStarvation {
                        max_allowed: max_allowed_universe,
                        static_best_remaining: bound,
                        lhs,
                        rhs,
                    },
                    starvation_status,
                );
            }
            return None;
        }
        bound
    } else {
        u128::MAX
    };

    // Exact QPN Prefix Check: if N_L > 0 and sigma(N_L) == 2 * N_L + 1,
    // emit a Candidate event regardless of target_min and skip proper extensions (N_R > 1),
    // which are ruled out by abundancy_overflow_proper_extension_not_qpn.
    if curr.n_l > Uint::zero() {
        let exact_qpn_sigma = curr
            .n_l
            .checked_mul(Uint::from_u64(2))
            .and_then(|v| v.checked_add(Uint::one()));
        if exact_qpn_sigma == Some(curr.s_l) {
            if let Some(r) = reporter {
                let event = crate::events::SearchEvent::Candidate {
                    len: curr.factors.len(),
                    factors_str: curr.n_l.to_string(),
                    rem_str: "".to_string(),
                };
                crate::events::send_event(r, event);
            }
            return None;
        }
    }

    // Overflow Kill: Instantly drop if running sigma exceeds 2 * n_l + 1
    // (s_l * target_den > n_l * target_num + target_den)
    if crate::universal_bounds::cpu_check_abundancy_overflow(
        &curr.s_l,
        &curr.n_l,
        get_target_abundance_num(),
        get_target_abundance_den(),
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if trace_tx.is_some() {
            let overflow_den_u = Uint::from_u64(get_target_abundance_den());
            let overflow_num_u = Uint::from_u64(get_target_abundance_num());
            emit_node_trace_event(
                trace_tx,
                curr,
                work_unit_id,
                step_counter,
                partition,
                crate::trace::PruneReason::OverflowKill {
                    s_l_mul: curr.s_l * overflow_den_u,
                    n_l_mul: curr.n_l * overflow_num_u,
                },
                "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
            );
        }
        return None;
    }

    Some(static_best_remaining)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_euler_ceiling_prune(
    curr: &Prefix,
    abundance_pruned: &AtomicUsize,
    max_idx_5: usize,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    // Partition-matched Euler Ceiling pruning backed by Lean 4 totient bounds:
    // - 3 | N:              UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3
    // - gcd(N, 15) = 1:     UALBF.QPN.AbundancyBound.qpn_totient_bound
    // - 3 ∤ N ∧ 5 | N:      UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3
    // - 3 ∤ N (5 undecided): UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3
    let (euler_num, euler_den, euler_status) =
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 {
            let (n, d) = get_euler_ceiling_div_3();
            (
                n,
                d,
                "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
            )
        } else {
            let has_5 = curr.factors.contains(&5);
            let starved_5 = !has_5 && curr.last_idx > max_idx_5;
            if starved_5 {
                let (n, d) = get_euler_ceiling();
                (n, d, "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound")
            } else if has_5 {
                let (n, d) = get_euler_ceiling_div_5_coprime_3();
                (
                    n,
                    d,
                    "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
                )
            } else {
                let (n, d) = get_euler_ceiling_div_5_coprime_3();
                (
                    n,
                    d,
                    "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3",
                )
            }
        };
    let num = curr.euler_num;
    let den = curr.euler_den;
    if !curr.euler_overflowed
        && !crate::universal_bounds::cpu_check_euler_ceiling(&num, &den, &euler_num, &euler_den)
    {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::EulerCeiling {
                num,
                den,
                euler_num,
                euler_den,
            },
            euler_status,
        );
        return false;
    }

    true
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_dynamic_starvation_prune(
    curr: &Prefix,
    components: &[PrimePower],
    backbone: &crate::backbone::SearchBackbone,
    max_allowed: usize,
    static_best_remaining: u128,
    abundance_pruned: &AtomicUsize,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    // Dynamic Starvation Kill based on modular divisibility chains.
    // Gated to `axiomatic` proof mode because the dynamic modular-chain suffix bound is not
    // yet formalized in Lean 4; `pure` mode relies on the formally proven static bound above.
    if !is_axiomatic_proof_mode() {
        return true;
    }

    let (dynamic_best_achievable_fp, tail_padded) = if !curr.factors.is_empty() {
        compute_dynamic_best_achievable_fp(
            &curr.active_mask,
            curr.last_idx,
            components,
            backbone,
            max_allowed,
        )
    } else {
        (static_best_remaining, false)
    };

    let target_num = get_target_abundance_num();
    let target_den = get_target_abundance_den();

    let pruned = crate::pruning_dispatch::dispatch_starvation_check(
        curr.s_l,
        curr.n_l,
        dynamic_best_achievable_fp,
        target_num,
        target_den,
    );

    if pruned {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if trace_tx.is_some() {
            let dyn_best_u256 = Uint::from_u128(dynamic_best_achievable_fp);
            let target_num_u = Uint::from_u64(target_num);
            let target_den_u = Uint::from_u64(target_den);
            let lhs_dyn = curr.s_l * dyn_best_u256 * target_den_u;
            let rhs_dyn = (curr.n_l * target_num_u) << 64;
            emit_node_trace_event(
                trace_tx,
                curr,
                work_unit_id,
                step_counter,
                partition,
                crate::trace::PruneReason::DynamicStarvation {
                    dynamic_best_achievable_fp,
                    lhs: lhs_dyn,
                    rhs: rhs_dyn,
                    tail_padded,
                },
                "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
            );
        }
        return false;
    }

    true
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_min_factors_prune(
    curr: &Prefix,
    max_allowed_universe: usize,
    max_idx_3: usize,
    max_idx_5: usize,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    let factor_3_present = curr.factors.contains(&3);
    let factor_5_present = curr.factors.contains(&5);
    let factor_3_starved = partition == crate::obstruction::Mod3Partition::CoprimeTo3
        || (!factor_3_present && (curr.last_idx > max_idx_3));
    let factor_5_starved = !factor_5_present && (curr.last_idx > max_idx_5);
    let can_still_commit_3 = partition == crate::obstruction::Mod3Partition::DivisibleBy3
        && !factor_3_present
        && curr.last_idx <= max_idx_3;
    let can_still_commit_5 = !factor_5_present && curr.last_idx <= max_idx_5;

    let prasad_sunitha_bound = get_prasad_sunitha_bound();
    let baseline_proof_bound = get_min_prime_factors_proof_bound();
    let baseline_min_val = get_min_prime_factors();
    let div_5_coprime_3_bound = get_div_5_coprime_3_bound();
    let remaining_components = max_allowed_universe;

    let hypothetical_len = curr.factors.len()
        + (usize::from(can_still_commit_3) + usize::from(can_still_commit_5))
            .max(remaining_components);
    let (baseline_min, is_coprime_15, is_coprime_3) = if factor_3_starved && factor_5_starved {
        (prasad_sunitha_bound, true, true)
    } else if factor_3_starved {
        (div_5_coprime_3_bound, false, true)
    } else {
        (baseline_min_val, false, false)
    };

    if hypothetical_len < baseline_min {
        let verification_status = if is_coprime_15 {
            "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
        } else if is_coprime_3 {
            "lean: UALBF.Engine.coprime_3_component_bound_qpn"
        } else if hypothetical_len < baseline_proof_bound {
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        } else {
            "unproven: Hagis & Cohen (1982) 7-factor bound assumed for 3 | N"
        };
        emit_node_trace_event(
            trace_tx,
            curr,
            work_unit_id,
            step_counter,
            partition,
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors: baseline_min,
                curr_factors: curr.factors.len(),
                remaining_components,
            },
            verification_status,
        );
        return false;
    }

    true
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stage_raycast_handoff(
    curr: &mut Prefix,
    components_len: usize,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    let c = count.fetch_add(1, Ordering::Relaxed) + 1;
    if should_emit_leaf_telemetry_with(
        c,
        &LAST_TELEMETRY,
        crate::profile::get_profile().engine_telemetry_interval_ms,
        telemetry_now_ms,
    ) {
        if crate::lean_ffi::is_conjectural_active() {
            let ceiling = crate::lean_ffi::get_conjectural_max_log10_ceiling() as f64;
            let bits = 512 - curr.n_l.leading_zeros();
            let curr_log = (bits as f64) * std::f64::consts::LOG10_2;
            let remaining = if ceiling > curr_log {
                ceiling - curr_log
            } else {
                0.0
            };
            let pct_remaining = if ceiling > 0.0 {
                (remaining / ceiling) * 100.0
            } else {
                0.0
            };
            println!(
                "PROGRESS|CONJECTURAL_DISTANCE|remaining_distance={:.4}|percentage_remaining={:.2}%",
                remaining, pct_remaining
            );
        }
        if let Some(r) = reporter {
            let pr = pruned_count.load(Ordering::Relaxed);
            let comp = completed_weight_scaled.load(Ordering::Relaxed);
            let ap = abundance_pruned.load(Ordering::Relaxed);

            let active = read_active_primes(active_primes);
            let active_count = active.len();
            let display = active
                .iter()
                .take(4)
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let active_str = if active_count > 4 {
                format!("{}... ({} total)", display, active_count)
            } else {
                display
            };

            crate::events::send_event(
                r,
                crate::events::SearchEvent::StatusUpdate {
                    c,
                    total_weight_scaled,
                    comp,
                    pr,
                    active_str,
                    prefixes: c,
                    ap,
                },
            );
        }
    }

    emit_node_trace_event(
        trace_tx,
        curr,
        work_unit_id,
        step_counter,
        partition,
        crate::trace::PruneReason::Raycast,
        "diagnostic: handed off to ray casting (non-pruning)",
    );

    let outcome = phase4_exact_ray_casting(
        curr,
        target_min,
        target_bound,
        illegal_valuations,
        pruned_count,
        math_interruptions,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        components_len,
        None,
    );
    match outcome {
        RaycastOutcome::Handled => false,
        RaycastOutcome::Inconclusive => true,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn check_and_evaluate_node(
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    if !stage_target_bound_and_direct_qpn(
        curr,
        target_min,
        target_bound,
        reporter,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) {
        return false;
    }

    if !stage_touchard_and_mod3_reachability(
        curr,
        components,
        target_bound,
        abundance_pruned,
        backbone,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) {
        return false;
    }

    // Calculate the maximum number of new prime factors we can possibly add
    // without exceeding the target_bound over the full universe of odd prime powers.
    let max_allowed_universe = backbone.max_allowed_factors(curr.last_idx, curr.n_l, *target_bound);

    let Some(static_best_remaining) = stage_static_starvation_and_overflow(
        curr,
        suffix_abundance,
        max_allowed_universe,
        abundance_pruned,
        reporter,
        backbone,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) else {
        return false;
    };

    if !stage_euler_ceiling_prune(
        curr,
        abundance_pruned,
        max_idx_5,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) {
        return false;
    }

    // The Component Dependency Graph (CDG) "forced cascade" prune was removed (#566).
    // LLL lattice pruning (`crate::lattice::lll_prune_decision`) is excluded from certified search
    // paths because its SVP basis only covers remaining entries in the finite `components` slice
    // and does not bound the infinite tail of omitted prime powers above the prefix table.

    if !stage_dynamic_starvation_prune(
        curr,
        components,
        backbone,
        max_allowed_universe,
        static_best_remaining,
        abundance_pruned,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) {
        return false;
    }

    if !stage_min_factors_prune(
        curr,
        max_allowed_universe,
        max_idx_3,
        max_idx_5,
        trace_tx,
        work_unit_id,
        step_counter,
        partition,
    ) {
        return false;
    }

    if curr.n_l >= *stop_threshold || curr.last_idx >= components.len() {
        return stage_raycast_handoff(
            curr,
            components.len(),
            target_min,
            target_bound,
            illegal_valuations,
            count,
            pruned_count,
            abundance_pruned,
            completed_weight_scaled,
            math_interruptions,
            total_weight_scaled,
            active_primes,
            sigma_cache,
            reporter,
            max_idx_3,
            max_idx_5,
            trace_tx,
            work_unit_id,
            step_counter,
            partition,
        );
    }

    true
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn explore_prefix(
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&crossbeam_channel::Sender<crate::trace::TraceEvent>>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
) {
    let trace_sink = trace_tx.cloned().map(crate::trace::TraceSink::from_sender);
    explore_prefix_with_shutdown(
        start_bound,
        end_bound,
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        depth,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        trace_sink.as_ref(),
        work_unit_id,
        partition,
        None,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn explore_prefix_with_shutdown(
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_sink: Option<&crate::trace::TraceSink>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
) {
    explore_prefix_sequential(
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        depth,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        trace_sink,
        start_bound,
        end_bound,
        work_unit_id,
        partition,
        shutdown_flag,
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn explore_prefix_sequential(
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    _depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_sink: Option<&crate::trace::TraceSink>,
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
) {
    let undo_stride = curr.active_mask.len();
    let mut ctx = DfsContext {
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        saved_states: Vec::with_capacity(64),
        undo_slab: vec![0u64; 64 * undo_stride],
        undo_stride,
        dyn_min_factors: 0,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink,
        start_bound,
        end_bound,
        work_unit_id,
        step_counter: AtomicU64::new(0),
        shutdown_flag,
        partition,
    };

    crate::lean_ffi::initialize_lean_runtime();

    let trace_emitter: Option<&dyn crate::trace::TraceEmitter> =
        ctx.trace_sink.map(|s| s as &dyn crate::trace::TraceEmitter);
    let comp_len = ctx.components.len();
    let mut stack: Vec<usize> = Vec::with_capacity(64);
    stack.push(ctx.curr.last_idx);

    while let Some(mut i) = stack.pop() {
        if ctx
            .shutdown_flag
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            while !ctx.saved_states.is_empty() {
                ctx.pop_state();
            }
            break;
        }

        let mut pushed = false;
        while let Some(current_i) = if ctx.curr.active_mask.is_empty() {
            (i < comp_len).then_some(i)
        } else {
            ctx.curr
                .active_mask
                .next_set_bit(i)
                .filter(|&idx| idx < comp_len)
        } {
            i = current_i + 1;
            if super::lean_callbacks::try_push_child(&mut ctx, current_i) {
                let should_explore = check_and_evaluate_node(
                    ctx.curr,
                    ctx.components,
                    ctx.stop_threshold,
                    ctx.target_min,
                    ctx.target_bound,
                    ctx.illegal_valuations,
                    ctx.suffix_abundance,
                    ctx.count,
                    ctx.pruned_count,
                    ctx.abundance_pruned,
                    ctx.completed_weight_scaled,
                    ctx.math_interruptions,
                    ctx.total_weight_scaled,
                    ctx.active_primes,
                    ctx.sigma_cache,
                    ctx.reporter,
                    ctx.max_idx_3,
                    ctx.max_idx_5,
                    ctx.backbone,
                    trace_emitter,
                    ctx.work_unit_id,
                    &ctx.step_counter,
                    ctx.partition,
                );
                if should_explore {
                    stack.push(i);
                    stack.push(i);
                    pushed = true;
                    break;
                } else {
                    ctx.pop_state();
                }
            }
        }

        // Backtracking Invariant: If no child was pushed (exploration exhausted or pruned),
        // evaluate omitted-prime tail suffixes for the small prefix before restoring parent state.
        // This preserves the post-order backtracking invariant from UALBF/FFI.lean.
        if !pushed && !stack.is_empty() {
            super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
            ctx.pop_state();
        }
    }

    // Evaluate omitted-prime tail suffixes for the initial prefix after in-table DFS completes:
    // - For the empty root prefix (n_l = 1, s_l = 1), evaluate exactly once per search in
    //   Mod3Partition::CoprimeTo3 when start_bound.is_none() (preserving work-unit isolation).
    // - For non-empty initial prefixes (e.g., direct caller or phase2_dfs), evaluate post-order.
    if ctx.curr.factors.is_empty() {
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3
            && start_bound.is_none()
            && ctx.curr.n_l == Uint::one()
            && ctx.curr.s_l == Uint::one()
        {
            super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
        }
    } else {
        super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
    }
}

/// Typed outcome for lazy factorization failures in [`resolve_lazy_factors`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LazyFactorError {
    /// A prime factor is proven to be congruent to 5 or 7 modulo 8 (valid mathematical prune).
    Mod8Obstruction,
    /// An unresolved composite cofactor could not be completely factored (coverage gap).
    FactorizationIncomplete,
}

/// Resolve and cache extra prime factors required by a PrimePower's rho remainders.
///
/// Computes and returns a sorted list of extra prime `Uint` factors for every remainder listed in
/// `comp.needs_rho`. Results are cached in `cache_slot` so subsequent calls return the same
/// computed value.
///
/// # Returns
///
/// - `Ok(Vec<Uint>)` with the sorted extra prime factors when factorization succeeds and all
///   factors satisfy the modulo-8 admissibility condition.
/// - `Err(LazyFactorError::Mod8Obstruction)` if any discovered prime factor is `5` or `7`
///   modulo `8`.
/// - `Err(LazyFactorError::FactorizationIncomplete)` if an unresolved cofactor from a partial or
///   failed factorization is not proven prime.
///
/// # Examples
///
/// ```no_run
/// // Example (illustrative): a PrimePower with no rho needs returns an empty vector.
/// let comp = PrimePower { needs_rho: Vec::new(), /* other fields omitted */ };
/// let slot: std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>> = std::sync::OnceLock::new();
/// let extra = resolve_lazy_factors(&comp, &slot).unwrap();
/// assert!(extra.is_empty());
/// ```
pub fn resolve_lazy_factors<'a>(
    comp: &PrimePower,
    cache_slot: &'a std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>>,
) -> Result<&'a [Uint], LazyFactorError> {
    match cache_slot.get_or_init(|| {
        if comp.needs_rho.is_empty() {
            return Ok(Vec::new());
        }
        let mut extra = Vec::new();
        for &rem in &comp.needs_rho {
            let fact_res = crate::math_utils::rho_factor_u256(rem);

            // Validate known prime factors
            let factors = fact_res.factors();
            for &q in factors {
                use crate::residue::IsValidMod8;
                if !q.is_valid_mod_8() {
                    return Err(LazyFactorError::Mod8Obstruction);
                }
            }
            extra.extend_from_slice(factors);

            // Handle unresolved cofactors for incomplete factorizations
            match fact_res {
                crate::math_utils::FactorizationResult::Complete(_) => {
                    // All factors were found and validated above.
                }
                crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
                    // Verify cofactor primality
                    if !crate::math_utils::verified_is_prime(remaining) {
                        return Err(LazyFactorError::FactorizationIncomplete);
                    }
                    // Validate modulo-8 congruence
                    use crate::residue::IsValidMod8;
                    if !remaining.is_valid_mod_8() {
                        return Err(LazyFactorError::Mod8Obstruction);
                    }
                    // Integrate prime cofactor
                    extra.push(remaining);
                }
                crate::math_utils::FactorizationResult::Failure(u) => {
                    // Verify cofactor primality
                    if !crate::math_utils::verified_is_prime(u) {
                        return Err(LazyFactorError::FactorizationIncomplete);
                    }
                    // Validate modulo-8 congruence
                    use crate::residue::IsValidMod8;
                    if !u.is_valid_mod_8() {
                        return Err(LazyFactorError::Mod8Obstruction);
                    }
                    // Integrate prime cofactor
                    extra.push(u);
                }
            }
        }
        extra.sort_unstable();
        Ok(extra)
    }) {
        Ok(factors) => Ok(factors.as_slice()),
        Err(err) => Err(*err),
    }
}
