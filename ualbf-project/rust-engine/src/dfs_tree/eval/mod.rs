mod driver;
mod lazy_factors;
mod stages;

#[cfg(test)]
pub use driver::explore_prefix;
pub use driver::explore_prefix_with_shutdown;
pub use lazy_factors::resolve_lazy_factors;
pub use stages::check_and_evaluate_node;

use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
#[cfg(test)]
use crate::types::UintExt;
use crate::types::{Int, PrimePower, Uint};
#[cfg(test)]
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

#[cfg(test)]
use super::bounds::DfsTelemetry;
use super::lean_callbacks::DfsContext;

/// Borrowed evaluation context passed across all pruning and ray-casting stages of
/// [`check_and_evaluate_node`] with zero per-node heap allocations.
pub struct EvalContext<'a> {
    pub components: &'a [PrimePower],
    pub stop_threshold: &'a Uint,
    pub target_min: &'a Uint,
    pub target_bound: &'a Uint,
    pub illegal_valuations: &'a [(Int, Int)],
    pub suffix_abundance: &'a [u128],
    pub count: &'a AtomicUsize,
    pub pruned_count: &'a AtomicUsize,
    pub abundance_pruned: &'a AtomicUsize,
    pub completed_weight_scaled: &'a AtomicUsize,
    pub math_interruptions: &'a AtomicUsize,
    pub total_weight_scaled: usize,
    pub active_primes: &'a Arc<[AtomicU64]>,
    pub sigma_cache: &'a SigmaCache,
    pub reporter: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    pub max_idx_3: usize,
    pub max_idx_5: usize,
    pub backbone: &'a crate::backbone::SearchBackbone,
    pub trace_tx: Option<&'a dyn crate::trace::TraceEmitter>,
    pub work_unit_id: usize,
    pub step_counter: &'a AtomicU64,
    pub partition: crate::obstruction::Mod3Partition,
}

impl<'a> EvalContext<'a> {
    /// Borrows an [`EvalContext`] view directly from a [`DfsContext`] without copying or
    /// allocating any state.
    #[inline]
    pub fn from_dfs_context<'d>(
        ctx: &'a DfsContext<'d>,
        trace_tx: Option<&'a dyn crate::trace::TraceEmitter>,
    ) -> Self {
        Self {
            components: ctx.components,
            stop_threshold: ctx.stop_threshold,
            target_min: ctx.target_min,
            target_bound: ctx.target_bound,
            illegal_valuations: ctx.illegal_valuations,
            suffix_abundance: ctx.suffix_abundance,
            count: ctx.count,
            pruned_count: ctx.pruned_count,
            abundance_pruned: ctx.abundance_pruned,
            completed_weight_scaled: ctx.completed_weight_scaled,
            math_interruptions: ctx.math_interruptions,
            total_weight_scaled: ctx.total_weight_scaled,
            active_primes: ctx.active_primes,
            sigma_cache: ctx.sigma_cache,
            reporter: ctx.reporter,
            max_idx_3: ctx.max_idx_3,
            max_idx_5: ctx.max_idx_5,
            backbone: ctx.backbone,
            trace_tx,
            work_unit_id: ctx.work_unit_id,
            step_counter: &ctx.step_counter,
            partition: ctx.partition,
        }
    }
}

/// Borrowed parameter bundle for [`explore_prefix_with_shutdown`].
pub struct ExploreParams<'a> {
    pub start_bound: Option<&'a [u64]>,
    pub end_bound: Option<&'a [u64]>,
    pub curr: &'a mut Prefix,
    pub components: &'a [PrimePower],
    pub stop_threshold: &'a Uint,
    pub target_min: &'a Uint,
    pub target_bound: &'a Uint,
    pub illegal_valuations: &'a [(Int, Int)],
    pub suffix_abundance: &'a [u128],
    pub count: &'a AtomicUsize,
    pub pruned_count: &'a AtomicUsize,
    pub abundance_pruned: &'a AtomicUsize,
    pub boundary_pruned: &'a AtomicUsize,
    pub completed_weight_scaled: &'a AtomicUsize,
    pub math_interruptions: &'a AtomicUsize,
    pub total_weight_scaled: usize,
    pub active_primes: &'a Arc<[AtomicU64]>,
    pub sigma_cache: &'a SigmaCache,
    pub reporter: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    pub max_idx_3: usize,
    pub max_idx_5: usize,
    pub lazy_cache: &'a crate::backbone::LazyFactorCache,
    pub backbone: &'a crate::backbone::SearchBackbone,
    pub trace_sink: Option<&'a crate::trace::TraceSink>,
    pub work_unit_id: usize,
    pub partition: crate::obstruction::Mod3Partition,
    pub shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
}

/// Typed outcome for lazy factorization failures in [`resolve_lazy_factors`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LazyFactorError {
    /// A prime factor is proven to be congruent to 5 or 7 modulo 8 (valid mathematical prune).
    Mod8Obstruction,
    /// An unresolved composite cofactor could not be completely factored (coverage gap).
    FactorizationIncomplete,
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
    crate::events::should_emit_rate_limited_telemetry(
        leaf_count,
        1024,
        last_telemetry,
        interval_ms,
        now_ms_fn,
    )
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
            sigma_chi16: crate::pruning_dispatch::chi16_of_sigma(comp.sigma).unwrap_or(0),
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
