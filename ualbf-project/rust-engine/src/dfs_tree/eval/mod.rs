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
use crate::types::{Int, PrimePower, Uint};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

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
