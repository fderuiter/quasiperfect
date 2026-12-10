#[cfg(test)]
use crate::math_utils::SigmaCache;
#[cfg(test)]
use crate::schema_generated::Prefix;
#[cfg(test)]
use crate::types::{Int, PrimePower};
use crate::types::{Uint, UintExt};
#[cfg(test)]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(test)]
use std::sync::Arc;

use super::super::lean_callbacks::DfsContext;
use super::{check_and_evaluate_node, EvalContext, ExploreParams};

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
    _depth: usize,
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
    explore_prefix_with_shutdown(ExploreParams {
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
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        trace_sink: trace_sink.as_ref(),
        work_unit_id,
        partition,
        shutdown_flag: None,
    });
}

pub fn explore_prefix_with_shutdown(params: ExploreParams<'_>) {
    let undo_stride = params.curr.active_mask.len();
    let partition = params.partition;
    let start_bound = params.start_bound;
    let mut ctx = DfsContext {
        curr: params.curr,
        components: params.components,
        stop_threshold: params.stop_threshold,
        target_min: params.target_min,
        target_bound: params.target_bound,
        illegal_valuations: params.illegal_valuations,
        suffix_abundance: params.suffix_abundance,
        count: params.count,
        pruned_count: params.pruned_count,
        abundance_pruned: params.abundance_pruned,
        boundary_pruned: params.boundary_pruned,
        completed_weight_scaled: params.completed_weight_scaled,
        math_interruptions: params.math_interruptions,
        total_weight_scaled: params.total_weight_scaled,
        active_primes: params.active_primes,
        sigma_cache: params.sigma_cache,
        reporter: params.reporter,
        max_idx_3: params.max_idx_3,
        max_idx_5: params.max_idx_5,
        lazy_cache: params.lazy_cache,
        backbone: params.backbone,
        saved_states: Vec::with_capacity(64),
        undo_slab: vec![0u64; 64 * undo_stride],
        undo_stride,
        dyn_min_factors: 0,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink: params.trace_sink,
        start_bound: params.start_bound,
        end_bound: params.end_bound,
        work_unit_id: params.work_unit_id,
        step_counter: AtomicU64::new(0),
        shutdown_flag: params.shutdown_flag,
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
            if super::super::lean_callbacks::try_push_child(&mut ctx, current_i) {
                let eval_ctx = EvalContext::from_dfs_context(&ctx, trace_emitter);
                let should_explore = check_and_evaluate_node(ctx.curr, &eval_ctx);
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
            super::super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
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
            super::super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
        }
    } else {
        super::super::lean_callbacks::evaluate_omitted_tail(&mut ctx);
    }
}
