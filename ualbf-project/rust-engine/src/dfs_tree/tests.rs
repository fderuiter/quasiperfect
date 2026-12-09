#[allow(unused_imports)]
use super::bounds::*;
#[allow(unused_imports)]
use super::eval::*;
#[allow(unused_imports)]
use super::lean_callbacks::*;
#[allow(unused_imports)]
use super::proof_tree::*;
use super::*;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

// -----------------------------------------------------------------------
// Test helpers
// -----------------------------------------------------------------------

fn make_prime_power(p: u64, val: u64, sigma: u64) -> PrimePower {
    PrimePower {
        p,
        two_e: 2,
        val: Uint::from_u64(val),
        sigma: Uint::from_u64(sigma),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: ((sigma as u128) << 64) / (val as u128).max(1),
    }
}

fn make_prefix(n_l: u64, s_l: u64, last_idx: usize) -> Prefix {
    Prefix {
        n_l: Uint::from_u64(n_l),
        s_l: Uint::from_u64(s_l),
        last_idx,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: (s_l % 24) as u32,
    }
}

fn make_active_primes() -> Arc<[AtomicU64]> {
    std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>()
}

fn make_lazy_cache(len: usize) -> crate::backbone::LazyFactorCache {
    let mut v = Vec::with_capacity(len);
    for _ in 0..len {
        let lock: std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>> =
            std::sync::OnceLock::new();
        // Pre-populate: needs_rho is empty so no FFI needed
        let _ = lock.set(Ok(vec![]));
        v.push(lock);
    }
    Arc::new(v)
}

// Construct a DfsContext with:
//   - `curr` pointing to a local Prefix
//   - `components` slice
//   - sensible defaults for all counters and optional fields
//
// The body closure receives a raw u64 pointer (as expected by the extern "C" functions).
// After each extern C call returns, the caller reads back state by re-dereferencing
// the same pointer. This avoids aliasing between a safe mutable reference and raw pointer.
//
// Usage: `with_dfs_ctx!(curr=..., ..., |ptr| { ... unsafe { (*ptr as *const DfsContext).curr ... } })`
macro_rules! with_dfs_ctx {
    (
        curr = $curr:expr,
        components = $comps:expr,
        target_bound = $tb:expr,
        max_idx_3 = $mi3:expr,
        max_idx_5 = $mi5:expr,
        saved_states = $ss:expr,
        $body:expr
    ) => {
        with_dfs_ctx!(
            curr = $curr,
            components = $comps,
            target_bound = $tb,
            max_idx_3 = $mi3,
            max_idx_5 = $mi5,
            saved_states = $ss,
            partition = crate::obstruction::Mod3Partition::DivisibleBy3,
            $body
        )
    };
    (
        curr = $curr:expr,
        components = $comps:expr,
        target_bound = $tb:expr,
        max_idx_3 = $mi3:expr,
        max_idx_5 = $mi5:expr,
        saved_states = $ss:expr,
        partition = $part:expr,
        $body:expr
    ) => {{
        crate::lean_ffi::initialize_lean_runtime();
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let boundary_pruned = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let stop_threshold = Uint::from_u128(u128::MAX);
        let target_min = Uint::from_u64(1);
        let lazy_cache = make_lazy_cache($comps.len());
        let backbone = crate::backbone::SearchBackbone::new($comps, &lazy_cache);
        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
        let illegal_valuations: Vec<(crate::types::Int, crate::types::Int)> = vec![];

        let mut ctx = DfsContext {
            start_bound: None,
            end_bound: None,
            curr: &mut $curr,
            components: $comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &$tb,
            illegal_valuations: &illegal_valuations,
            suffix_abundance: &suffix_abundance,
            count: &count,
            pruned_count: &pruned_count,
            abundance_pruned: &abundance_pruned,
            boundary_pruned: &boundary_pruned,
            completed_weight_scaled: &completed_weight_scaled,
            math_interruptions: &math_interruptions,
            total_weight_scaled: 1000,
            active_primes: &active_primes,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: $mi3,
            max_idx_5: $mi5,
            lazy_cache: &lazy_cache,
            backbone: &backbone,
            saved_states: $ss,
            dyn_min_factors: 7,
            should_explore_memo: false,
            trace_tx: None,
            trace_sink: None,
            work_unit_id: 0,
            step_counter: std::sync::atomic::AtomicU64::new(0),
            shutdown_flag: None,
            partition: $part,
        };

        // Pass the raw pointer only; the closure reads state back through the same pointer.
        let ctx_ptr = &mut ctx as *mut DfsContext as u64;
        $body(ctx_ptr)
    }};
}

/// Read a field from the DfsContext via DfsContextRef (for use after extern C calls).
fn ctx_n_l(ptr: u64) -> Uint {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .n_l()
}
fn ctx_s_l(ptr: u64) -> Uint {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .s_l()
}
fn ctx_last_idx(ptr: u64) -> usize {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .last_idx()
}
fn ctx_factors(ptr: u64) -> Vec<u64> {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .factors()
        .to_vec()
}
fn ctx_saved_states_len(ptr: u64) -> usize {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .saved_states_len()
}

#[test]
fn test_dfs_context_ref_validation() {
    // Null handle returns None
    assert!(DfsContextRef::from_handle(0).is_none());

    // Misaligned handle returns None
    assert!(DfsContextRef::from_handle(1).is_none());

    // Valid handle produces DfsContextRef with functional accessors
    let mut curr = make_prefix(10, 20, 2);
    curr.factors = vec![2, 5];
    let comps = vec![];
    let tb = Uint::from_u64(100);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            let ctx_ref = DfsContextRef::from_handle(ptr).expect("valid context ref");
            assert_eq!(ctx_ref.n_l(), Uint::from_u64(10));
            assert_eq!(ctx_ref.s_l(), Uint::from_u64(20));
            assert_eq!(ctx_ref.last_idx(), 2);
            assert_eq!(ctx_ref.factors(), &[2, 5]);
            assert_eq!(ctx_ref.saved_states_len(), 0);
        }
    );
}

// -----------------------------------------------------------------------
// Tests for rust_dfs_get_components_len
// -----------------------------------------------------------------------

#[test]
fn test_get_components_len_empty() {
    let mut curr = make_prefix(1, 1, 0);
    let comps: Vec<PrimePower> = vec![];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            assert_eq!(__rust_dfs_get_components_len(ptr), 0);
        }
    );
}

#[test]
fn test_get_components_len_three_components() {
    let mut curr = make_prefix(1, 1, 0);
    let comps = vec![
        make_prime_power(3, 9, 13),
        make_prime_power(5, 25, 31),
        make_prime_power(7, 49, 57),
    ];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 1,
        saved_states = vec![],
        |ptr| {
            assert_eq!(__rust_dfs_get_components_len(ptr), 3);
        }
    );
}

// -----------------------------------------------------------------------
// Tests for rust_dfs_get_curr_last_idx
// -----------------------------------------------------------------------

#[test]
fn test_get_curr_last_idx_zero() {
    let mut curr = make_prefix(1, 1, 0);
    let comps: Vec<PrimePower> = vec![];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            assert_eq!(__rust_dfs_get_curr_last_idx(ptr), 0);
        }
    );
}

#[test]
fn test_get_curr_last_idx_nonzero() {
    let mut curr = make_prefix(1, 1, 5);
    let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            assert_eq!(__rust_dfs_get_curr_last_idx(ptr), 5);
        }
    );
}

// -----------------------------------------------------------------------
// Tests for rust_dfs_get_prasad_sunitha_info
// -----------------------------------------------------------------------

#[test]
fn test_prasad_sunitha_info_no_factors_no_skip() {
    // factors = [], last_idx=0, max_idx_3=5, max_idx_5=5 => none skipped
    let mut curr = make_prefix(1, 1, 0);
    let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 5,
        max_idx_5 = 5,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_eq!(info & 1, 0, "should not contain 3");
            assert_eq!(info & 2, 0, "should not contain 5");
            assert_eq!(info & 4, 0, "should not have skipped 3");
            assert_eq!(info & 8, 0, "should not have skipped 5");
            assert_eq!(info, 0);
        }
    );
}

#[test]
fn test_prasad_sunitha_info_contains_3() {
    let mut curr = make_prefix(3, 4, 1);
    curr.factors = vec![3u64];
    let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 5,
        max_idx_5 = 5,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_ne!(info & 1, 0, "bit 0 should be set: contains 3");
            assert_eq!(info & 2, 0, "bit 1 should not be set: no 5");
        }
    );
}

#[test]
fn test_prasad_sunitha_info_contains_5() {
    let mut curr = make_prefix(5, 6, 1);
    curr.factors = vec![5u64];
    let comps: Vec<PrimePower> = vec![make_prime_power(5, 25, 31); 10];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 5,
        max_idx_5 = 5,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_eq!(info & 1, 0, "bit 0 should not be set: no 3");
            assert_ne!(info & 2, 0, "bit 1 should be set: contains 5");
        }
    );
}

#[test]
fn test_prasad_sunitha_info_skipped_3() {
    // last_idx=6 > max_idx_3=5 => bit 2 set; last_idx=6 <= max_idx_5=9 => bit 3 not set
    let mut curr = make_prefix(1, 1, 6);
    let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 10];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 5,
        max_idx_5 = 9,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_ne!(info & 4, 0, "bit 2 should be set: skipped 3");
            assert_eq!(info & 8, 0, "bit 3 should not be set: not skipped 5");
        }
    );
}

#[test]
fn test_prasad_sunitha_info_skipped_5() {
    // last_idx=10 > max_idx_3=3 and last_idx=10 > max_idx_5=9
    let mut curr = make_prefix(1, 1, 10);
    let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 15];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 3,
        max_idx_5 = 9,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_ne!(
                info & 4,
                0,
                "bit 2 should be set: skipped 3 (last_idx=10 > 3)"
            );
            assert_ne!(
                info & 8,
                0,
                "bit 3 should be set: skipped 5 (last_idx=10 > 9)"
            );
        }
    );
}

#[test]
fn test_prasad_sunitha_info_all_bits() {
    // factors=[3,5], last_idx=10 > max_idx_3=5, last_idx=10 > max_idx_5=9
    let mut curr = make_prefix(15, 24, 10);
    curr.factors = vec![3u64, 5u64];
    let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 15];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 5,
        max_idx_5 = 9,
        saved_states = vec![],
        |ptr| {
            let info = __rust_dfs_get_prasad_sunitha_info(ptr);
            assert_ne!(info & 1, 0, "bit 0: contains 3");
            assert_ne!(info & 2, 0, "bit 1: contains 5");
            assert_ne!(info & 4, 0, "bit 2: skipped 3");
            assert_ne!(info & 8, 0, "bit 3: skipped 5");
            assert_eq!(info, 15);
        }
    );
}

// -----------------------------------------------------------------------
// Tests for rust_dfs_try_push
// -----------------------------------------------------------------------

#[test]
fn test_try_push_success_updates_state() {
    let mut curr = make_prefix(1, 1, 0);
    let p7 = make_prime_power(7, 49, 57); // val=49, sigma=57
    let comps = vec![p7];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(pushed, "should push successfully");
            // n_l updated to 1 * 49 = 49
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
            // s_l updated to 1 * 57 = 57
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(57));
            // last_idx updated to 1
            assert_eq!(ctx_last_idx(ptr), 1);
            // factor 7 added
            assert!(ctx_factors(ptr).contains(&7));
            // saved state preserved
            assert_eq!(ctx_saved_states_len(ptr), 1);
        }
    );
}

#[test]
fn test_try_push_handles_sigma_overflow_conservatively() {
    let mut curr = make_prefix(1, 1, 0);
    curr.s_l = Uint::MAX;
    let p7 = make_prime_power(7, 49, 57); // val=49, sigma=57
    let comps = vec![p7];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            let ctx_ref = DfsContextRef::from_handle(ptr).expect("valid handle");
            let initial_interruptions =
                ctx_ref.get_ref().math_interruptions.load(Ordering::Relaxed);
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(
                !pushed,
                "__rust_dfs_try_push must return false when s_l overflows"
            );
            assert_eq!(
                ctx_n_l(ptr),
                Uint::from_u64(1),
                "n_l must remain unchanged on s_l overflow"
            );
            assert_eq!(
                ctx_s_l(ptr),
                Uint::MAX,
                "s_l must remain unchanged on s_l overflow"
            );
            assert!(
                ctx_ref.get_ref().curr.factors.is_empty(),
                "factors must remain unchanged on s_l overflow"
            );
            assert_eq!(
                ctx_saved_states_len(ptr),
                0,
                "saved_states must remain unchanged on s_l overflow"
            );
            let final_interruptions = ctx_ref.get_ref().math_interruptions.load(Ordering::Relaxed);
            assert_eq!(
                final_interruptions,
                initial_interruptions + 1,
                "math_interruptions must be incremented on s_l overflow"
            );
        }
    );
}

#[test]
fn test_try_push_fails_duplicate_factor() {
    let mut curr = make_prefix(7, 8, 1);
    curr.factors = vec![7u64]; // 7 already in factors
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p7];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(!pushed, "should fail: 7 already in factors");
            // State should be unchanged
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(7));
            assert_eq!(ctx_saved_states_len(ptr), 0);
        }
    );
}

#[test]
fn test_try_push_fails_exceeds_target_bound() {
    // target_bound=10, val=49 => 1*49 > 10 => fails
    let mut curr = make_prefix(1, 1, 0);
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p7];
    let tb = Uint::from_u64(10); // tight bound
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(!pushed, "should fail: would exceed target_bound");
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be unchanged");
            assert_eq!(ctx_saved_states_len(ptr), 0);
        }
    );
}

#[test]
fn test_try_push_succeeds_at_exact_bound() {
    // n_l=1, val=49, bound=49 => 1*49 <= 49 => success
    let mut curr = make_prefix(1, 1, 0);
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p7];
    let tb = Uint::from_u64(49);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(pushed, "n_l * val == bound should succeed (<=)");
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
        }
    );
}

#[test]
fn test_try_push_range_pruned_boundary_counter() {
    let mut curr = make_prefix(1, 1, 0);
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p7];
    let tb = Uint::from_u64(100);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| unsafe {
            // Set start_bound to something larger, e.g., [11]
            let start_bound_data = vec![11];
            (*(ptr as *mut DfsContext)).start_bound = Some(&start_bound_data);

            // Assert that try_push returns false due to boundary pruning
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(!pushed);

            // Assert that the boundary_pruned counter was incremented to 1
            assert_eq!(
                DfsContextRef::from_handle(ptr)
                    .unwrap()
                    .get_ref()
                    .boundary_pruned
                    .load(Ordering::Relaxed),
                1
            );
        }
    );
}

// -----------------------------------------------------------------------
// Tests for rust_dfs_pop
// -----------------------------------------------------------------------

#[test]
fn test_pop_restores_saved_state() {
    let mut curr = make_prefix(1, 1, 0);
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p7];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            // Push to mutate state
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(pushed);
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
            assert_eq!(ctx_last_idx(ptr), 1);

            // Pop should restore
            __rust_dfs_pop(ptr);
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be restored");
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(1), "s_l should be restored");
            assert_eq!(ctx_last_idx(ptr), 0, "last_idx should be restored");
            assert!(!ctx_factors(ptr).contains(&7), "factor 7 should be removed");
            assert_eq!(
                ctx_saved_states_len(ptr),
                0,
                "saved_states should be empty after pop"
            );
        }
    );
}

#[test]
fn test_pop_on_empty_stack_is_noop() {
    let mut curr = make_prefix(42, 50, 3);
    curr.factors = vec![3u64, 5u64];
    let comps = vec![make_prime_power(7, 49, 57)];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 0,
        saved_states = vec![],
        |ptr| {
            // Pop on empty saved_states should do nothing
            __rust_dfs_pop(ptr);
            // State unchanged
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(42));
            assert_eq!(ctx_last_idx(ptr), 3);
            assert_eq!(ctx_factors(ptr), vec![3u64, 5u64]);
        }
    );
}

#[test]
fn test_push_pop_roundtrip_multiple_times() {
    let mut curr = make_prefix(1, 1, 0);
    let p3 = make_prime_power(3, 9, 13);
    let p5 = make_prime_power(5, 25, 31);
    let comps = vec![p3, p5];
    let tb = Uint::from_u128(u128::MAX);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 1,
        saved_states = vec![],
        |ptr| {
            // Push p3 (index 0)
            assert!(__rust_dfs_try_push(ptr, 0));
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(9));
            assert_eq!(ctx_factors(ptr), vec![3u64]);

            // Push p5 (index 1)
            assert!(__rust_dfs_try_push(ptr, 1));
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(9 * 25));
            assert_eq!(ctx_factors(ptr), vec![3u64, 5u64]);
            assert_eq!(ctx_saved_states_len(ptr), 2);

            // Pop p5
            __rust_dfs_pop(ptr);
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(9));
            assert_eq!(ctx_factors(ptr), vec![3u64]);

            // Pop p3
            __rust_dfs_pop(ptr);
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(1));
            assert_eq!(ctx_factors(ptr), vec![] as Vec<u64>);
            assert_eq!(ctx_saved_states_len(ptr), 0);
        }
    );
}

// -----------------------------------------------------------------------
// FFI bound tests (merged from PR branch)
// -----------------------------------------------------------------------

/// get_min_prime_factors must return a positive (non-zero) value.
/// The OnceLock is lazily populated from the FFI on first call and
/// the same value is returned on every subsequent call.
#[test]
fn test_get_min_prime_factors_nonzero() {
    crate::lean_ffi::initialize_lean_runtime();
    let value = get_min_prime_factors();
    assert!(
        value > 0,
        "get_min_prime_factors must be positive, got {}",
        value
    );
}

/// get_prasad_sunitha_bound must return a positive (non-zero) value.
#[test]
fn test_get_prasad_sunitha_bound_nonzero() {
    crate::lean_ffi::initialize_lean_runtime();
    let value = get_prasad_sunitha_bound();
    assert!(
        value > 0,
        "get_prasad_sunitha_bound must be positive, got {}",
        value
    );
}

/// The Prasad-Sunitha bound must be strictly greater than the baseline minimum
/// prime factor count.  This invariant is required by the mathematical proof:
/// excluding 3 and 5 forces a higher minimum dimension.
#[test]
fn test_prasad_sunitha_bound_greater_than_min_prime_factors() {
    crate::lean_ffi::initialize_lean_runtime();
    let min_pf = get_min_prime_factors();
    let ps = get_prasad_sunitha_bound();
    assert!(
        ps > min_pf,
        "prasad_sunitha_bound ({}) must exceed get_min_prime_factors ({})",
        ps,
        min_pf
    );
}

/// Repeated calls to get_min_prime_factors must return the same value because the
/// underlying OnceLock is initialised at most once and the FFI export is constant.
#[test]
fn test_get_min_prime_factors_consistent_across_calls() {
    crate::lean_ffi::initialize_lean_runtime();
    let a = get_min_prime_factors();
    let b = get_min_prime_factors();
    assert_eq!(a, b, "get_min_prime_factors must be idempotent");
}

/// Repeated calls to get_prasad_sunitha_bound must return the same value.
#[test]
fn test_get_prasad_sunitha_bound_consistent_across_calls() {
    crate::lean_ffi::initialize_lean_runtime();
    let a = get_prasad_sunitha_bound();
    let b = get_prasad_sunitha_bound();
    assert_eq!(a, b, "get_prasad_sunitha_bound must be idempotent");
}

/// Repeated calls to get_div_5_coprime_3_bound must return the same value.
#[test]
fn test_get_div_5_coprime_3_bound_consistent_across_calls() {
    crate::lean_ffi::initialize_lean_runtime();
    let a = get_div_5_coprime_3_bound();
    let b = get_div_5_coprime_3_bound();
    assert_eq!(a, b, "get_div_5_coprime_3_bound must be idempotent");
}

/// The Lean FFI exports the baseline minimum prime factors. This test verifies
/// the value propagates correctly through the OnceLock layer.
#[test]
fn test_get_min_prime_factors_matches_ffi_value() {
    crate::lean_ffi::initialize_lean_runtime();
    let value = get_min_prime_factors();
    let ffi_value = crate::lean_ffi::get_baseline_min_prime_factors();
    assert_eq!(
        value, ffi_value,
        "dfs_tree::get_min_prime_factors ({}) must equal lean_ffi::get_baseline_min_prime_factors ({})",
        value, ffi_value
    );
}

/// The Lean FFI exports the Prasad-Sunitha bound.
/// This test verifies the value propagates correctly through the OnceLock layer.
#[test]
fn test_get_prasad_sunitha_bound_matches_ffi_value() {
    crate::lean_ffi::initialize_lean_runtime();
    let value = get_prasad_sunitha_bound();
    let ffi_value = crate::lean_ffi::get_prasad_sunitha_bound();
    assert_eq!(
        value, ffi_value,
        "dfs_tree::get_prasad_sunitha_bound ({}) must equal lean_ffi::get_prasad_sunitha_bound ({})",
        value, ffi_value
    );
}

/// The Lean FFI exports the div-5-coprime-3 bound.
/// This test verifies the value propagates correctly through the OnceLock layer.
#[test]
fn test_get_div_5_coprime_3_bound_matches_ffi_value() {
    crate::lean_ffi::initialize_lean_runtime();
    let value = get_div_5_coprime_3_bound();
    let ffi_value = crate::lean_ffi::get_div_5_coprime_3_bound();
    assert_eq!(
        value, ffi_value,
        "dfs_tree::get_div_5_coprime_3_bound ({}) must equal lean_ffi::get_div_5_coprime_3_bound ({})",
        value, ffi_value
    );
}

/// Boundary / regression check: the baseline must be at least 1 and must not
/// exceed the Prasad-Sunitha bound.
#[test]
fn test_bounds_sanity_range() {
    crate::lean_ffi::initialize_lean_runtime();
    let min_pf = get_min_prime_factors();
    let ps = get_prasad_sunitha_bound();
    assert!(min_pf >= 1, "baseline min prime factors must be >= 1");
    assert!(ps >= 2, "Prasad-Sunitha bound must be >= 2");
    assert!(
        ps > min_pf,
        "Prasad-Sunitha bound must strictly exceed baseline"
    );
}

#[test]
fn test_resolve_lazy_factors_gatekeeper() {
    crate::lean_ffi::initialize_lean_runtime();

    // 1. Fully factored valid remainder: 9 and 17
    let comp1 = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![Uint::from_u64(9), Uint::from_u64(17)],
        abundance_fp: 0,
    };
    let slot1 = std::sync::OnceLock::new();
    let res1 = resolve_lazy_factors(&comp1, &slot1);
    assert!(res1.is_ok());
    let factors1 = res1.unwrap();
    assert_eq!(
        factors1,
        vec![Uint::from_u64(3), Uint::from_u64(3), Uint::from_u64(17)]
    );

    // 2. Contains invalid prime remainder congruent to 5 mod 8
    let comp2 = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![Uint::from_u64(5)],
        abundance_fp: 0,
    };
    let slot2 = std::sync::OnceLock::new();
    let res2 = resolve_lazy_factors(&comp2, &slot2);
    assert_eq!(res2, Err(LazyFactorError::Mod8Obstruction));

    // 3. Composite with small mod-8-obstructed factor (10000001200000027 = 149 * 643 * 155521 * 671141, 149 ≡ 5 mod 8)
    let comp3 = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![Uint::from_u128(10000001200000027)],
        abundance_fp: 0,
    };
    let slot3 = std::sync::OnceLock::new();
    let res3 = resolve_lazy_factors(&comp3, &slot3);
    assert_eq!(res3, Err(LazyFactorError::Mod8Obstruction));

    // 4. Unresolved >256-bit composite cofactor that rho_factor_u256 cannot factor
    // Since it is composite, verified_is_prime rejects it as FactorizationIncomplete.
    let half = (Uint::one() << 128) + Uint::from_u64(1);
    let unresolved_composite = half * half;
    let comp4 = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![unresolved_composite],
        abundance_fp: 0,
    };
    let slot4 = std::sync::OnceLock::new();
    let res4 = resolve_lazy_factors(&comp4, &slot4);
    assert_eq!(res4, Err(LazyFactorError::FactorizationIncomplete));
}

fn run_try_push_with_fresh_lazy_cache(comp: PrimePower) -> (bool, usize, Uint, Uint, usize) {
    crate::lean_ffi::initialize_lean_runtime();
    let mut curr = make_prefix(1, 1, 0);
    let comps = vec![comp];
    let tb = Uint::from_u128(u128::MAX);
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(vec![std::sync::OnceLock::new()]);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u64(1);
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let illegal_valuations: Vec<(crate::types::Int, crate::types::Int)> = vec![];

    let mut dfs_ctx = DfsContext {
        start_bound: None,
        end_bound: None,
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &tb,
        illegal_valuations: &illegal_valuations,
        suffix_abundance: &suffix_abundance,
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1000,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        saved_states: vec![],
        dyn_min_factors: 7,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink: None,
        work_unit_id: 0,
        step_counter: std::sync::atomic::AtomicU64::new(0),
        shutdown_flag: None,
    };

    let ptr = &mut dfs_ctx as *mut DfsContext as u64;
    let pushed = __rust_dfs_try_push(ptr, 0);
    (
        pushed,
        math_interruptions.load(Ordering::Relaxed),
        dfs_ctx.curr.n_l,
        dfs_ctx.curr.s_l,
        dfs_ctx.saved_states.len(),
    )
}

#[test]
fn test_try_push_prunes_mod8_obstruction_without_interruption() {
    let obstructed_comp = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![Uint::from_u64(5)],
        abundance_fp: 0,
    };
    let (pushed, interruptions, n_l, s_l, saved_len) =
        run_try_push_with_fresh_lazy_cache(obstructed_comp);
    assert!(
        !pushed,
        "__rust_dfs_try_push must return false on Mod8Obstruction"
    );
    assert_eq!(
        interruptions, 0,
        "Mod8Obstruction is a proven prune and must not increment math_interruptions"
    );
    assert_eq!(n_l, Uint::from_u64(1));
    assert_eq!(s_l, Uint::from_u64(1));
    assert_eq!(saved_len, 0);
}

#[test]
fn test_try_push_records_interruption_on_incomplete_factorization() {
    let half = (Uint::one() << 128) + Uint::from_u64(1);
    let unresolved_composite = half * half;
    let incomplete_comp = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(57),
        sigma_factors: vec![],
        needs_rho: vec![unresolved_composite],
        abundance_fp: 0,
    };
    let (pushed, interruptions, n_l, s_l, saved_len) =
        run_try_push_with_fresh_lazy_cache(incomplete_comp);
    assert!(
        !pushed,
        "__rust_dfs_try_push must return false on FactorizationIncomplete"
    );
    assert_eq!(
        interruptions, 1,
        "FactorizationIncomplete must increment math_interruptions"
    );
    assert_eq!(n_l, Uint::from_u64(1));
    assert_eq!(s_l, Uint::from_u64(1));
    assert_eq!(saved_len, 0);
}

#[test]
fn test_try_push_fails_exceeds_conjectural_limit() {
    if crate::lean_ffi::is_conjectural_active() {
        let mut curr = make_prefix(1, 1, 0);
        let p_large = PrimePower {
            p: 11,
            two_e: 2,
            val: Uint::from_u64(10).pow(31),
            sigma: Uint::from_u64(1),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comps2 = vec![p_large];
        let tb = Uint::from_u64(10).pow(43); // standard target bound
        with_dfs_ctx!(
            curr = curr,
            components = &comps2,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(
                    !pushed,
                    "should fail: 10^31 exceeds conjectural limit 10^30"
                );
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be unchanged");
            }
        );
    }
}

fn make_test_prime_power(p: u64, two_e: u32) -> PrimePower {
    let mut val = 1u128;
    for _ in 0..two_e {
        val = val.saturating_mul(p as u128);
    }
    let mut sigma = 0u128;
    let mut current_pow = 1u128;
    for _ in 0..=two_e {
        sigma = sigma.saturating_add(current_pow);
        current_pow = current_pow.saturating_mul(p as u128);
    }
    let abundance_fp = (sigma << 64).checked_div(val).unwrap_or(1u128 << 64);
    PrimePower {
        p,
        two_e,
        val: Uint::from_u128(val),
        sigma: Uint::from_u128(sigma),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp,
    }
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(1000))]
    #[test]
    fn test_collector_permutations_proptest(
        ref prime_bases in proptest::collection::vec(2u64..100u64, 2..10),
        ref indices in proptest::collection::vec(0usize..100usize, 5..30)
    ) {
        let mut bases = prime_bases.clone();
        bases.sort_unstable();
        bases.dedup();
        if bases.is_empty() {
            return Ok(());
        }

        let mut pool = Vec::new();
        for &p in &bases {
            for exponent in [2u32, 4u32, 6u32] {
                pool.push(make_test_prime_power(p, exponent));
            }
        }

        let mut components = Vec::new();
        for &idx in indices {
            let pool_idx = idx % pool.len();
            components.push(pool[pool_idx].clone());
        }

        let mut expected_max_powers = std::collections::HashMap::new();
        for comp in &components {
            let entry = expected_max_powers.entry(comp.p).or_insert(comp.clone());
            if comp.two_e > entry.two_e {
                *entry = comp.clone();
            }
        }

        let mut collector = SuffixPrimeCollector::new();
        let mut mask = vec![0u64; components.len().div_ceil(64)];
        for i in 0..components.len() {
            mask[i / 64] |= 1 << (i % 64);
        }

        collector.collect_from_mask(&mask, 0, &components);

        assert_eq!(collector.unique_primes.len(), expected_max_powers.len());
        for entry in &collector.unique_primes {
            let expected = expected_max_powers.get(&entry.p).expect("Prime base should be in expected");
            assert_eq!(entry.two_e, expected.two_e);
            assert_eq!(entry.abundance_fp, expected.abundance_fp);
        }

        let mut distinct_components = Vec::new();
        for &p in &bases {
            distinct_components.push(make_test_prime_power(p, 2));
        }
        distinct_components.sort_by_key(|a| std::cmp::Reverse(a.abundance_fp));

        let mut dist_mask = vec![0u64; distinct_components.len().div_ceil(64)];
        for i in 0..distinct_components.len() {
            dist_mask[i / 64] |= 1 << (i % 64);
        }

        let mut col_new = SuffixPrimeCollector::new();
        col_new.collect_from_mask(&dist_mask, 0, &distinct_components);
        let abundances_new = col_new.get_abundances_sorted_descending();

        let mut abundances_legacy = smallvec::SmallVec::<[u128; 32]>::new();
        let mut current_p = 0;
        let mut current_best = 1u128 << 64;
        for comp in &distinct_components {
            if comp.p != current_p {
                if current_p != 0 && current_best > (1u128 << 64) {
                    abundances_legacy.push(current_best);
                }
                current_p = comp.p;
                current_best = 1u128 << 64;
            }
            if comp.abundance_fp > current_best {
                current_best = comp.abundance_fp;
            }
        }
        if current_p != 0 && current_best > (1u128 << 64) {
            abundances_legacy.push(current_best);
        }

        assert_eq!(abundances_new, abundances_legacy);
    }
}

#[test]
fn test_touchard_dynamic_reachability_combining_9_and_19() {
    crate::lean_ffi::initialize_lean_runtime();
    let comp1 = make_prime_power(7, 49, 57);
    let comp2 = make_prime_power(19, 1000, 1123);
    let mut comps = vec![comp1, comp2];
    for i in 0..8 {
        comps.push(make_prime_power(101 + i, 100, 115));
    }

    let mut curr = make_prefix(1, 1, 0);
    curr.active_mask = vec![0x3FFu64].into(); // bits 0 to 9 set

    let tb = Uint::from_u128(u128::MAX);

    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 100,
        max_idx_5 = 100,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            let pushed1 = __rust_dfs_try_push(ptr, 0);
            assert!(pushed1, "Pushing residue 9 component should succeed");
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(57));

            let should_explore1 = __rust_dfs_check_evaluate(ptr, 7);
            assert!(
                should_explore1,
                "Combined state with residue 9 should be dynamically reachable and not pruned"
            );

            let pushed2 = __rust_dfs_try_push(ptr, 1);
            assert!(pushed2, "Pushing residue 19 component should succeed");
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(49 * 1000));
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(57 * 1123));

            let should_explore2 = __rust_dfs_check_evaluate(ptr, 7);
            assert!(should_explore2, "Combined state with residue 9 and 19 should be dynamically reachable and not pruned");
        }
    );
}

#[test]
fn test_touchard_dynamic_reachability_prunes_invalid_even_residues() {
    crate::lean_ffi::initialize_lean_runtime();
    let comp_even = make_prime_power(2, 4, 2);
    let mut comps = vec![comp_even];
    for i in 0..9 {
        comps.push(make_prime_power(101 + i, 100, 115));
    }

    let mut curr = make_prefix(1, 1, 0);
    curr.active_mask = vec![0x3FFu64].into(); // bits 0 to 9 set

    let tb = Uint::from_u128(u128::MAX);

    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 100,
        max_idx_5 = 100,
        saved_states = vec![],
        partition = crate::obstruction::Mod3Partition::CoprimeTo3,
        |ptr| {
            let pushed = __rust_dfs_try_push(ptr, 0);
            assert!(pushed, "Pushing comp_even should succeed");
            assert_eq!(ctx_n_l(ptr), Uint::from_u64(4));
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(2));

            let should_explore = __rust_dfs_check_evaluate(ptr, 7);
            assert!(
                !should_explore,
                "Combined state with even modular residue should be dynamically pruned"
            );

            assert_eq!(
                DfsContextRef::from_handle(ptr)
                    .unwrap()
                    .get_ref()
                    .abundance_pruned
                    .load(Ordering::Relaxed),
                1
            );
        }
    );
}

#[test]
fn test_touchard_reachability_pure_mode_fallback() {
    crate::lean_ffi::initialize_lean_runtime();
    let comp_even = make_prime_power(2, 4, 2);
    let mut comps = vec![comp_even];
    for i in 0..9 {
        comps.push(make_prime_power(101 + i, 100, 115));
    }

    let active_mask = vec![0x3FFu64];
    let result_unverified = crate::pruning_dispatch::dispatch_touchard_reachability_check_internal(
        2,
        &active_mask,
        0,
        &comps,
        false,
    );

    if crate::policy::get_proof_mode() == "pure" {
        assert!(
            !result_unverified,
            "In pure proof mode, unverified Touchard reachability must fall back to non-pruning exploration"
        );
    } else {
        assert!(
            result_unverified,
            "In axiomatic mode, Touchard reachability prunes invalid even residues"
        );
    }
}

#[test]
fn test_refactored_boolean_bounds_selection() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    std::env::remove_var("UALBF_PROOF_MODE");
    crate::lean_ffi::initialize_lean_runtime();
    // Setup a set of components that are not even
    let mut comps = vec![];
    for i in 0..10 {
        comps.push(make_prime_power(101 + i, 100, 110));
    }

    // Choose target_bound so analytic max_allowed_universe = 6 (< baseline 9, 11, 15)
    // for n_l = 25 and 6 remaining components of n = 100 (25 * 100^6 = 2.5e13).
    let tb = Uint::from_u128(25_000_000_000_001);

    // Case 1: factor 3 is starved, factor 5 is absent but NOT starved.
    // max_idx_3 = 2, max_idx_5 = 10.
    // If last_idx = 4, then last_idx (4) > max_idx_3 (2) => starved.
    // And last_idx (4) <= max_idx_5 (10) => NOT starved.
    // Since factors are empty, 5 is absent.
    // Thus, the Hagis-Cohen bound of 11 should be used.
    let mut curr = make_prefix(25, 27, 4);
    curr.active_mask = vec![0x3FF; 1].into(); // All active up to index 9
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 2,
        max_idx_5 = 10,
        saved_states = vec![],
        |ptr| {
            let (tx, rx) = crossbeam_channel::unbounded();
            unsafe {
                let ctx = &mut *(ptr as *mut DfsContext);
                ctx.trace_tx = Some(tx);
                let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                // Since remaining factors count (length) is short (factors is empty, so len=0),
                // it should be pruned because 0 < DIV_5_COPRIME_3_BOUND.
                assert!(!should_explore);
                if let Ok(event) = rx.try_recv() {
                    match event.reason {
                        crate::trace::PruneReason::MinFactors {
                            dynamic_min_factors,
                            ..
                        } => {
                            assert_eq!(
                                dynamic_min_factors,
                                crate::manifest_constants::DIV_5_COPRIME_3_BOUND as usize,
                                "Expected the div-5/coprime-3 manifest bound when factor 3 is starved"
                            );
                            assert_eq!(
                                event.verification_status,
                                "lean: UALBF.Engine.coprime_3_component_bound_qpn"
                            );
                        }
                        crate::trace::PruneReason::TargetBound => {
                            panic!("Case 1: Pruned by TargetBound")
                        }
                        crate::trace::PruneReason::CdgForcedCascade { .. } => {
                            panic!("Case 1: Pruned by CdgForcedCascade")
                        }
                        crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                            panic!("Case 1: Pruned by UnconditionalStarvation")
                        }
                        crate::trace::PruneReason::OverflowKill { .. } => {
                            panic!("Case 1: Pruned by OverflowKill")
                        }
                        crate::trace::PruneReason::EulerCeiling { .. } => {
                            panic!("Case 1: Pruned by EulerCeiling")
                        }
                        crate::trace::PruneReason::DynamicStarvation { .. } => {
                            panic!("Case 1: Pruned by DynamicStarvation")
                        }
                        crate::trace::PruneReason::Raycast => {
                            panic!("Case 1: Pruned by Raycast")
                        }
                        crate::trace::PruneReason::Touchard { .. } => {
                            panic!("Case 1: Pruned by Touchard")
                        }
                        crate::trace::PruneReason::Lll { .. } => {
                            panic!("Case 1: Pruned by Lll")
                        }
                        crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                            panic!("Case 1: Pruned by StaticComponentObstruction")
                        }
                        crate::trace::PruneReason::Mod3Reachability { .. } => {
                            panic!("Case 1: Pruned by Mod3Reachability")
                        }
                        crate::trace::PruneReason::OmittedTailStarvation { .. }
                        | crate::trace::PruneReason::OmittedTailMinFactors { .. }
                        | crate::trace::PruneReason::OmittedTailRaycast { .. } => {
                            panic!("Case 1: Pruned by OmittedTail")
                        }
                    }
                } else {
                    panic!("Expected a trace event to be emitted in Case 1");
                }
            }
        }
    );

    // Case 2: both factor 3 and factor 5 are starved.
    // max_idx_3 = 2, max_idx_5 = 3.
    // If last_idx = 4, then last_idx (4) > max_idx_3 (2) => starved.
    // And last_idx (4) > max_idx_5 (3) => starved.
    // Thus, Prasad-Sunitha bound of 15 should be used.
    let mut curr = make_prefix(25, 27, 4);
    curr.active_mask = vec![0x3FF; 1].into();
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 2,
        max_idx_5 = 3,
        saved_states = vec![],
        |ptr| {
            let (tx, rx) = crossbeam_channel::unbounded();
            unsafe {
                let ctx = &mut *(ptr as *mut DfsContext);
                ctx.trace_tx = Some(tx);
                let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                assert!(!should_explore);
                if let Ok(event) = rx.try_recv() {
                    match event.reason {
                        crate::trace::PruneReason::MinFactors {
                            dynamic_min_factors,
                            ..
                        } => {
                            assert_eq!(dynamic_min_factors, 15, "Expected Prasad-Sunitha bound of 15 when both factor 3 and 5 are starved");
                            assert_eq!(
                                event.verification_status,
                                "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
                            );
                        }
                        crate::trace::PruneReason::TargetBound => {
                            panic!("Case 2: Pruned by TargetBound")
                        }
                        crate::trace::PruneReason::CdgForcedCascade { .. } => {
                            panic!("Case 2: Pruned by CdgForcedCascade")
                        }
                        crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                            panic!("Case 2: Pruned by UnconditionalStarvation")
                        }
                        crate::trace::PruneReason::OverflowKill { .. } => {
                            panic!("Case 2: Pruned by OverflowKill")
                        }
                        crate::trace::PruneReason::EulerCeiling { .. } => {
                            panic!("Case 2: Pruned by EulerCeiling")
                        }
                        crate::trace::PruneReason::DynamicStarvation { .. } => {
                            panic!("Case 2: Pruned by DynamicStarvation")
                        }
                        crate::trace::PruneReason::Raycast => {
                            panic!("Case 2: Pruned by Raycast")
                        }
                        crate::trace::PruneReason::Touchard { .. } => {
                            panic!("Case 2: Pruned by Touchard")
                        }
                        crate::trace::PruneReason::Lll { .. } => {
                            panic!("Case 2: Pruned by Lll")
                        }
                        crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                            panic!("Case 2: Pruned by StaticComponentObstruction")
                        }
                        crate::trace::PruneReason::Mod3Reachability { .. } => {
                            panic!("Case 2: Pruned by Mod3Reachability")
                        }
                        crate::trace::PruneReason::OmittedTailStarvation { .. }
                        | crate::trace::PruneReason::OmittedTailMinFactors { .. }
                        | crate::trace::PruneReason::OmittedTailRaycast { .. } => {
                            panic!("Case 2: Pruned by OmittedTail")
                        }
                    }
                } else {
                    panic!("Expected a trace event to be emitted in Case 2");
                }
            }
        }
    );

    // Case 3: neither is starved.
    // max_idx_3 = 10, max_idx_5 = 10.
    // If last_idx = 4, then last_idx (4) <= max_idx_3 (10) => NOT starved.
    // And last_idx (4) <= max_idx_5 (10) => NOT starved.
    // Thus, baseline min factor (9) should be used.
    let mut curr = make_prefix(25, 27, 4);
    curr.active_mask = vec![0x3FF; 1].into();
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 10,
        max_idx_5 = 10,
        saved_states = vec![],
        |ptr| {
            let (tx, rx) = crossbeam_channel::unbounded();
            unsafe {
                let ctx = &mut *(ptr as *mut DfsContext);
                ctx.trace_tx = Some(tx);
                let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                assert!(!should_explore);
                if let Ok(event) = rx.try_recv() {
                    match event.reason {
                        crate::trace::PruneReason::MinFactors {
                            dynamic_min_factors,
                            ..
                        } => {
                            let expected_baseline = get_min_prime_factors();
                            assert_eq!(dynamic_min_factors, expected_baseline, "Expected baseline bound of {} when neither factor 3 nor 5 is starved", expected_baseline);
                            assert_eq!(
                                event.verification_status,
                                "lean: UALBF.Engine.baseline_component_bound_qpn"
                            );
                        }
                        crate::trace::PruneReason::TargetBound => {
                            panic!("Case 3: Pruned by TargetBound")
                        }
                        crate::trace::PruneReason::CdgForcedCascade { .. } => {
                            panic!("Case 3: Pruned by CdgForcedCascade")
                        }
                        crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                            panic!("Case 3: Pruned by UnconditionalStarvation")
                        }
                        crate::trace::PruneReason::OverflowKill { .. } => {
                            panic!("Case 3: Pruned by OverflowKill")
                        }
                        crate::trace::PruneReason::EulerCeiling { .. } => {
                            panic!("Case 3: Pruned by EulerCeiling")
                        }
                        crate::trace::PruneReason::DynamicStarvation { .. } => {
                            panic!("Case 3: Pruned by DynamicStarvation")
                        }
                        crate::trace::PruneReason::Raycast => {
                            panic!("Case 3: Pruned by Raycast")
                        }
                        crate::trace::PruneReason::Touchard { .. } => {
                            panic!("Case 3: Pruned by Touchard")
                        }
                        crate::trace::PruneReason::Lll { .. } => {
                            panic!("Case 3: Pruned by Lll")
                        }
                        crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                            panic!("Case 3: Pruned by StaticComponentObstruction")
                        }
                        crate::trace::PruneReason::Mod3Reachability { .. } => {
                            panic!("Case 3: Pruned by Mod3Reachability")
                        }
                        crate::trace::PruneReason::OmittedTailStarvation { .. }
                        | crate::trace::PruneReason::OmittedTailMinFactors { .. }
                        | crate::trace::PruneReason::OmittedTailRaycast { .. } => {
                            panic!("Case 3: Pruned by OmittedTail")
                        }
                    }
                } else {
                    panic!("Expected a trace event to be emitted in Case 3");
                }
            }
        }
    );
}

#[test]
fn test_dfs_context_ref_methods() {
    let comps = vec![];
    let mut curr = make_prefix(25, 27, 4);
    curr.active_mask = vec![0b1111].into();
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = Uint::from_u64(1000),
        max_idx_3 = usize::MAX,
        max_idx_5 = usize::MAX,
        saved_states = vec![],
        |ptr| {
            let mut ctx_ref = DfsContextRef::from_handle(ptr).expect("Valid handle");
            assert_eq!(ctx_ref.last_idx(), 4);
            assert_eq!(ctx_ref.n_l(), Uint::from_u64(25));
            assert_eq!(ctx_ref.s_l(), Uint::from_u64(27));
            assert_eq!(ctx_ref.factors(), &[] as &[u64]);
            assert_eq!(ctx_ref.saved_states_len(), 0);
            assert_eq!(ctx_ref.bit_set().blocks, vec![0b1111]);

            let mut diff = smallvec::SmallVec::new();
            ctx_ref.intersect_bit_set(&[0b0011], &mut diff);
            assert_eq!(ctx_ref.bit_set().blocks, vec![0b0011]);

            ctx_ref.undo_intersect_bit_set(&diff);
            assert_eq!(ctx_ref.bit_set().blocks, vec![0b1111]);

            let _mut_ref = ctx_ref.bit_set_mut();
            let _ref_back = ctx_ref.get_ref();
        }
    );

    let limit = get_conjectural_limit();
    assert!(limit > Uint::from_u64(0));
}

#[test]
fn test_dfs_candidate_inclusion_boundary_conditions() {
    crate::lean_ffi::initialize_lean_runtime();

    // Construct candidate components (odd primes)
    let mut comps = Vec::new();
    for i in 0..20 {
        let p = 101 + i * 2;
        comps.push(make_prime_power(p, p * p, p * p + p + 1));
    }

    let tb = Uint::from_u128(u128::MAX);

    // 1. Abundancy Ratio Boundary Condition
    // Prefix with s_l / n_l = 1990 / 1000 (= 1.99 < 2.0) with tb = u128::MAX passes check_and_evaluate_node
    {
        let mut curr_valid = make_prefix(1000, 1990, 0);
        curr_valid.sigma_mod24 = 3; // Touchard residue 3
        curr_valid.active_mask = vec![0xFFFFF; 1].into();
        curr_valid.factors = vec![7, 11, 13, 17, 19, 23, 29];

        with_dfs_ctx!(
            curr = curr_valid,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            |ptr| {
                let valid = __rust_dfs_check_evaluate(ptr, 0);
                assert!(
                    valid,
                    "Valid candidate prefix with s_l/n_l = 1.99 < 2.0 must return true"
                );
            }
        );

        // Exact abundancy ratio boundary: s_l / n_l = 2000 / 1000 (= 2.0) passes
        let mut curr_exact_abundancy = make_prefix(1000, 2000, 0);
        curr_exact_abundancy.sigma_mod24 = 3;
        curr_exact_abundancy.active_mask = vec![0xFFFFF; 1].into();
        curr_exact_abundancy.factors = vec![7, 11, 13, 17, 19, 23, 29];

        with_dfs_ctx!(
            curr = curr_exact_abundancy,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            |ptr| {
                let valid = __rust_dfs_check_evaluate(ptr, 0);
                assert!(
                    valid,
                    "Exact target abundancy boundary s_l/n_l = 2.0 must return true"
                );
            }
        );

        // Overflowing prefix with s_l / n_l = 2050 / 1000 (= 2.05 > 2.0) must fail
        let mut curr_overflow = make_prefix(1000, 2050, 0);
        curr_overflow.sigma_mod24 = 3;
        curr_overflow.active_mask = vec![0xFFFFF; 1].into();
        curr_overflow.factors = vec![7, 11, 13, 17, 19, 23, 29];

        with_dfs_ctx!(
            curr = curr_overflow,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            |ptr| {
                let valid = __rust_dfs_check_evaluate(ptr, 0);
                assert!(
                    !valid,
                    "Candidate prefix overflowing abundancy > 2.0 must return false"
                );
            }
        );
    }

    // 2. Exact Target Bound Boundary Condition
    // Prefix with n_l == target_bound should pass (<= target_bound is allowed)
    {
        let exact_bound = Uint::from_u64(500);
        let mut curr_exact = make_prefix(500, 1000, 0); // 1000/500 = 2.0
        curr_exact.sigma_mod24 = 19; // Touchard residue 19
        curr_exact.active_mask = vec![0xFFFFF; 1].into();
        curr_exact.factors = vec![7, 11, 13, 17, 19, 23, 29];

        with_dfs_ctx!(
            curr = curr_exact,
            components = &comps,
            target_bound = exact_bound,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            |ptr| {
                let valid = __rust_dfs_check_evaluate(ptr, 0);
                assert!(
                    valid,
                    "Candidate prefix at exact target_bound (n_l == target_bound) must return true"
                );
            }
        );

        // Prefix exceeding target bound (n_l = target_bound + 1) must fail
        let mut curr_exceeded = make_prefix(501, 1002, 0);
        curr_exceeded.sigma_mod24 = 19;
        curr_exceeded.active_mask = vec![0xFFFFF; 1].into();
        curr_exceeded.factors = vec![7, 11, 13, 17, 19, 23, 29];

        with_dfs_ctx!(
            curr = curr_exceeded,
            components = &comps,
            target_bound = exact_bound,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            |ptr| {
                let valid = __rust_dfs_check_evaluate(ptr, 0);
                assert!(!valid, "Candidate prefix exceeding target bound (n_l > target_bound) must return false");
            }
        );
    }

    // 3. Touchard Mod-24 Reachability Boundary Condition
    // Prefixes with sigma_mod24 == 3 or 19 must pass
    {
        for &res in &[3u32, 19u32] {
            let mut curr_touchard = make_prefix(100, 195, 0);
            curr_touchard.sigma_mod24 = res;
            curr_touchard.active_mask = vec![0xFFFFF; 1].into();
            curr_touchard.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_touchard,
                components = &comps,
                target_bound = tb,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(
                        valid,
                        "Candidate prefix with Touchard residue {} must return true",
                        res
                    );
                }
            );
        }
    }

    // 4. Tail-padded Dynamic Starvation Unit Tests
    {
        // Test trace event serialization for dynamic starvation tail padding
        let event_padded = crate::trace::TraceEvent {
            work_unit_id: 1,
            step_index: 100,
            partition: None,
            factors: smallvec::smallvec![7, 11],
            n_l: Uint::from_u64(77),
            s_l: Uint::from_u64(96),
            reason: crate::trace::PruneReason::DynamicStarvation {
                dynamic_best_achievable_fp: (1u128 << 64) + 1000,
                lhs: Uint::from_u64(100),
                rhs: Uint::from_u64(200),
                tail_padded: true,
            },
            verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
        };
        let (tx, rx) = crossbeam_channel::bounded(10);
        let _ = crate::trace::send_trace_event(&tx, event_padded);
        let received = rx.recv().expect("Failed to receive trace event");
        let _json = format!("{:?}", received.reason);
        // Verify PruneReason pattern matching and trace event tail_padded tracking
        if let crate::trace::PruneReason::DynamicStarvation { tail_padded, .. } = received.reason {
            assert!(
                tail_padded,
                "TraceEvent must record tail_padded=true when tail padding is applied"
            );
        } else {
            panic!("Expected DynamicStarvation prune reason");
        }

        let event_unpadded = crate::trace::TraceEvent {
            work_unit_id: 1,
            step_index: 101,
            partition: None,
            factors: smallvec::smallvec![7, 11],
            n_l: Uint::from_u64(77),
            s_l: Uint::from_u64(96),
            reason: crate::trace::PruneReason::DynamicStarvation {
                dynamic_best_achievable_fp: (1u128 << 64) + 500,
                lhs: Uint::from_u64(100),
                rhs: Uint::from_u64(200),
                tail_padded: false,
            },
            verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
        };
        let _ = crate::trace::send_trace_event(&tx, event_unpadded);
        let received_unpadded = rx.recv().expect("Failed to receive trace event");
        if let crate::trace::PruneReason::DynamicStarvation { tail_padded, .. } =
            received_unpadded.reason
        {
            assert!(
                !tail_padded,
                "TraceEvent must record tail_padded=false when no tail padding is needed"
            );
        } else {
            panic!("Expected DynamicStarvation prune reason");
        }
    }
}

#[test]
fn test_raycast_inconclusive_fallback_to_dfs_search() {
    crate::lean_ffi::initialize_lean_runtime();
    let stop_threshold = Uint::from_u32(50);
    let target_min = Uint::from_u64(1);
    let comp = make_prime_power(3, 9, 13);
    let comps = vec![comp];
    let tb = Uint::from_u64(1_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let pruned_count = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = std::collections::HashMap::new();
    let lazy_cache = Arc::new(vec![std::sync::OnceLock::new()]);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];

    // Case 1: s_l = 0 triggers Inconclusive -> check_and_evaluate_node returns true for DFS fallback.
    // Use primes whose Euler product is below the div_3 ceiling (2.0522) so EulerCeiling does not prune first.
    let stop_threshold_zero = Uint::zero();
    let mut curr_inconclusive = make_prefix(0, 0, 0);
    curr_inconclusive.active_mask = vec![1; 1].into();
    curr_inconclusive.factors = vec![3, 17, 19, 23, 29, 31, 37];
    curr_inconclusive.sigma_mod24 = 3;

    let res_inconclusive = check_and_evaluate_node(
        &mut curr_inconclusive,
        &comps,
        &stop_threshold_zero,
        &target_min,
        &tb,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &pruned_count,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &math_interruptions,
        1,
        &active_primes,
        &sigma_cache,
        None,
        100,
        100,
        &backbone,
        None,
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(
        res_inconclusive,
        "Inconclusive raycasting must return true for DFS fallback"
    );

    // Case 2: Handled raycasting -> check_and_evaluate_node returns false
    let mut curr_handled = make_prefix(100, 195, 0);
    curr_handled.active_mask = vec![0; 1].into();
    curr_handled.factors = vec![3, 5, 7, 11, 13, 17, 19];
    curr_handled.sigma_mod24 = 3;

    let res_handled = check_and_evaluate_node(
        &mut curr_handled,
        &comps,
        &stop_threshold,
        &target_min,
        &tb,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &pruned_count,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &math_interruptions,
        1,
        &active_primes,
        &sigma_cache,
        None,
        100,
        100,
        &backbone,
        None,
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(
        !res_handled,
        "Handled raycasting must return false to conclude branch search"
    );
}

#[test]
fn test_min_factors_pure_and_axiomatic_trace_statuses() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();

    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;

    let mut comps = vec![];
    for i in 0..10 {
        comps.push(make_prime_power(101 + i, 100, 110));
    }
    // Helper to evaluate a node and capture the first TraceEvent (if any)
    let eval_with_trace = |mut curr_in: Prefix,
                           max_idx_3: usize,
                           max_idx_5: usize,
                           tb: Uint|
     -> (bool, Option<crate::trace::TraceEvent>) {
        let mut result_explore = false;
        let mut captured = None;
        with_dfs_ctx!(
            curr = curr_in,
            components = &comps,
            target_bound = tb,
            max_idx_3 = max_idx_3,
            max_idx_5 = max_idx_5,
            saved_states = vec![],
            |ptr| {
                let (tx, rx) = crossbeam_channel::unbounded();
                unsafe {
                    let ctx = &mut *(ptr as *mut DfsContext);
                    ctx.trace_tx = Some(tx);
                    result_explore = __rust_dfs_check_evaluate(ptr, 0);
                    captured = rx.try_recv().ok();
                }
            }
        );
        (result_explore, captured)
    };

    let tb_1_rem = Uint::from_u64(1_000_000); // 100 * 100 <= 1e6 < 100 * 100 * 113^2
    let tb_4_rem = Uint::from_u64(1_000_000_000_000); // 100 * 100^4 = 1e10 <= 1e12 < 1e10 * 113^2
    let tb_6_rem = Uint::from_u128(10_000_000_000_000_000); // 100 * 100^6 = 1e14 <= 1e16 < 1e14 * 113^2

    // --- PURE MODE ---
    std::env::set_var("UALBF_PROOF_MODE", "pure");

    // 1. Pure mode, 3-divisible with 2 possible factors (curr=[3], max_allowed_universe=1) -> pruned with lean 7-factor theorem
    let mut curr_3_two = make_prefix(100, 195, 9);
    curr_3_two.factors = vec![3];
    curr_3_two.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_3_two, 0, 0, tb_1_rem);
    assert!(
        !explore,
        "Pure mode must prune 3-divisible branch with < 7 possible factors"
    );
    let ev = ev.expect("Expected MinFactors trace event");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.baseline_component_bound_qpn"
    );
    match ev.reason {
        crate::trace::PruneReason::MinFactors {
            dynamic_min_factors,
            ..
        } => assert_eq!(dynamic_min_factors, 7),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // 2. Pure mode, 3-divisible with 5 possible factors (curr=[3], max_allowed_universe=4) -> pruned with lean 7-factor theorem
    let mut curr_3_five = make_prefix(100, 195, 6);
    curr_3_five.factors = vec![3];
    curr_3_five.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_3_five, 0, 0, tb_4_rem);
    assert!(
        !explore,
        "Pure mode must prune 3-divisible branch with 5 < 7 possible factors"
    );
    let ev = ev.expect("Expected MinFactors trace event for 5 factors in pure mode");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.baseline_component_bound_qpn"
    );
    assert!(
        !ev.is_critical(),
        "Proven 7-factor MinFactors trace event must not be marked critical"
    );
    match ev.reason {
        crate::trace::PruneReason::MinFactors {
            dynamic_min_factors,
            ..
        } => assert_eq!(dynamic_min_factors, 7),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // 3. Pure mode, coprime to 3 with 6 possible factors -> pruned with lean 8-factor theorem
    let mut curr_c3 = make_prefix(100, 195, 4);
    curr_c3.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_c3, 2, 10, tb_6_rem);
    assert!(!explore);
    let ev = ev.expect("Expected MinFactors trace event for coprime-to-3");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.coprime_3_component_bound_qpn"
    );
    match ev.reason {
        crate::trace::PruneReason::MinFactors {
            dynamic_min_factors,
            ..
        } => assert_eq!(dynamic_min_factors, 8),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // 4. Pure mode, coprime to 15 with 6 possible factors -> pruned with lean 15-factor theorem
    let mut curr_c15 = make_prefix(100, 195, 4);
    curr_c15.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_c15, 2, 3, tb_6_rem);
    assert!(!explore);
    let ev = ev.expect("Expected MinFactors trace event for coprime-to-15");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
    );
    match ev.reason {
        crate::trace::PruneReason::MinFactors {
            dynamic_min_factors,
            ..
        } => assert_eq!(dynamic_min_factors, 15),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // --- AXIOMATIC MODE ---
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");

    // 5. Axiomatic mode, 3-divisible with 5 possible factors -> pruned with lean 7-factor theorem (no gap)
    let mut curr_ax_gap = make_prefix(100, 195, 6);
    curr_ax_gap.factors = vec![3];
    curr_ax_gap.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_ax_gap, 0, 0, tb_4_rem);
    assert!(!explore);
    let ev = ev.expect("Expected MinFactors trace event in axiomatic mode");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.baseline_component_bound_qpn"
    );
    assert!(
        !ev.is_critical(),
        "Proven 7-factor MinFactors trace event must not be marked critical"
    );
    match ev.reason {
        crate::trace::PruneReason::MinFactors {
            dynamic_min_factors,
            ..
        } => assert_eq!(dynamic_min_factors, 7),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // 6. Axiomatic mode, 3-divisible with 2 possible factors (< 3) -> still stamped with lean 3-factor theorem
    let mut curr_ax_proved = make_prefix(100, 195, 9);
    curr_ax_proved.factors = vec![3];
    curr_ax_proved.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_ax_proved, 0, 0, tb_1_rem);
    assert!(!explore);
    let ev = ev.expect("Expected MinFactors trace event for < 3 factors in axiomatic mode");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.baseline_component_bound_qpn"
    );
}

#[test]
fn test_emit_bounded_proof_tree_deterministic_and_sound_schema() {
    let cert1 = emit_bounded_proof_tree(10_000);
    let cert2 = emit_bounded_proof_tree(10_000);
    assert_eq!(cert1, cert2, "Proof-tree emission must be deterministic");
    assert_eq!(cert1.bound, "10000");

    let json = serde_json::to_string(&cert1).unwrap();
    assert!(
        !json.contains("cdg_forced_cascade"),
        "Emitted proof tree must never contain unsound cdg_forced_cascade"
    );
    assert!(
        !json.contains("ruleB_pruning"),
        "Emitted proof tree must never contain unverified ruleB_pruning"
    );
    assert!(
        json.contains("abundancy_tail_bound"),
        "Bound 10,000 should be refuted directly by abundancy_tail_bound"
    );

    let cert_100k = emit_bounded_proof_tree(100_000);
    let json_100k = serde_json::to_string(&cert_100k).unwrap();
    assert!(
        json_100k.contains("split_prime_power")
            && (json_100k.contains("split_min_prime")
                || json_100k.contains("abundancy_tail_bound")),
        "Emitted proof tree at 100,000 should exercise both prime-power splits and complete recursive tail/min-prime rules"
    );
    assert!(
        json_100k.contains("mod8_exp_bound"),
        "Emitted proof tree at 100,000 should exercise mod8_exp_bound before bipartition fallback"
    );
}

#[test]
fn test_forced_div_overflow_returns_none_and_terminates_at_u128_max() {
    use crate::trace::{CertLeafReason, CertTreeNode};

    // 3^324 > Uint::MAX (512-bit), so checked_pow overflows and forced_div returns None.
    let mut overflow_pow_state = CertBranchState::root();
    overflow_pow_state.higher_divs.push((3, 324));
    assert_eq!(overflow_pow_state.forced_div(), None);

    // Even when bound == Uint::MAX, build_proof_tree_node terminates immediately with TargetBound.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let node = build_proof_tree_node(&overflow_pow_state, Uint::MAX, &mut ctx).unwrap();
    assert_eq!(
        node,
        CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        }
    );

    // Multiplication overflow in forced_div also returns None and terminates with TargetBound.
    let mut overflow_mul_state = CertBranchState::root();
    overflow_mul_state.prefix_prod = Uint::MAX / Uint::from_u64(2);
    overflow_mul_state.higher_divs.push((3, 2));
    assert_eq!(overflow_mul_state.forced_div(), None);
    let node_mul = build_proof_tree_node(&overflow_mul_state, Uint::MAX, &mut ctx).unwrap();
    assert_eq!(
        node_mul,
        CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        }
    );
}

#[test]
fn test_with_exact_and_bipartition_checked_arithmetic_no_panic_or_wrap() {
    // with_exact returns structured ArithmeticOverflow when prefix_prod * p^(2e) overflows U512.
    let mut large_state = CertBranchState::root();
    large_state.prefix_prod = Uint::MAX / Uint::from_u64(2);
    let err = large_state.with_exact(3, 1).unwrap_err();
    assert!(matches!(err, ProofTreeError::ArithmeticOverflow { .. }));
    assert!(err.to_string().contains("overflow"));

    // Bipartition: 2 * z^2 * prefix_prod + 1 overflow returns ArithmeticOverflow.
    let err_two_n =
        cert_bipartition_leaf_reason(3, Uint::MAX / Uint::from_u64(4), Uint::from_u64(13))
            .unwrap_err();
    assert!(matches!(
        err_two_n,
        ProofTreeError::ArithmeticOverflow { .. }
    ));

    // Bipartition: sigma_prefix * sigma(z^2) overflow returns ArithmeticOverflow.
    let prefix_prod = (Uint::MAX / Uint::from_u64(18)) - Uint::one();
    let sigma_prefix = Uint::from_u64(18) * prefix_prod + Uint::one();
    let err_sigma = cert_bipartition_leaf_reason(3, prefix_prod, sigma_prefix).unwrap_err();
    assert!(matches!(
        err_sigma,
        ProofTreeError::ArithmeticOverflow {
            context: "bipartition sigma_prefix * sigma(z^2)"
        }
    ));
}

#[test]
fn test_emit_bounded_proof_tree_checked_respects_cancellation_flag() {
    let shutdown = std::sync::atomic::AtomicBool::new(true);
    let err = emit_bounded_proof_tree_checked(10_000, Some(&shutdown), false).unwrap_err();
    assert!(matches!(err, ProofTreeError::Interrupted { .. }));
    assert!(err.to_string().contains("interrupted"));
}

#[test]
fn test_prefix_5_squared_not_starved_under_10_43() {
    crate::lean_ffi::initialize_lean_runtime();

    let odd_primes: Vec<u64> = vec![
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    ];
    let mut comps: Vec<PrimePower> = Vec::new();
    for &p in &odd_primes {
        let p_u = Uint::from_u64(p);
        for e in 1..=4u32 {
            let two_e = 2 * e;
            let mut val = Uint::one();
            let mut sigma = Uint::one();
            for _ in 0..two_e {
                val *= p_u;
                sigma += val;
            }
            let shifted = sigma << 64;
            let div_res: Uint = shifted / val;
            let mut ab = div_res.as_u128();
            if shifted % val != Uint::zero() {
                ab += 1;
            }
            comps.push(PrimePower {
                p,
                two_e,
                val,
                sigma,
                sigma_factors: vec![],
                needs_rho: vec![],
                abundance_fp: ab,
            });
        }
    }

    // Phase 1 sorts by descending abundance_fp (p^8 before p^2 for each prime).
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let idx_5_sq = comps
        .iter()
        .position(|c| c.p == 5 && c.two_e == 2)
        .expect("5^2 component must exist");
    let idx_after_5 = max_idx_5 + 1;

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let stop_threshold = Uint::from_u64(100_000_000_000);

    assert_eq!(
        backbone.max_allowed_factors(idx_after_5, Uint::from_u64(25), target_bound),
        14
    );

    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    let mut curr = Prefix {
        n_l: Uint::from_u64(25),
        s_l: Uint::from_u64(31),
        last_idx: idx_after_5,
        factors: vec![5],
        sigma_factors: vec![Uint::from_u64(31)],
        sigma_factors_u64: vec![31],
        active_mask: backbone.compatibility_matrix[idx_5_sq].clone().into(),
        sigma_mod24: 31 % 24,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (tx, rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(
        should_explore,
        "Prefix N_L = 5^2 must not be pruned by unconditional or dynamic starvation under 10^43"
    );
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        0,
        "No abundance/starvation prune should fire for N_L = 5^2 under 10^43"
    );
    assert!(
        rx.try_recv().is_err(),
        "No starvation trace event should be emitted for N_L = 5^2 under 10^43"
    );
}

#[test]
fn test_coprime_to_3_reachability_prune_and_bounds() {
    crate::lean_ffi::initialize_lean_runtime();
    let stop_threshold = Uint::from_u128(100_000_000_000);
    let target_min = Uint::from_u64(1);
    // Set target_bound = 9000 so 5^2 * 17^2 = 7225 fits, while the next omitted prime
    // q = 19 satisfies 5^2 * 19^2 = 9025 > 9000 (so no omitted prime above the table can fit).
    let tight_target_bound = Uint::from_u64(9000);
    // Set mid_target_bound = 10^11 so max_allowed_universe allows 4..6 total factors
    // (above baseline_proof_bound=3, below div_5_coprime_3_bound=7), proving factor_3_starved is active.
    let mid_target_bound = Uint::from_u64(100_000_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    // Component 0: p = 5, val = 25, sigma = 31 (31 % 3 == 1)
    // Component 1: p = 17, val = 289, sigma = 307 (307 % 3 == 1)
    // Neither has 3 | sigma, and no omitted prime >= 19 fits in tight_target_bound = 9000,
    // so in CoprimeTo3 mode with s_l = 31 (mod 3 != 0), Mod3Reachability MUST prune.
    let comps_no_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(17, 289, 307)];
    let lazy_cache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps_no_div3.len())
            .collect::<Vec<_>>(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps_no_div3, &lazy_cache);

    let mut curr = make_prefix(25, 31, 1);
    curr.factors = vec![5];
    curr.active_mask = vec![0b10u64].into();
    curr.sigma_mod24 = 3; // Touchard reachable so only Mod3Reachability fires

    let (tx, rx) = crossbeam_channel::bounded(16);
    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps_no_div3,
        &stop_threshold,
        &target_min,
        &tight_target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    assert!(
        !should_explore,
        "CoprimeTo3 must prune when 3 ∤ s_l, no omitted prime fits, and no remaining active component has 3 | sigma"
    );
    let ev = rx.recv().expect("Expected Mod3Reachability trace event");
    assert_eq!(
        ev.partition,
        Some(crate::obstruction::Mod3Partition::CoprimeTo3)
    );
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness"
    );
    assert!(matches!(
        ev.reason,
        crate::trace::PruneReason::Mod3Reachability { s_l_mod3: 1 }
    ));

    // Now include component p = 7, val = 49, sigma = 57 (3 | 57):
    // Mod3Reachability must NOT fire; instead div_5_coprime_3_bound (since 5 is in factors
    // and CoprimeTo3 sets factor_3_starved = true even when max_idx_3 == 0) fires!
    let comps_with_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(7, 49, 57)];
    let lazy_cache2 = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps_with_div3.len())
            .collect::<Vec<_>>(),
    );
    let backbone2 = crate::backbone::SearchBackbone::new(&comps_with_div3, &lazy_cache2);
    let mut curr2 = make_prefix(25, 49, 0);
    curr2.factors = vec![5];
    curr2.active_mask = vec![0b11u64].into();
    curr2.sigma_mod24 = 3;

    let (tx2, rx2) = crossbeam_channel::bounded(16);
    let should_explore2 = check_and_evaluate_node(
        &mut curr2,
        &comps_with_div3,
        &stop_threshold,
        &target_min,
        &mid_target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        100,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone2,
        Some(&tx2),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    assert!(!should_explore2);
    let ev2 = rx2.recv().expect("Expected MinFactors trace event");
    assert_eq!(
        ev2.verification_status, "lean: UALBF.Engine.coprime_3_component_bound_qpn",
        "CoprimeTo3 must keep div_5_coprime_3 bound active even when last_idx == 0"
    );
}

#[test]
fn test_check_and_evaluate_node_emits_direct_qpn_leaf_candidate() {
    crate::lean_ffi::initialize_lean_runtime();
    let comps: Vec<PrimePower> = vec![];
    let lazy_cache = make_lazy_cache(0);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u64(100);
    let target_bound = Uint::from_u64(1_000);
    let stop_threshold = Uint::from_u64(1_000);
    let suffix_abundance: Vec<u128> = vec![1u128 << 64; 8];

    // Synthetic leaf node satisfying sigma(N) == 2N + 1 within [target_min, target_bound]
    let n_l = Uint::from_u64(225);
    let s_l = Uint::from_u64(451); // 2 * 225 + 1
    let mut curr = Prefix {
        n_l,
        s_l,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(451)],
        sigma_factors_u64: vec![451],
        active_mask: vec![].into(),
        sigma_mod24: 451 % 24,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (event_tx, event_rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        0,
        0,
        &backbone,
        None,
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(!should_explore);

    let received = event_rx
        .try_recv()
        .expect("Direct QPN leaf must emit SearchEvent::Candidate");
    match received {
        crate::events::SearchEvent::Candidate {
            len,
            factors_str,
            rem_str,
        } => {
            assert_eq!(len, 2);
            assert_eq!(factors_str, "225");
            assert_eq!(rem_str, "");
        }
        other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
    }
}

#[test]
fn test_end_to_end_complete_interval_bipartition_with_live_raycast() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    std::env::remove_var("UALBF_PROOF_MODE");
    crate::lean_ffi::initialize_lean_runtime();

    // Target interval [1, 2e19] allows >= 9 prime factors so prefixes survive MinFactors
    // and reach live exact ray-casting at stop_threshold = 200 (or prefix table exhaustion).
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u128(20_000_000_000_000_000_000u128);
    let stop_threshold = Uint::from_u64(200);

    let effective_limit =
        crate::sieve::compute_effective_sieve_limit(0, stop_threshold, target_bound);
    assert!(
        effective_limit >= 13,
        "Expected effective_limit >= 13 for stop_threshold=200, got {}",
        effective_limit
    );

    let partition = crate::obstruction::Mod3Partition::DivisibleBy3;
    let sieve_res =
        crate::sieve::phase1_global_annihilation_sieve(effective_limit, 0, target_bound, partition);
    let comps = sieve_res.components;
    let sigma_cache = sieve_res.sigma_cache;
    assert!(
        !comps.is_empty(),
        "Dynamic sieve must produce valid prime powers"
    );
    assert!(
        comps.iter().any(|c| c.two_e > 8),
        "Dynamic sieve must enumerate high exponents (2e > 8) without fixed truncation"
    );

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let max_idx_3 = comps
        .iter()
        .enumerate()
        .filter(|(_, c)| c.p == 3)
        .map(|(i, _)| i)
        .max()
        .unwrap_or(0);
    let max_idx_5 = comps
        .iter()
        .enumerate()
        .filter(|(_, c)| c.p == 5)
        .map(|(i, _)| i)
        .max()
        .unwrap_or(0);

    // Universe-sound suffix_abundance table (independent of components.len())
    let suffix_abundance: Vec<u128> = (0..=64)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let step_counter = AtomicU64::new(0);
    let mask_words = comps.len().div_ceil(64).max(1);

    // Run a real Rust DFS over the prefix table invoking check_and_evaluate_node
    // (which triggers live phase4_exact_ray_casting at stop_threshold or table exhaustion).
    let mut stack: Vec<(Prefix, usize)> = Vec::new();
    for (i, comp) in comps.iter().enumerate() {
        let mut active_mask = vec![0u64; mask_words];
        for (w_idx, w) in backbone.compatibility_matrix[i].iter().enumerate() {
            if w_idx < active_mask.len() {
                active_mask[w_idx] = *w;
            }
        }
        let sigma_u64: Vec<u64> = comp
            .sigma_factors
            .iter()
            .filter_map(|f| u64::try_from(*f).ok())
            .collect();
        let prefix = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors: comp.sigma_factors.clone(),
            sigma_factors_u64: sigma_u64,
            active_mask: active_mask.into(),
            sigma_mod24: u32::try_from(comp.sigma % Uint::from_u64(24)).unwrap_or(0),
        };
        stack.push((prefix, i + 1));
    }

    while let Some((mut curr, next_start)) = stack.pop() {
        let should_explore = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            None,
            0,
            &step_counter,
            partition,
        );
        if !should_explore {
            continue;
        }
        for j in next_start..comps.len() {
            let word = j / 64;
            let bit = j % 64;
            if word >= curr.active_mask.len() || (curr.active_mask[word] & (1u64 << bit)) == 0 {
                continue;
            }
            let c = &comps[j];
            let (Some(new_n), Some(new_s)) =
                (curr.n_l.checked_mul(c.val), curr.s_l.checked_mul(c.sigma))
            else {
                continue;
            };
            if new_n > target_bound {
                continue;
            }
            let mut new_mask = curr.active_mask.to_vec();
            for (w_idx, w) in backbone.compatibility_matrix[j].iter().enumerate() {
                if w_idx < new_mask.len() {
                    new_mask[w_idx] &= *w;
                }
            }
            let mut new_factors = curr.factors.clone();
            new_factors.push(c.p);
            let mut new_sf = curr.sigma_factors.clone();
            new_sf.extend_from_slice(&c.sigma_factors);
            let mut new_sf64 = curr.sigma_factors_u64.clone();
            for f in &c.sigma_factors {
                if let Ok(v) = u64::try_from(*f) {
                    new_sf64.push(v);
                }
            }
            let next_prefix = Prefix {
                n_l: new_n,
                s_l: new_s,
                last_idx: j + 1,
                factors: new_factors,
                sigma_factors: new_sf,
                sigma_factors_u64: new_sf64,
                active_mask: new_mask.into(),
                sigma_mod24: u32::try_from(new_s % Uint::from_u64(24)).unwrap_or(0),
            };
            stack.push((next_prefix, j + 1));
        }
    }

    let raycast_invocations = count.load(Ordering::Relaxed);
    let interruptions = math_interruptions.load(Ordering::Relaxed);
    assert!(
        raycast_invocations > 0,
        "Exact ray-casting must execute on live prefixes during complete interval search"
    );
    assert_eq!(
        interruptions, 0,
        "Complete interval bipartition search must finish with zero math_interruptions"
    );
}

#[test]
fn test_check_and_evaluate_node_exact_qpn_prefix_emits_candidate_not_overflow_kill() {
    crate::lean_ffi::initialize_lean_runtime();

    let primes = [3u64, 5, 7, 11];
    let mut comps = Vec::new();
    for &p in &primes {
        let p_u = Uint::from_u64(p);
        let val = p_u * p_u;
        let sigma = val + p_u + Uint::one();
        let shifted = sigma << 64;
        let div_res: Uint = shifted / val;
        let mut ab = div_res.as_u128();
        if shifted % val != Uint::zero() {
            ab += 1;
        }
        comps.push(PrimePower {
            p,
            two_e: 2,
            val,
            sigma,
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: ab,
        });
    }
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let stop_threshold = Uint::from_u64(100_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();

    // Synthetic exact QPN prefix: s_l == 2 * n_l + 1 with n_l < target_min.
    // Choose n_l = 9 so s_l = 19 ≡ 19 (mod 24), passing the Touchard mod-24 filter.
    let n_l = Uint::from_u64(9);
    let s_l = Uint::from_u64(19);
    let mut curr = Prefix {
        n_l,
        s_l,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![s_l],
        sigma_factors_u64: vec![19],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
    };

    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let (event_tx, event_rx) = crossbeam_channel::bounded(16);
    let (trace_tx, trace_rx) = crossbeam_channel::bounded(16);

    let should_explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(
        !should_explore,
        "Exact QPN prefix must return false to skip proper extensions (N_R > 1)"
    );
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        0,
        "Exact QPN prefix must not increment abundance_pruned"
    );
    assert!(
        trace_rx.try_recv().is_err(),
        "Exact QPN prefix must not emit PruneReason::OverflowKill"
    );

    match event_rx.try_recv() {
        Ok(crate::events::SearchEvent::Candidate {
            len,
            factors_str,
            rem_str,
        }) => {
            assert_eq!(len, 2);
            assert_eq!(factors_str, "9");
            assert_eq!(rem_str, "");
        }
        other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
    }

    // Strict overflow (s_l == 2 * n_l + 2) must trigger PruneReason::OverflowKill.
    let mut overflow_curr = Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(20),
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(20)],
        sigma_factors_u64: vec![20],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
    };
    let overflow_explore = check_and_evaluate_node(
        &mut overflow_curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(!overflow_explore);
    assert_eq!(abundance_pruned.load(Ordering::Relaxed), 1);
    assert!(
        event_rx.try_recv().is_err(),
        "Overflow prefix must not emit SearchEvent::Candidate"
    );
    match trace_rx.try_recv() {
        Ok(ev) => {
            assert!(matches!(
                ev.reason,
                crate::trace::PruneReason::OverflowKill { .. }
            ));
            assert_eq!(
                ev.verification_status,
                "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound"
            );
        }
        Err(e) => panic!("Expected OverflowKill trace event, got {:?}", e),
    }

    // 512-bit overflow edge case: when 2 * curr.n_l + 1 overflows Uint,
    // check_and_evaluate_node must skip OverflowKill conservatively without panicking.
    let mut u512_overflow_curr = Prefix {
        n_l: Uint::one() << 511,
        s_l: Uint::MAX,
        last_idx: 0,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(19)],
        sigma_factors_u64: vec![19],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: 19,
    };
    let prev_abundance_pruned = abundance_pruned.load(Ordering::Relaxed);
    let _ = check_and_evaluate_node(
        &mut u512_overflow_curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        Some(&event_tx),
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&trace_tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert!(
        event_rx.try_recv().is_err(),
        "512-bit overflow prefix must not emit a false SearchEvent::Candidate"
    );
    while let Ok(ev) = trace_rx.try_recv() {
        assert!(
            !matches!(ev.reason, crate::trace::PruneReason::OverflowKill { .. }),
            "512-bit overflow of 2 * n_l + 1 must skip OverflowKill conservatively"
        );
    }
    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        prev_abundance_pruned,
        "512-bit overflow prefix must not increment abundance_pruned via OverflowKill"
    );
}

fn build_small_standalone_components() -> Vec<PrimePower> {
    let target_bound = Uint::from_u32(10).pow(43);
    let mut comps = crate::sieve::phase1_global_annihilation_sieve(
        100,
        2,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    )
    .components;
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    comps
}

#[test]
fn test_should_enable_trace_gating() {
    #[cfg(feature = "signing")]
    {
        assert!(should_enable_trace(false));
        assert!(should_enable_trace(true));
    }
    #[cfg(not(feature = "signing"))]
    {
        assert!(!should_enable_trace(false));
        assert!(should_enable_trace(true));
    }
}

struct TempTestDir(std::path::PathBuf);
impl TempTestDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("ualbf_{}_{}_{}", prefix, std::process::id(), id));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp test dir");
        Self(path)
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}
impl Drop for TempTestDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn test_phase2_and_4_fused_trace_gating_regression() {
    crate::lean_ffi::initialize_lean_runtime();

    let comps = build_small_standalone_components();
    let stop_threshold = Uint::from_u64(10_000);
    let target_min = Uint::from_u32(10).pow(6);
    let target_bound = Uint::from_u32(10).pow(9);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    let tmp_dir = TempTestDir::new("trace_gating");
    let disabled_trace_path = tmp_dir.path().join("disabled_trace.jsonl");
    let enabled_trace_path = tmp_dir.path().join("enabled_trace.jsonl");

    let tel_disabled = phase2_and_4_fused_with_trace(
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &sigma_cache,
        None,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        false,
        disabled_trace_path.to_str().unwrap(),
    );
    assert!(
        !disabled_trace_path.exists(),
        "Trace-disabled DFS run must not create trace.jsonl"
    );

    let tel_enabled = phase2_and_4_fused_with_trace(
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &sigma_cache,
        None,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        true,
        enabled_trace_path.to_str().unwrap(),
    );
    assert!(
        enabled_trace_path.exists(),
        "Trace-enabled DFS run must create trace.jsonl"
    );
    let trace_content =
        std::fs::read_to_string(&enabled_trace_path).expect("read enabled trace.jsonl");
    let non_empty_lines: Vec<&str> = trace_content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .collect();
    #[cfg(not(unverified_build))]
    assert!(
        !non_empty_lines.is_empty(),
        "Trace-enabled DFS run must emit pruning trace events"
    );
    for line in &non_empty_lines {
        let parsed: serde_json::Value =
            serde_json::from_str(line).expect("each trace line must be valid JSON");
        assert!(parsed.get("reason").is_some());
    }

    // Exact functional equivalence between trace-disabled and trace-enabled runs
    assert_eq!(tel_disabled.total_branches, tel_enabled.total_branches);
    assert_eq!(tel_disabled.abundance_pruned, tel_enabled.abundance_pruned);
    assert_eq!(tel_disabled.raycast_pruned, tel_enabled.raycast_pruned);
    assert_eq!(tel_disabled.boundary_pruned, tel_enabled.boundary_pruned);
    assert_eq!(
        tel_disabled.math_interruptions,
        tel_enabled.math_interruptions
    );

    // Also directly exercise check_and_evaluate_node with None vs Some(&trace_tx)
    // so pruning event emission and equivalence are verified even under stub fallback.
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let active_primes = make_active_primes();

    let make_overflow_prefix = || Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(43),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u64(43)],
        sigma_factors_u64: vec![43],
        active_mask: backbone.compatibility_matrix[0].clone().into(),
        sigma_mod24: 19,
    };

    let none_ab = AtomicUsize::new(0);
    let mut curr_none = make_overflow_prefix();
    let explore_none = check_and_evaluate_node(
        &mut curr_none,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &none_ab,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        None,
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    let direct_trace_path = tmp_dir.path().join("direct_trace.jsonl");
    let tw = crate::trace::TraceWriter::new(direct_trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let some_ab = AtomicUsize::new(0);
    let mut curr_some = make_overflow_prefix();
    let explore_some = check_and_evaluate_node(
        &mut curr_some,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &some_ab,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx);
    let _ = tw.finish();

    assert_eq!(explore_none, explore_some);
    assert_eq!(none_ab.load(Ordering::Relaxed), 1);
    assert_eq!(some_ab.load(Ordering::Relaxed), 1);
    let direct_content =
        std::fs::read_to_string(&direct_trace_path).expect("read direct_trace.jsonl");
    let direct_lines: Vec<&str> = direct_content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .collect();
    assert_eq!(direct_lines.len(), 1);
    let parsed: serde_json::Value =
        serde_json::from_str(direct_lines[0]).expect("valid JSON trace line");
    assert_eq!(
        parsed.get("reason").and_then(|v| v.as_str()),
        Some("overflow_kill")
    );
}

#[test]
fn test_phase2_and_4_fused_default_unsigned_skips_trace_file() {
    crate::lean_ffi::initialize_lean_runtime();

    let tmp_dir = TempTestDir::new("default_unsigned_trace");
    let trace_file = tmp_dir.path().join("trace.jsonl");
    let expected_trace = should_enable_trace(crate::policy::get_safe_config().enable_trace);

    let comps = build_small_standalone_components();
    let stop_threshold = Uint::from_u64(10_000);
    let target_min = Uint::from_u32(10).pow(6);
    let target_bound = Uint::from_u32(10).pow(9);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = (0..=20)
        .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

    let _tel = phase2_and_4_fused_with_trace(
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &sigma_cache,
        None,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        expected_trace,
        trace_file.to_str().expect("valid utf-8 trace path"),
    );
    assert_eq!(
        trace_file.exists(),
        expected_trace,
        "trace.jsonl existence must match trace activation state"
    );
}

#[test]
fn test_dfs_shutdown_flag_stops_recursion_boundaries() {
    let comps = build_small_standalone_components();
    let mut curr = Prefix {
        n_l: Uint::from_u64(1),
        s_l: Uint::from_u64(1),
        last_idx: 0,
        factors: vec![],
        sigma_factors_u64: vec![],
        sigma_factors: vec![],
        active_mask: vec![u64::MAX; 4].into(),
        sigma_mod24: 1,
    };
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let stop_threshold = Uint::from_u64(1_000_000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u32(10).pow(43);
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let shutdown_flag = std::sync::atomic::AtomicBool::new(false);

    let mut ctx = DfsContext {
        start_bound: None,
        end_bound: None,
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &illegal_valuations,
        suffix_abundance: &suffix_abundance,
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1000,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        saved_states: vec![],
        dyn_min_factors: 7,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink: None,
        work_unit_id: 0,
        step_counter: std::sync::atomic::AtomicU64::new(0),
        shutdown_flag: Some(&shutdown_flag),
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
    };

    let ptr = &mut ctx as *mut DfsContext as u64;
    assert_eq!(__rust_dfs_get_components_len(ptr), comps.len() as u32);

    shutdown_flag.store(true, Ordering::SeqCst);
    assert_eq!(__rust_dfs_get_components_len(ptr), 0);
    assert!(!__rust_dfs_try_push(ptr, 0));
    assert!(!__rust_dfs_check_evaluate(ptr, 7));
}

#[test]
fn bench_check_and_evaluate_node_throughput() {
    crate::lean_ffi::initialize_lean_runtime();

    // Build a fixed 240-component table with 80 unique odd primes (> 64 unique primes),
    // 3 exponents (2, 4, 6) per prime. Because two_e=2 precedes two_e=4 for each prime,
    // abundance_fp is not globally descending, avoiding cfg(test) differential-check overhead
    // so the release measurement reflects production hot-path throughput.
    let mut primes = Vec::with_capacity(80);
    let mut cand = 3u64;
    while primes.len() < 80 {
        if primal::is_prime(cand) {
            primes.push(cand);
        }
        cand += 2;
    }
    let mut comps = Vec::with_capacity(primes.len() * 3);
    for &p in &primes {
        for two_e in [2u32, 4u32, 6u32] {
            comps.push(make_test_prime_power(p, two_e));
        }
    }
    assert_eq!(comps.len(), 240);

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u32(10).pow(43);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let full_mask = {
        let mut m = vec![0u64; comps.len().div_ceil(64)];
        for i in 0..comps.len() {
            m[i / 64] |= 1u64 << (i % 64);
        }
        m
    };

    // Prefix with 3^2 * 5^2 = 225, sigma = 13 * 31 = 403 (survives overflow kill and hits
    // dynamic suffix collection + Euler ceiling + MinFactors check on every call).
    let base_prefix = Prefix {
        n_l: Uint::from_u64(225),
        s_l: Uint::from_u64(403),
        last_idx: 6,
        factors: vec![3, 5],
        sigma_factors: vec![Uint::from_u64(13), Uint::from_u64(31)],
        sigma_factors_u64: vec![13, 31],
        active_mask: full_mask.into(),
        sigma_mod24: 403 % 24,
    };

    let iterations: usize = if cfg!(debug_assertions) { 200 } else { 20_000 };
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let step_counter = AtomicU64::new(0);

    let mut curr = base_prefix.clone();
    // Warm up once
    let _ = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        None,
        0,
        &step_counter,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    let start = std::time::Instant::now();
    let mut explored = 0usize;
    for _ in 0..iterations {
        if check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            None,
            0,
            &step_counter,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        ) {
            explored += 1;
        }
    }
    let elapsed = start.elapsed();
    let nodes_per_sec = (iterations as f64) / elapsed.as_secs_f64().max(1e-9);
    println!(
        "BENCH|check_and_evaluate_node|components={}|unique_primes={}|iterations={}|explored={}|elapsed_ms={:.3}|nodes_per_sec={:.1}",
        comps.len(),
        primes.len(),
        iterations,
        explored,
        elapsed.as_secs_f64() * 1000.0,
        nodes_per_sec,
    );
    assert_eq!(explored, iterations);
}

#[test]
fn test_suffix_scratch_matches_collector_across_edge_cases() {
    // Build 80 unique odd primes (> 32 SmallVec spill threshold) with multiple exponents,
    // intentionally interleaved/unsorted by abundance_fp.
    let mut primes = Vec::with_capacity(80);
    let mut cand = 3u64;
    while primes.len() < 80 {
        if primal::is_prime(cand) {
            primes.push(cand);
        }
        cand += 2;
    }
    let mut comps = Vec::with_capacity(primes.len() * 3);
    for &p in primes.iter().rev() {
        comps.push(make_test_prime_power(p, 2));
    }
    for &p in &primes {
        comps.push(make_test_prime_power(p, 6));
    }
    for &p in primes.iter().step_by(2) {
        comps.push(make_test_prime_power(p, 4));
    }

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.num_unique_primes, 80);

    // Padded mask with trailing 1-bits beyond comps.len() to verify bounds guard.
    let mask = vec![u64::MAX; comps.len().div_ceil(64) + 1];

    let reference_eval = |start_idx: usize, max_allowed: usize| -> (u128, bool) {
        if max_allowed == 0 {
            return (1u128 << 64, false);
        }
        let mut collector = SuffixPrimeCollector::new();
        collector.collect_from_mask(&mask, start_idx, &comps);
        let best_abundances = collector.get_abundances_sorted_descending();
        let num_available = best_abundances.len();
        let top_k = max_allowed.min(num_available);
        compute_best_15_from_top_abundances(
            &best_abundances[..top_k],
            num_available,
            max_allowed,
            backbone.tail_multiplier_fp,
        )
    };

    // 1. max_allowed == 0 short-circuit
    let res_zero = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 0);
    assert_eq!(res_zero, (1u128 << 64, false));
    assert_eq!(res_zero, reference_eval(0, 0));

    // 2. > 32 unique primes with max_allowed < num_available (triggers select_nth_unstable_by)
    for &(start_idx, max_allowed) in &[(0, 15), (0, 32), (0, 64), (40, 10), (120, 25)] {
        let got =
            compute_dynamic_best_achievable_fp(&mask, start_idx, &comps, &backbone, max_allowed);
        let expected = reference_eval(start_idx, max_allowed);
        assert_eq!(
            got, expected,
            "mismatch for start_idx={}, max_allowed={}",
            start_idx, max_allowed
        );
        assert!(
            !got.1,
            "expected tail_padded == false for start_idx={}, max_allowed={}",
            start_idx, max_allowed
        );
    }

    // 3. tail_padded == true (max_allowed > available unique primes)
    let res_padded = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 95);
    assert_eq!(res_padded, reference_eval(0, 95));
    assert!(
        res_padded.1,
        "expected tail_padded == true when max_allowed > 80"
    );

    // 4. Generation wraparound from u32::MAX -> 0 -> 1 must not collide with stale entries
    let mut scratch = SuffixScratch::new();
    scratch.generation = u32::MAX - 1;
    let before_wrap = scratch.compute_best_achievable_fp(&mask, 0, &comps, &backbone, 12);
    assert_eq!(scratch.generation, u32::MAX);
    // Next call wraps u32::MAX -> 0 -> resets seen_gen and sets generation = 1
    let after_wrap = scratch.compute_best_achievable_fp(&mask, 100, &comps, &backbone, 12);
    assert_eq!(scratch.generation, 1);
    assert_eq!(before_wrap, reference_eval(0, 12));
    assert_eq!(after_wrap, reference_eval(100, 12));

    // 5. Fallback path when backbone.component_prime_id.len() != components.len()
    let small_comps = &comps[..50];
    let fallback_res = compute_dynamic_best_achievable_fp(&mask, 0, small_comps, &backbone, 10);
    let mut fallback_col = SuffixPrimeCollector::new();
    fallback_col.collect_from_mask(&mask, 0, small_comps);
    let fb_ab = fallback_col.get_abundances_sorted_descending();
    let fb_expected = compute_best_15_from_top_abundances(
        &fb_ab[..10.min(fb_ab.len())],
        fb_ab.len(),
        10,
        backbone.tail_multiplier_fp,
    );
    assert_eq!(fallback_res, fb_expected);
}

#[test]
fn test_check_and_evaluate_node_trace_equivalence_euler_and_dynamic_starvation() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();

    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");

    // Build a sorted descending table of odd prime squares for primes 3..=47.
    let mut comps = Vec::new();
    let mut cand = 3u64;
    while cand <= 47 {
        if primal::is_prime(cand) {
            comps.push(make_test_prime_power(cand, 2));
        }
        cand += 2;
    }
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // Tight target_bound so max_allowed_universe is small (1 or 2) for n_l = 1000,
    // ensuring DynamicStarvation triggers when active_mask is empty (tail_padded = true).
    let target_bound = Uint::from_u64(10_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    // Huge static suffix bound so UnconditionalStarvation does not fire before EulerCeiling / DynamicStarvation.
    let suffix_abundance: Vec<u128> = vec![4u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    // Prefix with factors [3, 5, 7, 11]:
    // - Euler product = (3/2)*(5/4)*(7/6)*(11/10) = 2.40625 >= 2.0522 (div_3 ceiling),
    //   so EulerCeiling prunes the branch unconditionally (whether trace_tx is None or Some).
    // - s_l / n_l = 1500 / 1000 = 1.5 < 2.0, so OverflowKill does NOT fire.
    let make_prefix_case = || Prefix {
        n_l: Uint::from_u64(1000),
        s_l: Uint::from_u64(1500),
        last_idx: 4,
        factors: vec![3, 5, 7, 11],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![0u64; comps.len().div_ceil(64)].into(),
        sigma_mod24: 19,
    };

    let none_count = AtomicUsize::new(0);
    let none_pruned = AtomicUsize::new(0);
    let none_ab = AtomicUsize::new(0);
    let none_steps = AtomicU64::new(0);
    let mut curr_none = make_prefix_case();
    let explore_none = check_and_evaluate_node(
        &mut curr_none,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &none_count,
        &none_pruned,
        &none_ab,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        None,
        0,
        &none_steps,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    let tmp_dir = TempTestDir::new("trace_equiv_euler_dyn");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();

    let some_count = AtomicUsize::new(0);
    let some_pruned = AtomicUsize::new(0);
    let some_ab = AtomicUsize::new(0);
    let some_steps = AtomicU64::new(0);
    let mut curr_some = make_prefix_case();
    let explore_some = check_and_evaluate_node(
        &mut curr_some,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &some_count,
        &some_pruned,
        &some_ab,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &some_steps,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx);
    let _ = tw.finish();

    // Identical pruning decision and telemetry counters
    assert!(!explore_none);
    assert_eq!(explore_none, explore_some);
    assert_eq!(
        none_count.load(Ordering::Relaxed),
        some_count.load(Ordering::Relaxed)
    );
    assert_eq!(
        none_pruned.load(Ordering::Relaxed),
        some_pruned.load(Ordering::Relaxed)
    );
    assert_eq!(none_ab.load(Ordering::Relaxed), 1);
    assert_eq!(some_ab.load(Ordering::Relaxed), 1);
    assert_eq!(none_steps.load(Ordering::Relaxed), 0);
    assert_eq!(some_steps.load(Ordering::Relaxed), 1);

    // Verify JSONL trace records verified EulerCeiling prune event
    let content = std::fs::read_to_string(&trace_path).expect("read trace.jsonl");
    let lines: Vec<serde_json::Value> = content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON trace line"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("euler_ceiling")
    );
    assert_eq!(
        lines[0].get("event_kind").and_then(|v| v.as_str()),
        Some("prune")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3")
    );
}

fn collect_tree_stats(
    node: &crate::trace::CertTreeNode,
    max_exp_by_prime: &mut std::collections::HashMap<u64, u32>,
    saw_abundancy_tail: &mut bool,
    saw_split_min_prime: &mut bool,
) {
    use crate::trace::{CertLeafReason, CertTreeNode};
    match node {
        CertTreeNode::Leaf { reason } => {
            if matches!(reason, CertLeafReason::AbundancyTailBound { .. }) {
                *saw_abundancy_tail = true;
            }
        }
        CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div,
            exact,
            higher,
        } => {
            let entry = max_exp_by_prime.entry(*p).or_insert(0);
            if *e > *entry {
                *entry = *e;
            }
            collect_tree_stats(
                not_div,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            collect_tree_stats(
                exact,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            collect_tree_stats(
                higher,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::SplitMinPrime {
            no_more,
            children,
            tail,
            ..
        } => {
            *saw_split_min_prime = true;
            collect_tree_stats(
                no_more,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
            collect_tree_stats(
                tail,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::SplitBipartition { children, .. } => {
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
        }
        CertTreeNode::BranchNextPrime {
            no_more,
            children,
            tail,
            ..
        } => {
            collect_tree_stats(
                no_more,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
            collect_tree_stats(
                tail,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::ShardRef { .. } => {}
    }
}

#[test]
fn test_complete_recursive_proof_tree_scales_past_10e12_deterministically() {
    let bound_13: u128 = 10_000_000_000_000;
    let cert_a = emit_bounded_proof_tree(bound_13);
    let cert_b = emit_bounded_proof_tree(bound_13);
    assert_eq!(cert_a, cert_b, "Proof-tree emission must be deterministic");
    assert_eq!(cert_a.bound, bound_13.to_string());

    let bound_14: u128 = 100_000_000_000_000;
    let cert_14 = emit_bounded_proof_tree(bound_14);
    let mut max_exp = std::collections::HashMap::new();
    let mut saw_tail = false;
    let mut saw_split_min = false;
    collect_tree_stats(
        &cert_14.tree,
        &mut max_exp,
        &mut saw_tail,
        &mut saw_split_min,
    );

    assert!(
        saw_tail,
        "Expected AbundancyTailBound leaves in complete recursive proof tree"
    );
    assert!(
        saw_split_min,
        "Expected SplitMinPrime dynamic next-prime bound nodes in complete recursive proof tree"
    );
    // Unbounded even exponents: 3^(2e) must exceed 2e = 8 (i.e. e >= 5, 2e >= 10) at bound 10^14.
    let max_e_3 = max_exp.get(&3).copied().unwrap_or(0);
    assert!(
        max_e_3 >= 10,
        "Expected unbounded even exponents for p=3 (e >= 10, 2e >= 20), got max e={}",
        max_e_3
    );
    // Prime p=5 has mod-8 obstructions at 5^2 (sigma=31) and 5^4 (sigma=781=11*71),
    // yet its higher exponents 5^6, 5^8, 5^10... must still be explored rather than dropped.
    let max_e_5 = max_exp.get(&5).copied().unwrap_or(0);
    assert!(
        max_e_5 >= 5,
        "Expected p=5 higher exponents (e >= 5, 2e >= 10) to be explored despite low-power mod-8 obstructions, got max e={}",
        max_e_5
    );
}

#[test]
fn test_single_prime_quadratic_and_two_prime_terminal_helpers() {
    // At prefix 3^2 = 9 (sigma = 13), min_prime = 5, bound = 100:
    // 9 * 5^4 = 5625 > 100, so SinglePrimeQuadratic must refute the entire tail.
    let state_3 = CertBranchState::root().with_exact(3, 1).unwrap();
    assert!(
        cert_check_single_prime_quadratic(&state_3, Uint::from_u64(100)),
        "SinglePrimeQuadratic should refute prefix=9, min_prime=5 for bound=100"
    );
    // For bound = 10^14 and min_prime = 320_001 (> 316,227), 9 * 320001^4 > 10^14,
    // so SinglePrimeQuadratic refutes all primes q >= 320,001 without any sieve cap.
    let state_high_min = state_3.with_min_prime(320_001);
    assert!(
        cert_check_single_prime_quadratic(&state_high_min, Uint::from_u128(100_000_000_000_000)),
        "SinglePrimeQuadratic must handle primes above 316,227 without truncation"
    );
    // At prefix 3^2 = 9, min_prime = 5, bound = 100_000:
    // 9 * 5^6 = 140,625 > 100,000, so TwoPrimeTerminal should refute the branch.
    let p_max = cert_check_two_prime_terminal(&state_3, Uint::from_u64(100_000), 2000);
    assert!(
        p_max.is_some(),
        "TwoPrimeTerminal should refute prefix=9, min_prime=5 for bound=100_000"
    );
}

#[test]
fn test_generate_recursive_work_units_covers_both_partitions_without_components() {
    let target_bound = Uint::from_u128(100_000_000_000_000);
    let mut ranges = crate::distributed::generate_recursive_work_units(
        &target_bound,
        1,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    ranges.extend(crate::distributed::generate_recursive_work_units(
        &target_bound,
        1,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ));
    assert!(
        ranges.len() >= 4,
        "Expected multiple recursive subtree work units, got {}",
        ranges.len()
    );
    crate::distributed::verify_both_partitions_complete(&ranges).expect(
        "Recursive work units must form a complete continuous cover for both mod-3 partitions",
    );
}

#[test]
fn test_euler_ceiling_prunes_across_all_partitions_with_lean_status() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    let mut comps = vec![
        make_test_prime_power(3, 4),
        make_test_prime_power(5, 6),
        make_test_prime_power(7, 2),
        make_test_prime_power(11, 4),
        make_test_prime_power(13, 6),
        make_test_prime_power(17, 2),
        make_test_prime_power(19, 4),
        make_test_prime_power(23, 2),
        make_test_prime_power(29, 6),
        make_test_prime_power(31, 2),
        make_test_prime_power(37, 6),
        make_test_prime_power(41, 2),
        make_test_prime_power(43, 4),
    ];
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u64(1_000_000_000);
    let target_min = Uint::from_u64(10_000_000_000);
    let target_bound = Uint::from_u64(100_000_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let suffix_abundance: Vec<u128> = vec![4u128 << 64; 129];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    // Three partition cases where the Euler product strictly exceeds the partition ceiling:
    // 1. 3 | N: [3, 5, 7, 11] -> 3/2 * 5/4 * 7/6 * 11/10 = 2.40625 >= 2.0522
    // 2. 3 ∤ N ∧ 5 | N: [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] -> ~2.0504 >= 2.0442
    // 3. gcd(N, 15) = 1: [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] -> > 2.0442
    let cases: Vec<(
        &str,
        crate::obstruction::Mod3Partition,
        usize,
        Vec<u64>,
        &str,
    )> = vec![
        (
            "div3",
            crate::obstruction::Mod3Partition::DivisibleBy3,
            4,
            vec![3, 5, 7, 11],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
        ),
        (
            "div5_cop3",
            crate::obstruction::Mod3Partition::CoprimeTo3,
            10,
            vec![5, 7, 11, 13, 17, 19, 23, 29, 31, 37],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
        ),
        (
            "cop15",
            crate::obstruction::Mod3Partition::CoprimeTo3,
            max_idx_5 + 1,
            vec![
                7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
                97, 101, 103, 107, 109, 113, 127, 131,
            ],
            "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound",
        ),
    ];

    for (label, partition, last_idx, factors, expected_status) in cases {
        let tmp_dir = TempTestDir::new(&format!("euler_part_{}", label));
        let trace_path = tmp_dir.path().join("trace.jsonl");
        let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
        let tx = tw.sender.clone();

        let count = AtomicUsize::new(0);
        let pruned = AtomicUsize::new(0);
        let ab_pruned = AtomicUsize::new(0);
        let steps = AtomicU64::new(0);
        let mut curr = Prefix {
            n_l: Uint::from_u64(1000),
            s_l: Uint::from_u64(1500),
            last_idx,
            factors,
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
            sigma_mod24: 19,
        };
        let keep_exploring = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned,
            &ab_pruned,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&tx),
            0,
            &steps,
            partition,
        );
        drop(tx);
        let _ = tw.finish();

        assert!(
            !keep_exploring,
            "Expected Euler ceiling to prune partition '{}'",
            label
        );
        assert_eq!(
            ab_pruned.load(Ordering::Relaxed),
            1,
            "partition '{}'",
            label
        );
        let content = std::fs::read_to_string(&trace_path).expect("read trace.jsonl");
        let lines: Vec<serde_json::Value> = content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid JSON trace line"))
            .collect();
        assert_eq!(lines.len(), 1, "partition '{}'", label);
        assert_eq!(
            lines[0].get("reason").and_then(|v| v.as_str()),
            Some("euler_ceiling"),
            "partition '{}'",
            label
        );
        assert_eq!(
            lines[0].get("event_kind").and_then(|v| v.as_str()),
            Some("prune"),
            "partition '{}'",
            label
        );
        assert_eq!(
            lines[0].get("verification_status").and_then(|v| v.as_str()),
            Some(expected_status),
            "partition '{}'",
            label
        );
    }
}

#[test]
fn test_pure_tail_abundance_pruning_rejects_small_prefix_without_raycast() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    // Table max prime = 101 => tail_multiplier_fp = 1 + ceil(2^64 / 101) ≈ 1.0099.
    // Small prefix n_l = 9, s_l = 13 (abundancy 1.444...) with target_bound = 10^12 =>
    // k_tail = 2 (103^2 * 107^2 = 121,462,441 <= 10^12 / 9 < 103^2 * 107^2 * 109^2).
    // (13/9) * 1.0099^2 ≈ 1.473 < 2.0 => must prune via OmittedTailStarvation without raycast.
    let comps = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: ((13u128 << 64) / 9),
        },
        PrimePower {
            p: 101,
            two_e: 2,
            val: Uint::from_u64(101 * 101),
            sigma: Uint::from_u64(1 + 101 + 101 * 101),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: (((1 + 101 + 101 * 101) as u128) << 64) / (101 * 101),
        },
    ];
    let mut curr = Prefix {
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(13),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![Uint::from_u64(13)],
        sigma_factors_u64: vec![13],
        active_mask: vec![0b10].into(),
        sigma_mod24: 13,
    };
    let stop_threshold = Uint::from_u64(1000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(1_000_000_000_000);
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let (tx, rx) = crossbeam_channel::unbounded();

    let mut ctx = DfsContext {
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &[],
        suffix_abundance: &[1u128 << 64],
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        saved_states: Vec::new(),
        dyn_min_factors: 0,
        should_explore_memo: false,
        trace_tx: Some(tx),
        trace_sink: None,
        start_bound: None,
        end_bound: None,
        work_unit_id: 0,
        step_counter: AtomicU64::new(0),
        shutdown_flag: None,
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
    };

    let ptr = &mut ctx as *mut DfsContext as u64;
    __rust_dfs_evaluate_omitted_tail(ptr);
    drop(ctx.trace_tx.take());

    assert_eq!(
        abundance_pruned.load(Ordering::Relaxed),
        1,
        "Pure-tail abundance pruning must reject prefix with (s_l/n_l) * tail_multiplier^k_tail < 2.0"
    );
    assert_eq!(
        count.load(Ordering::Relaxed),
        0,
        "phase4_exact_ray_casting must NOT be invoked when pure-tail abundance pruning rejects"
    );
    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);

    let events: Vec<_> = rx.try_iter().collect();
    assert_eq!(events.len(), 1);
    assert!(
        matches!(
            events[0].reason,
            crate::trace::PruneReason::OmittedTailStarvation { k_tail: 2, .. }
        ),
        "Expected OmittedTailStarvation trace event, got {:?}",
        events[0].reason
    );
    assert_eq!(
        events[0].verification_status,
        "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional"
    );
    let json = crate::trace::serialize_trace_event_to_json_line(&events[0]).unwrap();
    assert!(json.contains("\"reason\":\"omitted_tail_starvation\""));
    assert!(json.contains(
        "\"verification_status\":\"lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional\""
    ));
    assert!(json.contains("\"k_tail\":2"));
    assert!(json.contains("\"lhs\":"));
    assert!(json.contains("\"rhs\":"));
}

#[test]
fn test_explore_prefix_finds_small_prefix_plus_omitted_prime_square() {
    // prefix_stop = 100 => effective_sieve_limit = isqrt(100) = 10 (primes <= 7).
    // Small prefix: n_l = 61 < 100, s_l = 111 = 3 * 37, with 6 prefix factors coprime to 11
    // so 6 + k_tail(1) = 7 satisfies baseline_min in both pure and axiomatic proof modes.
    // Omitted prime q = 11 > 7: N = 61 * 11^2 = 7381, s_l * sigma(11^2) = 111 * 133 = 14763 = 2*7381 + 1.
    // Second component p = 7 ensures curr.last_idx (1) < components.len() (2), so check_and_evaluate_node
    // does NOT raycast curr; only post-order omitted-tail evaluation can find N = 7381.
    let comps = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(61),
            sigma: Uint::from_u64(111),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
            needs_rho: vec![],
            abundance_fp: ((111u128 << 64) / 61),
        },
        PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(19)],
            needs_rho: vec![],
            abundance_fp: ((57u128 << 64) / 49),
        },
    ];
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.max_prime_in_sieve, 7);

    let stop_threshold = Uint::from_u64(100);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(20_000);
    let suffix_abundance = vec![1u128 << 64, 3u128 << 63, 2u128 << 64, 3u128 << 64];
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();
    let (rep_tx, rep_rx) = crossbeam_channel::unbounded();
    let (trace_tx, trace_rx) = crossbeam_channel::unbounded();

    // Start from the small prefix (n_l = 61 < stop_threshold = 100, last_idx = 1 < len = 2)
    // so both real Lean FFI builds and stub builds execute explore_prefix_sequential cleanly.
    let mut curr = Prefix {
        n_l: Uint::from_u64(61),
        s_l: Uint::from_u64(111),
        last_idx: 1,
        factors: vec![3, 5, 13, 17, 19, 23],
        sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(37)],
        sigma_factors_u64: vec![3, 37],
        active_mask: backbone.compatibility_matrix[0].clone().into(),
        sigma_mod24: (111 % 24) as u32,
    };

    explore_prefix(
        None,
        None,
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &count,
        &pruned_count,
        &abundance_pruned,
        &boundary_pruned,
        &completed_weight_scaled,
        &math_interruptions,
        1,
        &active_primes,
        0,
        &sigma_cache,
        Some(&rep_tx),
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&trace_tx),
        0,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert_eq!(math_interruptions.load(Ordering::Relaxed), 0);
    let candidates: Vec<String> = rep_rx
        .try_iter()
        .filter_map(|ev| match ev {
            crate::events::SearchEvent::Candidate { factors_str, .. } => Some(factors_str),
            _ => None,
        })
        .collect();
    assert!(
        candidates.contains(&"7381".to_string()),
        "explore_prefix must find N = 61 * 11^2 = 7381 via post-order omitted-tail ray casting; got {:?}",
        candidates
    );

    let trace_events: Vec<_> = trace_rx.try_iter().collect();
    assert!(
        trace_events.iter().any(|ev| matches!(
            ev.reason,
            crate::trace::PruneReason::OmittedTailRaycast {
                min_suffix_prime: 7
            }
        )),
        "Expected OmittedTailRaycast trace event with min_suffix_prime = 7"
    );
}

#[test]
fn test_explore_prefix_coprime_to_3_evaluates_root_prefix_once() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    // Table contains prime 5 (effective_sieve_limit = 5), so CoprimeTo3 root prefix (n_l = 1, s_l = 1)
    // must be evaluated by omitted-tail handling when start_bound.is_none(), and skipped when
    // start_bound.is_some() or in DivisibleBy3.
    let comps = vec![PrimePower {
        p: 5,
        two_e: 2,
        val: Uint::from_u64(25),
        sigma: Uint::from_u64(31),
        sigma_factors: vec![Uint::from_u64(31)],
        needs_rho: vec![],
        abundance_fp: ((31u128 << 64) / 25),
    }];
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(comps.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u64(100);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u64(10_000);
    let suffix_abundance = vec![1u128 << 64, 3u128 << 63, 2u128 << 64];
    let active_primes: Arc<[AtomicU64]> = Arc::from(vec![AtomicU64::new(0)]);
    let sigma_cache = std::collections::HashMap::new();

    // 1. CoprimeTo3 with start_bound = None => root prefix (n_l = 1, s_l = 1) IS evaluated.
    let (tx1, rx1) = crossbeam_channel::unbounded();
    let ab1 = AtomicUsize::new(0);
    let mut root1 = Prefix {
        n_l: Uint::one(),
        s_l: Uint::one(),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![1].into(),
        sigma_mod24: 1,
    };
    explore_prefix(
        None,
        None,
        &mut root1,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &ab1,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1,
        &active_primes,
        0,
        &sigma_cache,
        None,
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&tx1),
        0,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    let events1: Vec<_> = rx1.try_iter().collect();
    assert!(
        events1.iter().any(|ev| ev.n_l == Uint::one()
            && ev.s_l == Uint::one()
            && matches!(
                ev.reason,
                crate::trace::PruneReason::OmittedTailStarvation { .. }
            )),
        "CoprimeTo3 root prefix with start_bound = None must be evaluated by omitted-tail handling"
    );

    // 2. CoprimeTo3 with start_bound = Some(&[5]) => root prefix must NOT be re-evaluated.
    let (tx2, rx2) = crossbeam_channel::unbounded();
    let mut root2 = Prefix {
        n_l: Uint::one(),
        s_l: Uint::one(),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![1].into(),
        sigma_mod24: 1,
    };
    explore_prefix(
        Some(&[5]),
        None,
        &mut root2,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1,
        &active_primes,
        0,
        &sigma_cache,
        None,
        0,
        0,
        &lazy_cache,
        &backbone,
        Some(&tx2),
        1,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    let events2: Vec<_> = rx2.try_iter().collect();
    assert!(
        !events2
            .iter()
            .any(|ev| ev.n_l == Uint::one() && ev.s_l == Uint::one()),
        "CoprimeTo3 work unit with start_bound.is_some() must NOT double-evaluate root prefix"
    );
}

#[test]
fn test_static_starvation_unconditional_lean_tag_and_pure_gates_dynamic_starvation() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();

    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;

    // Default (unset) proof mode must be `pure`.
    std::env::remove_var("UALBF_PROOF_MODE");
    assert_eq!(crate::policy::get_proof_mode(), "pure");
    assert!(!is_axiomatic_proof_mode());

    // Build a sorted descending table of odd prime squares for primes 3..=47.
    let mut comps = Vec::new();
    let mut cand = 3u64;
    while cand <= 47 {
        if primal::is_prime(cand) {
            comps.push(make_test_prime_power(cand, 2));
        }
        cand += 2;
    }
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    let target_bound = Uint::from_u64(10_000_000);
    let illegal_valuations: Vec<(Int, Int)> = vec![];
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let make_prefix_case = || Prefix {
        n_l: Uint::from_u64(1000),
        s_l: Uint::from_u64(1050),
        last_idx: 4,
        // Euler product = (3/2)*(7/6)*(13/12)*(17/16) = 2.0136 < 2.0522 so EulerCeiling does not prune first.
        factors: vec![3, 7, 13, 17],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![0u64; comps.len().div_ceil(64)].into(),
        sigma_mod24: 19,
    };

    // 1. Default `pure` mode: static UnconditionalStarvation triggers with the proven Lean theorem tag.
    let mut suffix_abundance: Vec<u128> = Vec::with_capacity(129);
    for k in 0..=128u32 {
        suffix_abundance.push(crate::lean_ffi::get_static_suffix_bound(k));
    }
    let tmp_dir_static = TempTestDir::new("static_starvation_pure");
    let trace_static_path = tmp_dir_static.path().join("trace.jsonl");
    let tw_static = crate::trace::TraceWriter::new(trace_static_path.to_str().unwrap());
    let tx_static = tw_static.sender.clone();
    let mut curr_static = make_prefix_case();
    let explore_static = check_and_evaluate_node(
        &mut curr_static,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_static),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_static);
    let _ = tw_static.finish();
    assert!(!explore_static, "Static starvation must prune in pure mode");
    let static_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_static_path)
        .expect("read static trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(static_lines.len(), 1);
    assert_eq!(
        static_lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        static_lines[0]
            .get("verification_status")
            .and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional")
    );

    // 2. Default `pure` mode with huge static suffix bound: DynamicStarvation must be skipped.
    let huge_suffix: Vec<u128> = vec![4u128 << 64; 129];
    let tmp_dir_pure_dyn = TempTestDir::new("dynamic_starvation_skipped_pure");
    let trace_pure_dyn_path = tmp_dir_pure_dyn.path().join("trace.jsonl");
    let tw_pure_dyn = crate::trace::TraceWriter::new(trace_pure_dyn_path.to_str().unwrap());
    let tx_pure_dyn = tw_pure_dyn.sender.clone();
    let mut curr_pure_dyn = make_prefix_case();
    let _explore_pure_dyn = check_and_evaluate_node(
        &mut curr_pure_dyn,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &huge_suffix,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_pure_dyn),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_pure_dyn);
    let _ = tw_pure_dyn.finish();
    let pure_dyn_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_pure_dyn_path)
        .expect("read pure dyn trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert!(
        !pure_dyn_lines
            .iter()
            .any(|l| l.get("reason").and_then(|v| v.as_str()) == Some("dynamic_starvation")),
        "Pure mode must skip DynamicStarvation, got: {:?}",
        pure_dyn_lines
    );

    // 3. `axiomatic` mode with huge static suffix bound: DynamicStarvation triggers with conditional tag.
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");
    assert!(is_axiomatic_proof_mode());
    let tmp_dir_ax_dyn = TempTestDir::new("dynamic_starvation_axiomatic");
    let trace_ax_dyn_path = tmp_dir_ax_dyn.path().join("trace.jsonl");
    let tw_ax_dyn = crate::trace::TraceWriter::new(trace_ax_dyn_path.to_str().unwrap());
    let tx_ax_dyn = tw_ax_dyn.sender.clone();
    let mut curr_ax_dyn = make_prefix_case();
    let explore_ax_dyn = check_and_evaluate_node(
        &mut curr_ax_dyn,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &illegal_valuations,
        &huge_suffix,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx_ax_dyn),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx_ax_dyn);
    let _ = tw_ax_dyn.finish();
    assert!(
        !explore_ax_dyn,
        "Axiomatic mode must prune via DynamicStarvation"
    );
    let ax_dyn_lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_ax_dyn_path)
        .expect("read ax dyn trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    let dyn_event = ax_dyn_lines
        .iter()
        .find(|l| l.get("reason").and_then(|v| v.as_str()) == Some("dynamic_starvation"))
        .expect("Axiomatic mode must emit dynamic_starvation trace event");
    assert_eq!(
        dyn_event
            .get("verification_status")
            .and_then(|v| v.as_str()),
        Some("conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)")
    );
}

#[test]
fn test_emit_bounded_proof_tree_emits_new_leaf_reasons() {
    fn collect_reasons(node: &crate::trace::CertTreeNode, out: &mut Vec<String>) {
        match node {
            crate::trace::CertTreeNode::Leaf { reason } => {
                let v = serde_json::to_value(reason).expect("serialize leaf reason");
                if let Some(kind) = v.get("kind").and_then(|k| k.as_str()) {
                    out.push(kind.to_string());
                }
            }
            crate::trace::CertTreeNode::SplitPrimePower {
                not_div,
                exact,
                higher,
                ..
            } => {
                collect_reasons(not_div, out);
                collect_reasons(exact, out);
                collect_reasons(higher, out);
            }
            crate::trace::CertTreeNode::SplitMinPrime {
                no_more,
                children,
                tail,
                ..
            } => {
                collect_reasons(no_more, out);
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
                collect_reasons(tail, out);
            }
            crate::trace::CertTreeNode::SplitBipartition { children, .. } => {
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
            }
            crate::trace::CertTreeNode::BranchNextPrime {
                no_more,
                children,
                tail,
                ..
            } => {
                collect_reasons(no_more, out);
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
                collect_reasons(tail, out);
            }
            crate::trace::CertTreeNode::ShardRef { .. } => {}
        }
    }

    // Bound 1_000_000 exercises Mod8ExpBound and AbundancyTailBound in a single emitted proof tree.
    let cert = emit_bounded_proof_tree(1_000_000);
    let mut kinds = Vec::new();
    collect_reasons(&cert.tree, &mut kinds);
    assert!(
        kinds.iter().any(|k| k == "mod8_exp_bound"),
        "expected mod8_exp_bound leaf in tree, got: {:?}",
        kinds
    );
    assert!(
        kinds.iter().any(|k| k == "abundancy_tail_bound"),
        "expected abundancy_tail_bound leaf in tree, got: {:?}",
        kinds
    );

    // Direct Div3Omega7 leaf emission on 3^4 * 5^6 (abundancy ~1.867, k_max=1 -> 1.867*7/6 > 2,
    // so AbundancyTailBound does not fire, while z_max=13 leaves only 5 odd primes <= 13 < 7).
    let div3_state = CertBranchState::root()
        .with_exact(3, 2)
        .unwrap()
        .with_exact(5, 3)
        .unwrap();
    let div3_bound = div3_state.prefix_prod * Uint::from_u64(13 * 13);
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let div3_node = build_proof_tree_node(&div3_state, div3_bound, &mut ctx)
        .expect("build_proof_tree_node should succeed for Div3Omega7");
    match div3_node {
        crate::trace::CertTreeNode::Leaf {
            reason: crate::trace::CertLeafReason::Div3Omega7 { .. },
        } => {}
        other => panic!("expected Leaf(Div3Omega7), got: {:?}", other),
    }

    // Direct Coprime3Omega8 leaf emission on 3 ∤ N with 5^6 * 7^2 * 11^16 * 13^6 * 17^2 * 31^2
    // (prefix_prod ~4.7e34, bound = prefix_prod * 19^2 ~1.7e37;
    // abundancy ~1.902, min_prime=19, k_max=1 -> 1.902*19/18 ~2.008 > 2, euler ~1.909 < 2.0442,
    // while z_max=19 leaves only 7 odd primes coprime to 3 < 8).
    let cop3_state = CertBranchState::root()
        .with_excluded(3)
        .with_exact(5, 3)
        .unwrap()
        .with_exact(7, 1)
        .unwrap()
        .with_exact(11, 8)
        .unwrap()
        .with_exact(13, 3)
        .unwrap()
        .with_exact(17, 1)
        .unwrap()
        .with_exact(31, 1)
        .unwrap();
    let cop3_bound = cop3_state.prefix_prod * Uint::from_u64(19 * 19);
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let cop3_node = build_proof_tree_node(&cop3_state, cop3_bound, &mut ctx)
        .expect("build_proof_tree_node should succeed for Coprime3Omega8");
    match cop3_node {
        crate::trace::CertTreeNode::Leaf {
            reason: crate::trace::CertLeafReason::Coprime3Omega8 { .. },
        } => {}
        other => panic!("expected Leaf(Coprime3Omega8), got: {:?}", other),
    }

    // Direct EulerCeiling leaf emission on a branch with [3, 5, 7, 11] (Euler prod = 2.40625 >= 2.0522).
    let state = CertBranchState::root()
        .with_higher(3, 1)
        .unwrap()
        .with_higher(5, 1)
        .unwrap()
        .with_higher(7, 1)
        .unwrap()
        .with_higher(11, 1)
        .unwrap();
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let node = build_proof_tree_node(&state, Uint::from_u128(10u128.pow(14)), &mut ctx)
        .expect("build_proof_tree_node should succeed");
    match node {
        crate::trace::CertTreeNode::Leaf {
            reason: crate::trace::CertLeafReason::EulerCeiling,
        } => {}
        other => panic!("expected Leaf(EulerCeiling), got: {:?}", other),
    }
}

#[test]
fn test_emit_sharded_proof_tree_bundle_determinism_and_u512_support() {
    use sha2::{Digest, Sha256};

    let bound_45 = proof_tree_bundle_max_bound();
    assert_eq!(bound_45.to_string().len(), 46); // 10^45 has 46 digits

    // Verify U512 arithmetic handles prime powers > u128::MAX without overflow.
    let big_state = CertBranchState::root().with_exact(3, 45).unwrap();
    assert!(big_state.prefix_prod > Uint::from_u128(u128::MAX));
    assert_eq!(big_state.to_cert_branch_ctx().exact_vals, vec![(3, 45)]);

    // Emit a sharded bundle for N <= 10^12 at shard_depth = 2 twice and verify determinism.
    let pid = std::process::id();
    let dir1 = std::env::temp_dir().join(format!("ualbf_sharded_test1_{}", pid));
    let dir2 = std::env::temp_dir().join(format!("ualbf_sharded_test2_{}", pid));
    let _ = std::fs::remove_dir_all(&dir1);
    let _ = std::fs::remove_dir_all(&dir2);

    let bound_12 = Uint::from_u128(1_000_000_000_000);
    let sum1 = emit_sharded_proof_tree_bundle(bound_12, &dir1, 2, None, false)
        .expect("first sharded bundle emission should succeed");
    let sum2 = emit_sharded_proof_tree_bundle(bound_12, &dir2, 2, None, false)
        .expect("second sharded bundle emission should succeed");

    assert!(sum1.shard_count > 0, "expected at least one shard");
    assert_eq!(sum1.shard_count, sum2.shard_count);
    assert_eq!(sum1.root_sha256, sum2.root_sha256);
    assert_eq!(sum1.manifest_sha256, sum2.manifest_sha256);

    let manifest_bytes = std::fs::read(&sum1.manifest_path).unwrap();
    let manifest: crate::trace::ProofTreeBundleManifest =
        serde_json::from_slice(&manifest_bytes).unwrap();
    assert_eq!(manifest.bound, "1000000000000");
    assert_eq!(manifest.root_file, "root.json");
    assert_eq!(manifest.shards.len(), sum1.shard_count);

    let root_bytes = std::fs::read(dir1.join(&manifest.root_file)).unwrap();
    assert_eq!(
        hex::encode(Sha256::digest(&root_bytes)),
        manifest.root_sha256
    );

    for spec in &manifest.shards {
        let shard_bytes = std::fs::read(dir1.join(&spec.file)).unwrap();
        assert_eq!(hex::encode(Sha256::digest(&shard_bytes)), spec.sha256);
        let shard: crate::trace::ProofTreeShardFile = serde_json::from_slice(&shard_bytes).unwrap();
        assert_eq!(shard.shard_id, spec.shard_id);
        assert_eq!(shard.bound, manifest.bound);
        assert_eq!(shard.ctx, spec.expected_ctx);
    }

    let _ = std::fs::remove_dir_all(&dir1);
    let _ = std::fs::remove_dir_all(&dir2);
}

fn make_sigma_conflict_fixture() -> Vec<PrimePower> {
    // Primes with known forward-sigma and reverse-sigma conflicts:
    // - 3^2:  sigma = 13            (forward conflict with 13)
    // - 5^2:  sigma = 31            (forward conflict with 31)
    // - 7^2:  sigma = 57 = 3 * 19   (reverse conflict with 3; forward conflict with 19)
    // - 11^2: sigma = 133 = 7 * 19  (forward conflict with 7, 19)
    // - 13^2: sigma = 183 = 3 * 61  (forward/reverse conflict with 3)
    // - 17^2: sigma = 307           (compatible with 3, 5, 11)
    // - 19^2: sigma = 381 = 3 * 127 (reverse conflict with 3, 7, 11)
    // - 23^2: sigma = 553 = 7 * 79  (forward conflict with 7)
    // - 29^2: sigma = 871 = 13 * 67 (forward conflict with 13)
    // - 31^2: sigma = 993 = 3 * 331 (reverse conflict with 3, 5)
    let specs: &[(u64, u64, u64, &[u64])] = &[
        (3, 9, 13, &[13]),
        (5, 25, 31, &[31]),
        (7, 49, 57, &[3, 19]),
        (11, 121, 133, &[7, 19]),
        (13, 169, 183, &[3, 61]),
        (17, 289, 307, &[307]),
        (19, 361, 381, &[3, 127]),
        (23, 529, 553, &[7, 79]),
        (29, 841, 871, &[13, 67]),
        (31, 961, 993, &[3, 331]),
    ];
    specs
        .iter()
        .map(|&(p, val, sigma, s_factors)| {
            let val_u = Uint::from_u64(val);
            let sigma_u = Uint::from_u64(sigma);
            let shifted = sigma_u << 64;
            let div_res: Uint = shifted / val_u;
            let mut ab = div_res.as_u128();
            if shifted % val_u != Uint::zero() {
                ab += 1;
            }
            PrimePower {
                p,
                two_e: 2,
                val: val_u,
                sigma: sigma_u,
                sigma_factors: s_factors.iter().map(|&f| Uint::from_u64(f)).collect(),
                needs_rho: vec![],
                abundance_fp: ab,
            }
        })
        .collect()
}

#[test]
fn test_active_mask_enforced_in_try_push_and_explore_prefix_sequential() {
    let comps = make_sigma_conflict_fixture();
    let clean_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &clean_cache);

    // Sanity check: pushing idx 0 (p=3) must clear:
    // - idx 0 (same prime 3)
    // - idx 2 (p=7, reverse-sigma: 3 | sigma(7^2))
    // - idx 4 (p=13, forward-sigma: 13 | sigma(3^2) and reverse-sigma: 3 | sigma(13^2))
    // - idx 6 (p=19, reverse-sigma: 3 | sigma(19^2))
    // - idx 9 (p=31, reverse-sigma: 3 | sigma(31^2))
    let mask_after_3 = crate::state::BitSet::from_blocks(backbone.compatibility_matrix[0].clone());
    assert!(!mask_after_3.contains(0));
    assert!(mask_after_3.contains(1)); // p=5
    assert!(!mask_after_3.contains(2)); // p=7 (reverse-sigma)
    assert!(mask_after_3.contains(3)); // p=11
    assert!(!mask_after_3.contains(4)); // p=13 (forward-sigma)
    assert!(mask_after_3.contains(5)); // p=17
    assert!(!mask_after_3.contains(6)); // p=19 (reverse-sigma)
    assert!(!mask_after_3.contains(9)); // p=31 (reverse-sigma)

    // Pre-seed FactorizationIncomplete traps on indices 2 (p=7), 4 (p=13), and 5 (p=17).
    // Any attempt to push a cleared bit without checking active_mask first will hit
    // resolve_lazy_factors and increment math_interruptions.
    let make_trap_cache = |trapped: &[usize]| -> crate::backbone::LazyFactorCache {
        let mut v = Vec::with_capacity(comps.len());
        for idx in 0..comps.len() {
            let lock = std::sync::OnceLock::new();
            if trapped.contains(&idx) {
                let _ = lock.set(Err(LazyFactorError::FactorizationIncomplete));
            } else {
                let _ = lock.set(Ok(vec![]));
            }
            v.push(lock);
        }
        Arc::new(v)
    };

    // Part A: Direct __rust_dfs_try_push must reject cleared bits before lazy factorization.
    {
        let trap_cache = make_trap_cache(&[2, 4]);
        let mut curr = Prefix {
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(13),
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u64(13)],
            sigma_factors_u64: vec![13],
            active_mask: mask_after_3.clone(),
            sigma_mod24: 13,
        };
        let stop_threshold = Uint::from_u64(1_000_000_000);
        let target_min = Uint::from_u64(1);
        let target_bound = Uint::from_u128(100_000_000_000);
        let suffix_abundance = vec![2u128 << 64; 16];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let boundary_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache = HashMap::new();
        let mut ctx = DfsContext {
            curr: &mut curr,
            components: &comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &target_bound,
            illegal_valuations: &[],
            suffix_abundance: &suffix_abundance,
            count: &count,
            pruned_count: &pruned_count,
            abundance_pruned: &abundance_pruned,
            boundary_pruned: &boundary_pruned,
            completed_weight_scaled: &completed_weight_scaled,
            math_interruptions: &math_interruptions,
            total_weight_scaled: 1,
            active_primes: &active_primes,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: 0,
            max_idx_5: 1,
            lazy_cache: &trap_cache,
            backbone: &backbone,
            saved_states: Vec::new(),
            dyn_min_factors: 0,
            should_explore_memo: false,
            trace_tx: None,
            trace_sink: None,
            start_bound: None,
            end_bound: None,
            work_unit_id: 0,
            step_counter: AtomicU64::new(0),
            shutdown_flag: None,
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        };
        let ptr = (&mut ctx as *mut DfsContext) as u64;
        assert!(
            !__rust_dfs_try_push(ptr, 2),
            "Cleared reverse-sigma bit (p=7) must be rejected"
        );
        assert!(
            !__rust_dfs_try_push(ptr, 4),
            "Cleared forward-sigma bit (p=13) must be rejected"
        );
        assert_eq!(
            math_interruptions.load(Ordering::Relaxed),
            0,
            "Cleared bits must return false before resolve_lazy_factors"
        );
        assert!(
            __rust_dfs_try_push(ptr, 1),
            "Active compatible bit (p=5) must still push"
        );
        __rust_dfs_pop(ptr);
    }

    // Part B: explore_prefix_sequential must never push or expand cleared bits
    // (forward-sigma, reverse-sigma, or directly cleared in initial active_mask).
    {
        let trap_cache = make_trap_cache(&[2, 4, 5, 6, 9]);
        let mask_len = comps.len().div_ceil(64);
        let mut initial_mask_blocks = vec![u64::MAX; mask_len];
        // Directly clear bit 5 (p=17) in the initial mask.
        initial_mask_blocks[0] &= !(1u64 << 5);

        let mut curr = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: crate::state::BitSet::from_blocks(initial_mask_blocks),
            sigma_mod24: 1,
        };
        let stop_threshold = Uint::from_u64(1_000_000);
        let target_min = Uint::from_u64(1);
        let target_bound = Uint::from_u128(10_000_000_000);
        let suffix_abundance = vec![2u128 << 64; 16];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let boundary_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache = HashMap::new();
        let (trace_tx, trace_rx) = crossbeam_channel::unbounded();
        let trace_sink = crate::trace::TraceSink::Channel(trace_tx);

        reset_ffi_dfs_callback_counters();
        explore_prefix_sequential(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &[],
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &boundary_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1,
            &active_primes,
            0,
            &sigma_cache,
            None,
            0,
            1,
            &trap_cache,
            &backbone,
            Some(&trace_sink),
            None,
            None,
            0,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            None,
        );
        drop(trace_sink);

        assert_eq!(
            get_ffi_dfs_callback_counters(),
            (0, 0),
            "explore_prefix_sequential must execute zero FFI DFS callbacks"
        );
        assert_eq!(
            math_interruptions.load(Ordering::Relaxed),
            0,
            "explore_prefix_sequential must never invoke lazy factorization on cleared bits"
        );
        let events: Vec<crate::trace::TraceEvent> = trace_rx.try_iter().collect();
        assert!(
            !events.is_empty(),
            "Expected non-empty trace events for active prefixes"
        );
        for ev in &events {
            assert!(
                !ev.factors.contains(&7)
                    && !ev.factors.contains(&13)
                    && !ev.factors.contains(&17)
                    && !ev.factors.contains(&19)
                    && !ev.factors.contains(&31),
                "Cleared component appeared in visited prefix: {:?}",
                ev.factors
            );
        }
    }
}

#[test]
fn test_explore_prefix_sequential_parity_with_reference_dfs() {
    let comps = make_sigma_conflict_fixture();
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let stop_threshold = Uint::from_u64(500_000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u128(5_000_000_000);
    let suffix_abundance = vec![2u128 << 64; 16];

    for partition in [
        crate::obstruction::Mod3Partition::DivisibleBy3,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ] {
        // 1. Run explore_prefix_sequential
        let mask_len = comps.len().div_ceil(64);
        let mut curr_seq = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: crate::state::BitSet::from_blocks(vec![u64::MAX; mask_len]),
            sigma_mod24: 1,
        };
        let count_seq = AtomicUsize::new(0);
        let pruned_seq = AtomicUsize::new(0);
        let abundance_seq = AtomicUsize::new(0);
        let boundary_seq = AtomicUsize::new(0);
        let completed_seq = AtomicUsize::new(0);
        let interruptions_seq = AtomicUsize::new(0);
        let active_primes_seq = make_active_primes();
        let sigma_cache = HashMap::new();
        let (trace_tx_seq, trace_rx_seq) = crossbeam_channel::unbounded();
        let trace_sink_seq = crate::trace::TraceSink::Channel(trace_tx_seq);

        reset_ffi_dfs_callback_counters();
        explore_prefix_sequential(
            &mut curr_seq,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &[],
            &suffix_abundance,
            &count_seq,
            &pruned_seq,
            &abundance_seq,
            &boundary_seq,
            &completed_seq,
            &interruptions_seq,
            1,
            &active_primes_seq,
            0,
            &sigma_cache,
            None,
            0,
            1,
            &lazy_cache,
            &backbone,
            Some(&trace_sink_seq),
            None,
            None,
            0,
            partition,
            None,
        );
        drop(trace_sink_seq);
        assert_eq!(get_ffi_dfs_callback_counters(), (0, 0));
        let events_seq: Vec<crate::trace::TraceEvent> = trace_rx_seq.try_iter().collect();

        // 2. Run reference recursive DFS (matching tests.rs:L2669-L2710 active_mask semantics
        // plus post-order evaluate_omitted_tail on non-root nodes and root prefix).
        let count_ref = AtomicUsize::new(0);
        let pruned_ref = AtomicUsize::new(0);
        let abundance_ref = AtomicUsize::new(0);
        let boundary_ref = AtomicUsize::new(0);
        let completed_ref = AtomicUsize::new(0);
        let interruptions_ref = AtomicUsize::new(0);
        let active_primes_ref = make_active_primes();
        let (trace_tx_ref, trace_rx_ref) = crossbeam_channel::unbounded();
        let trace_sink_ref = crate::trace::TraceSink::Channel(trace_tx_ref);
        let step_counter_ref = AtomicU64::new(0);

        #[allow(clippy::too_many_arguments)]
        fn run_ref_dfs(
            curr: &mut Prefix,
            next_start: usize,
            is_root: bool,
            comps: &[PrimePower],
            stop_threshold: &Uint,
            target_min: &Uint,
            target_bound: &Uint,
            suffix_abundance: &[u128],
            count: &AtomicUsize,
            pruned_count: &AtomicUsize,
            abundance_pruned: &AtomicUsize,
            boundary_pruned: &AtomicUsize,
            completed_weight_scaled: &AtomicUsize,
            math_interruptions: &AtomicUsize,
            active_primes: &Arc<[AtomicU64]>,
            sigma_cache: &crate::math_utils::SigmaCache,
            lazy_cache: &crate::backbone::LazyFactorCache,
            backbone: &crate::backbone::SearchBackbone,
            trace_sink: &crate::trace::TraceSink,
            step_counter: &AtomicU64,
            partition: crate::obstruction::Mod3Partition,
        ) {
            let trace_emitter: Option<&dyn crate::trace::TraceEmitter> =
                Some(trace_sink as &dyn crate::trace::TraceEmitter);
            for j in next_start..comps.len() {
                let word = j / 64;
                let bit = j % 64;
                if word >= curr.active_mask.len() || (curr.active_mask[word] & (1u64 << bit)) == 0 {
                    continue;
                }
                let c = &comps[j];
                if partition == crate::obstruction::Mod3Partition::DivisibleBy3
                    && curr.factors.is_empty()
                    && c.p != 3
                {
                    continue;
                }
                if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && c.p == 3 {
                    continue;
                }
                if curr.factors.contains(&c.p) {
                    continue;
                }
                let (Some(new_n), Some(new_s)) =
                    (curr.n_l.checked_mul(c.val), curr.s_l.checked_mul(c.sigma))
                else {
                    continue;
                };
                if new_n > *target_bound {
                    continue;
                }
                let mut new_mask = curr.active_mask.to_vec();
                for (w_idx, w) in backbone.compatibility_matrix[j].iter().enumerate() {
                    if w_idx < new_mask.len() {
                        new_mask[w_idx] &= *w;
                    }
                }
                let mut new_factors = curr.factors.clone();
                new_factors.push(c.p);
                let mut new_sf = curr.sigma_factors.clone();
                new_sf.extend_from_slice(&c.sigma_factors);
                let mut new_sf64 = curr.sigma_factors_u64.clone();
                for f in &c.sigma_factors {
                    if let Ok(v) = u64::try_from(*f) {
                        new_sf64.push(v);
                    }
                }
                let mut next_prefix = Prefix {
                    n_l: new_n,
                    s_l: new_s,
                    last_idx: j + 1,
                    factors: new_factors,
                    sigma_factors: new_sf,
                    sigma_factors_u64: new_sf64,
                    active_mask: new_mask.into(),
                    sigma_mod24: u32::try_from(new_s % Uint::from_u64(24)).unwrap_or(0),
                };
                let should_explore = check_and_evaluate_node(
                    &mut next_prefix,
                    comps,
                    stop_threshold,
                    target_min,
                    target_bound,
                    &[],
                    suffix_abundance,
                    count,
                    pruned_count,
                    abundance_pruned,
                    completed_weight_scaled,
                    math_interruptions,
                    1,
                    active_primes,
                    sigma_cache,
                    None,
                    0,
                    1,
                    backbone,
                    trace_emitter,
                    0,
                    step_counter,
                    partition,
                );
                if should_explore {
                    run_ref_dfs(
                        &mut next_prefix,
                        j + 1,
                        false,
                        comps,
                        stop_threshold,
                        target_min,
                        target_bound,
                        suffix_abundance,
                        count,
                        pruned_count,
                        abundance_pruned,
                        boundary_pruned,
                        completed_weight_scaled,
                        math_interruptions,
                        active_primes,
                        sigma_cache,
                        lazy_cache,
                        backbone,
                        trace_sink,
                        step_counter,
                        partition,
                    );
                }
            }
            if !is_root
                || (partition == crate::obstruction::Mod3Partition::CoprimeTo3
                    && curr.factors.is_empty()
                    && curr.n_l == Uint::one()
                    && curr.s_l == Uint::one())
            {
                let mut tail_ctx = DfsContext {
                    curr,
                    components: comps,
                    stop_threshold,
                    target_min,
                    target_bound,
                    illegal_valuations: &[],
                    suffix_abundance,
                    count,
                    pruned_count,
                    abundance_pruned,
                    boundary_pruned,
                    completed_weight_scaled,
                    math_interruptions,
                    total_weight_scaled: 1,
                    active_primes,
                    sigma_cache,
                    reporter: None,
                    max_idx_3: 0,
                    max_idx_5: 1,
                    lazy_cache,
                    backbone,
                    saved_states: Vec::new(),
                    dyn_min_factors: 0,
                    should_explore_memo: false,
                    trace_tx: None,
                    trace_sink: Some(trace_sink),
                    start_bound: None,
                    end_bound: None,
                    work_unit_id: 0,
                    step_counter: AtomicU64::new(step_counter.load(Ordering::Relaxed)),
                    shutdown_flag: None,
                    partition,
                };
                evaluate_omitted_tail(&mut tail_ctx);
                step_counter.store(
                    tail_ctx.step_counter.load(Ordering::Relaxed),
                    Ordering::Relaxed,
                );
            }
        }

        let mut curr_ref = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: crate::state::BitSet::from_blocks(vec![u64::MAX; mask_len]),
            sigma_mod24: 1,
        };
        run_ref_dfs(
            &mut curr_ref,
            0,
            true,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &suffix_abundance,
            &count_ref,
            &pruned_ref,
            &abundance_ref,
            &boundary_ref,
            &completed_ref,
            &interruptions_ref,
            &active_primes_ref,
            &sigma_cache,
            &lazy_cache,
            &backbone,
            &trace_sink_ref,
            &step_counter_ref,
            partition,
        );
        drop(trace_sink_ref);
        let events_ref: Vec<crate::trace::TraceEvent> = trace_rx_ref.try_iter().collect();

        assert_eq!(
            count_seq.load(Ordering::Relaxed),
            count_ref.load(Ordering::Relaxed),
            "Valid leaf count mismatch for {:?}",
            partition
        );
        assert_eq!(
            pruned_seq.load(Ordering::Relaxed),
            pruned_ref.load(Ordering::Relaxed),
            "Pruned count mismatch for {:?}",
            partition
        );
        assert_eq!(
            abundance_seq.load(Ordering::Relaxed),
            abundance_ref.load(Ordering::Relaxed),
            "Abundance pruned mismatch for {:?}",
            partition
        );
        assert_eq!(
            interruptions_seq.load(Ordering::Relaxed),
            interruptions_ref.load(Ordering::Relaxed),
            "Math interruptions mismatch for {:?}",
            partition
        );
        assert_eq!(
            events_seq.len(),
            events_ref.len(),
            "Trace event count mismatch for {:?}",
            partition
        );
        for (a, b) in events_seq.iter().zip(events_ref.iter()) {
            assert_eq!(a.factors, b.factors);
            assert_eq!(a.n_l, b.n_l);
            assert_eq!(a.s_l, b.s_l);
            assert_eq!(a.verification_status, b.verification_status);
        }
    }
}

#[test]
fn test_explore_prefix_sequential_shutdown_and_empty_mask_compatibility() {
    let comps = make_sigma_conflict_fixture();
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

    let stop_threshold = Uint::from_u64(500_000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u128(5_000_000_000);
    let suffix_abundance = vec![2u128 << 64; 16];
    let sigma_cache = HashMap::new();

    // 1. Cooperative shutdown: immediate exit when shutdown_flag is true.
    {
        let mask_len = comps.len().div_ceil(64);
        let mut curr = Prefix {
            n_l: Uint::one(),
            s_l: Uint::one(),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: crate::state::BitSet::from_blocks(vec![u64::MAX; mask_len]),
            sigma_mod24: 1,
        };
        let shutdown = std::sync::atomic::AtomicBool::new(true);
        let count = AtomicUsize::new(0);
        let pruned = AtomicUsize::new(0);
        let abundance = AtomicUsize::new(0);
        let boundary = AtomicUsize::new(0);
        let completed = AtomicUsize::new(0);
        let interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();

        explore_prefix_sequential(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &[],
            &suffix_abundance,
            &count,
            &pruned,
            &abundance,
            &boundary,
            &completed,
            &interruptions,
            1,
            &active_primes,
            0,
            &sigma_cache,
            None,
            0,
            1,
            &lazy_cache,
            &backbone,
            None,
            None,
            None,
            0,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            Some(&shutdown),
        );
        assert_eq!(count.load(Ordering::Relaxed), 0);
        assert_eq!(pruned.load(Ordering::Relaxed), 0);
        assert!(curr.factors.is_empty());
        assert_eq!(curr.n_l, Uint::one());
    }

    // 2. Empty BitSet compatibility: bare Prefix from make_prefix(1, 1, 0) is treated as unmasked.
    {
        let mut curr = make_prefix(1, 1, 0);
        assert!(curr.active_mask.is_empty());
        let count = AtomicUsize::new(0);
        let pruned = AtomicUsize::new(0);
        let abundance = AtomicUsize::new(0);
        let boundary = AtomicUsize::new(0);
        let completed = AtomicUsize::new(0);
        let interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();

        let (trace_tx, trace_rx) = crossbeam_channel::unbounded();
        let trace_sink = crate::trace::TraceSink::Channel(trace_tx);

        explore_prefix_sequential(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &[],
            &suffix_abundance,
            &count,
            &pruned,
            &abundance,
            &boundary,
            &completed,
            &interruptions,
            1,
            &active_primes,
            0,
            &sigma_cache,
            None,
            0,
            1,
            &lazy_cache,
            &backbone,
            Some(&trace_sink),
            None,
            None,
            0,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            None,
        );
        drop(trace_sink);
        let events: Vec<crate::trace::TraceEvent> = trace_rx.try_iter().collect();
        assert!(
            count.load(Ordering::Relaxed)
                + pruned.load(Ordering::Relaxed)
                + abundance.load(Ordering::Relaxed)
                > 0
                || !events.is_empty(),
            "Empty active_mask must be treated as unmasked and explore children"
        );
    }
}

#[test]
#[ignore = "Manual release-mode benchmark comparing unmasked scan vs active-mask Rust DFS"]
fn bench_active_mask_rust_dfs_vs_unmasked_scan() {
    use primal::Sieve;

    // Build a realistic fixed prefix table of odd prime squares p^2 for p in [3..=199] (45 components).
    let sieve = Sieve::new(200);
    let primes: Vec<u64> = sieve
        .primes_from(3)
        .take_while(|&p| p <= 199)
        .map(|p| p as u64)
        .collect();
    let comps: Vec<PrimePower> = primes
        .iter()
        .map(|&p| {
            let p_u = Uint::from_u64(p);
            let val = p_u * p_u;
            let sigma = val + p_u + Uint::one();
            let sigma_u64 = sigma.as_u64();
            let mut rem = sigma_u64;
            let mut s_factors = Vec::new();
            let mut d = 2u64;
            while d * d <= rem {
                if rem % d == 0 {
                    s_factors.push(Uint::from_u64(d));
                    while rem % d == 0 {
                        rem /= d;
                    }
                }
                d += 1;
            }
            if rem > 1 {
                s_factors.push(Uint::from_u64(rem));
            }
            let shifted = sigma << 64;
            let div_res: Uint = shifted / val;
            let mut ab = div_res.as_u128();
            if shifted % val != Uint::zero() {
                ab += 1;
            }
            PrimePower {
                p,
                two_e: 2,
                val,
                sigma,
                sigma_factors: s_factors,
                needs_rho: vec![],
                abundance_fp: ab,
            }
        })
        .collect();

    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let mask_len = comps.len().div_ceil(64);
    let stop_threshold = Uint::from_u128(10_000_000_000_000);
    let target_min = Uint::from_u64(1);
    let target_bound = Uint::from_u128(100_000_000_000_000_000);
    let suffix_abundance = vec![2u128 << 64; 32];
    let sigma_cache = HashMap::new();

    // Baseline ("before"): unmasked sequential scan (ignoring active_mask, as ualbf_dfs_loop_impl did).
    let mut curr_before = Prefix {
        n_l: Uint::one(),
        s_l: Uint::one(),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: crate::state::BitSet::new(), // unmasked
        sigma_mod24: 1,
    };
    let count_b = AtomicUsize::new(0);
    let pruned_b = AtomicUsize::new(0);
    let abundance_b = AtomicUsize::new(0);
    let boundary_b = AtomicUsize::new(0);
    let completed_b = AtomicUsize::new(0);
    let interruptions_b = AtomicUsize::new(0);
    let active_primes_b = make_active_primes();
    let t0_before = std::time::Instant::now();
    explore_prefix_sequential(
        &mut curr_before,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &count_b,
        &pruned_b,
        &abundance_b,
        &boundary_b,
        &completed_b,
        &interruptions_b,
        1,
        &active_primes_b,
        0,
        &sigma_cache,
        None,
        0,
        1,
        &lazy_cache,
        &backbone,
        None,
        None,
        None,
        0,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        None,
    );
    let elapsed_before = t0_before.elapsed();
    let visited_before = count_b.load(Ordering::Relaxed)
        + pruned_b.load(Ordering::Relaxed)
        + abundance_b.load(Ordering::Relaxed);

    // After: active_mask bit-scanning Rust DFS with zero per-node FFI callbacks.
    let mut curr_after = Prefix {
        n_l: Uint::one(),
        s_l: Uint::one(),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: crate::state::BitSet::from_blocks(vec![u64::MAX; mask_len]),
        sigma_mod24: 1,
    };
    let count_a = AtomicUsize::new(0);
    let pruned_a = AtomicUsize::new(0);
    let abundance_a = AtomicUsize::new(0);
    let boundary_a = AtomicUsize::new(0);
    let completed_a = AtomicUsize::new(0);
    let interruptions_a = AtomicUsize::new(0);
    let active_primes_a = make_active_primes();
    reset_ffi_dfs_callback_counters();
    let t0_after = std::time::Instant::now();
    explore_prefix_sequential(
        &mut curr_after,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &count_a,
        &pruned_a,
        &abundance_a,
        &boundary_a,
        &completed_a,
        &interruptions_a,
        1,
        &active_primes_a,
        0,
        &sigma_cache,
        None,
        0,
        1,
        &lazy_cache,
        &backbone,
        None,
        None,
        None,
        0,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        None,
    );
    let elapsed_after = t0_after.elapsed();
    let visited_after = count_a.load(Ordering::Relaxed)
        + pruned_a.load(Ordering::Relaxed)
        + abundance_a.load(Ordering::Relaxed);
    let ffi_calls = get_ffi_dfs_callback_counters();

    println!(
        "BENCHMARK ({} components): BEFORE (unmasked) = {:?}, visited={} | AFTER (active_mask) = {:?}, visited={}, ffi_calls={:?}",
        comps.len(),
        elapsed_before,
        visited_before,
        elapsed_after,
        visited_after,
        ffi_calls
    );
    assert_eq!(ffi_calls, (0, 0));
    assert!(
        visited_after < visited_before,
        "Active-mask scan must visit strictly fewer nodes than unmasked scan ({} vs {})",
        visited_after,
        visited_before
    );
}

#[test]
fn test_cert_find_bad_mod8_prime_factor_large_prime_powers() {
    use crate::math::factorization::{
        clear_compositeness_witnesses, get_compositeness_witnesses,
        is_compositeness_witness_recording_enabled, quick_factor_u256,
    };

    let was_enabled = is_compositeness_witness_recording_enabled();
    clear_compositeness_witnesses();

    for (p, two_e) in [(11u64, 16u32), (23u64, 12u32), (3u64, 36u32)] {
        let s = cert_sigma_prime_pow(p, two_e)
            .unwrap_or_else(|| panic!("sigma({}^{}) should fit in Uint", p, two_e));
        let got = cert_find_bad_mod8_prime_factor(s);

        let expected = {
            let _guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
            quick_factor_u256(s)
                .factors()
                .iter()
                .filter_map(|f| f.try_as_u64())
                .filter(|&q| q != 2 && (q % 8 == 5 || q % 8 == 7))
                .min()
        };
        assert_eq!(
            got, expected,
            "unexpected bad mod-8 prime factor for sigma({}^{}) = {}",
            p, two_e, s
        );

        if let Some(q) = got {
            assert!(cert_is_prime(q), "returned factor {} must be prime", q);
            assert!(
                q != 2 && (q % 8 == 5 || q % 8 == 7),
                "returned factor {} must satisfy q != 2 and q % 8 in {{5, 7}}",
                q
            );
            assert_eq!(
                s % Uint::from_u64(q),
                Uint::zero(),
                "returned factor {} must divide sigma({}^{}) = {}",
                q,
                p,
                two_e,
                s
            );
        }
    }

    assert_eq!(
        is_compositeness_witness_recording_enabled(),
        was_enabled,
        "witness recording flag must be restored after cert_find_bad_mod8_prime_factor"
    );
    assert!(
        get_compositeness_witnesses().is_empty(),
        "cert_find_bad_mod8_prime_factor must not leak compositeness witnesses globally"
    );
}

#[test]
fn test_proof_tree_sieve_cache_reuse_across_descendants() {
    // Full proof tree emission should populate and reuse the (p, e) sieve cache across descendants.
    let mut tree_ctx = ProofTreeBuildCtx::new(None, false);
    let _tree = build_proof_tree_node(
        &CertBranchState::root(),
        Uint::from_u128(1_000_000_000_000),
        &mut tree_ctx,
    )
    .expect("build_proof_tree_node should succeed");
    assert!(
        tree_ctx.sieve_cache_len() > 0,
        "expected sieve_cache to be populated during proof-tree emission"
    );
    assert!(
        tree_ctx.sieve_cache_hits() > 0,
        "expected descendant nodes to reuse cached (p, e) sieve entries"
    );

    // Explicitly verify that an ancestor (11, 8) (sigma(11^16)) is cached once and reused by a descendant.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let parent = CertBranchState::root()
        .with_excluded(3)
        .with_exact(11, 8)
        .expect("11^16 should fit in Uint");
    let big_bound = parent.prefix_prod * Uint::from_u64(17 * 17);
    let _parent_node = build_proof_tree_node(&parent, big_bound, &mut ctx)
        .expect("parent node evaluation should succeed");
    let len_after_parent = ctx.sieve_cache_len();
    let hits_after_parent = ctx.sieve_cache_hits();
    assert!(
        len_after_parent >= 1,
        "expected (11, 8) to be inserted into sieve_cache"
    );

    let child = parent.with_excluded(5);
    let _child_node = build_proof_tree_node(&child, big_bound, &mut ctx)
        .expect("child node evaluation should succeed");
    assert!(
        ctx.sieve_cache_hits() > hits_after_parent,
        "expected descendant visiting (11, 8) to hit sieve_cache (before={}, after={})",
        hits_after_parent,
        ctx.sieve_cache_hits()
    );
}

#[test]
fn test_proof_tree_sieve_mod3_evaluation_when_3_divides_branch() {
    // sigma(7^2) = 57 = 3 * 19: not divisible by 5, divisible by 3, and no prime factor 5 or 7 mod 8.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let bound = Uint::from_u128(1_000_000_000_000);

    // 1. In a branch where 3 does NOT divide N, (7, 1) must be cached without triggering SieveMod3.
    let coprime3_state = CertBranchState::root()
        .with_excluded(3)
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let coprime3_node = build_proof_tree_node(&coprime3_state, Uint::from_u64(49 * 25), &mut ctx)
        .expect("coprime-to-3 branch should succeed");
    assert!(
        !matches!(
            coprime3_node,
            crate::trace::CertTreeNode::Leaf {
                reason: crate::trace::CertLeafReason::SieveMod3 { .. }
            }
        ),
        "SieveMod3 must not fire when 3 does not divide the branch; got {:?}",
        coprime3_node
    );
    let hits_before = ctx.sieve_cache_hits();

    // 2. In a branch where 3 | N (via higher_divs), reusing the same ctx hits the cached (7, 1)
    //    entry and immediately prunes with SieveMod3 { p: 7, e: 1 }.
    let div3_higher_state = CertBranchState::root()
        .with_higher(3, 1)
        .expect("3^4 higher_div should succeed")
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let div3_higher_node = build_proof_tree_node(&div3_higher_state, bound, &mut ctx)
        .expect("div-by-3 (higher) branch should succeed");
    assert!(
        matches!(
            div3_higher_node,
            crate::trace::CertTreeNode::Leaf {
                reason: crate::trace::CertLeafReason::SieveMod3 { p: 7, e: 1 }
            }
        ),
        "expected Leaf(SieveMod3 {{ p: 7, e: 1 }}), got {:?}",
        div3_higher_node
    );
    assert!(
        ctx.sieve_cache_hits() > hits_before,
        "expected SieveMod3 check to reuse cached (7, 1) entry"
    );

    // 3. In a branch where 3 | N via exact_vals (3^4, sigma(3^4) = 121 = 11^2 has no mod5/mod3/mod8 kill),
    //    (7, 1) also triggers SieveMod3 { p: 7, e: 1 }.
    let div3_exact_state = CertBranchState::root()
        .with_exact(3, 2)
        .expect("3^4 should fit in Uint")
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let div3_exact_node = build_proof_tree_node(&div3_exact_state, bound, &mut ctx)
        .expect("div-by-3 (exact) branch should succeed");
    assert!(
        matches!(
            div3_exact_node,
            crate::trace::CertTreeNode::Leaf {
                reason: crate::trace::CertLeafReason::SieveMod3 { p: 7, e: 1 }
            }
        ),
        "expected Leaf(SieveMod3 {{ p: 7, e: 1 }}), got {:?}",
        div3_exact_node
    );
}

#[test]
fn test_pure_mode_prunes_coprime_to_3_prefix_with_max_allowed_ge_3() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");
    assert_eq!(crate::policy::get_proof_mode(), "pure");

    // Components include 3^2 at index 0 to prove CoprimeTo3 partition rule alone raises min_suffix_p >= 5.
    let mut comps = Vec::new();
    for &p in &[3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // Allows 3 distinct odd prime squares from comps[0..] (3^2*5^2*7^2 = 11025 <= 200000,
    // 3^2*5^2*7^2*11^2 = 1334025 > 200000).
    let target_bound = Uint::from_u64(200_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let mut curr = Prefix {
        n_l: Uint::from_u64(1),
        s_l: Uint::from_u64(1),
        last_idx: 0,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 1,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(
        max_allowed >= 3,
        "Expected max_allowed_universe >= 3, got {}",
        max_allowed
    );
    // Offset-0 static bound at k >= 3 exceeds 2.0, so old pure mode could NOT prune.
    assert!(
        suffix_abundance[max_allowed] > (2u128 << 64),
        "Expected offset-0 STATIC_SUFFIX_BOUNDS[{}] > 2.0",
        max_allowed
    );

    let tmp_dir = TempTestDir::new("pure_coprime3_offset_prune");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::CoprimeTo3,
    );
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune CoprimeTo3 prefix with max_allowed >= 3 via offset bound"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional")
    );
}

#[test]
fn test_pure_mode_prunes_deep_prefix_min_prime_ge_11_and_max_allowed_ge_3() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");

    let mut comps = Vec::new();
    for &p in &[3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    // Index 3 starts at p = 11, so min_prime_in_suffix[3] == 11.
    assert_eq!(backbone.min_prime_in_suffix[3], 11);

    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // n_l = 1000, 11^2 * 13^2 * 17^2 = 5_909_761 -> 1000 * 5_909_761 <= 10^10,
    // while 4 factors * 1000 > 10^10, so max_allowed_universe == 3.
    let target_bound = Uint::from_u64(10_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();
    let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let mut curr = Prefix {
        n_l: Uint::from_u64(1000),
        s_l: Uint::from_u64(1500), // abundancy 1.5; 1.5 * offset(p>=11, k=3 ≈ 1.266) ≈ 1.899 < 2.0
        last_idx: 3,
        factors: vec![3],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 13,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(
        max_allowed >= 3,
        "Expected max_allowed_universe >= 3, got {}",
        max_allowed
    );

    let tmp_dir = TempTestDir::new("pure_deep_prefix_ge_11");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        max_idx_3,
        max_idx_5,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune deep prefix with min_prime_in_suffix >= 11 and max_allowed >= 3"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional")
    );
}

#[test]
fn test_pure_mode_prunes_deep_prefix_min_prime_ge_61_via_omitted_tail_fallback() {
    let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
    crate::lean_ffi::initialize_lean_runtime();
    struct ProofModeReset;
    impl Drop for ProofModeReset {
        fn drop(&mut self) {
            std::env::remove_var("UALBF_PROOF_MODE");
        }
    }
    let _reset = ProofModeReset;
    std::env::remove_var("UALBF_PROOF_MODE");

    let mut comps = Vec::new();
    for &p in &[3u64, 61, 67, 71, 73, 79] {
        comps.push(make_test_prime_power(p, 2));
    }
    let lazy_cache = make_lazy_cache(comps.len());
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    assert_eq!(backbone.min_prime_in_suffix[1], 61);

    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u32(10).pow(35);
    // 61^2 * 67^2 * 71^2 = 84_280_177_561 -> allows >= 3 factors with n_l = 100.
    let target_bound = Uint::from_u128(100_000_000_000_000);
    let suffix_abundance: Vec<u128> = (0..=128u32)
        .map(crate::lean_ffi::get_static_suffix_bound)
        .collect();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let active_primes = make_active_primes();

    let mut curr = Prefix {
        n_l: Uint::from_u64(100),
        s_l: Uint::from_u64(150),
        last_idx: 1,
        factors: vec![3],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: vec![u64::MAX; comps.len().div_ceil(64)].into(),
        sigma_mod24: 13,
    };

    let max_allowed = backbone.max_allowed_factors(curr.last_idx, curr.n_l, target_bound);
    assert!(max_allowed >= 3);

    let tmp_dir = TempTestDir::new("pure_deep_prefix_ge_61");
    let trace_path = tmp_dir.path().join("trace.jsonl");
    let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
    let tx = tw.sender.clone();
    let explore = check_and_evaluate_node(
        &mut curr,
        &comps,
        &stop_threshold,
        &target_min,
        &target_bound,
        &[],
        &suffix_abundance,
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        &AtomicUsize::new(0),
        1000,
        &active_primes,
        &sigma_cache,
        None,
        0,
        0,
        &backbone,
        Some(&tx),
        0,
        &AtomicU64::new(0),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    drop(tx);
    let _ = tw.finish();

    assert!(
        !explore,
        "Pure mode must prune deep prefix with min_prime_in_suffix >= 61 via omitted-tail bound"
    );
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(&trace_path)
        .expect("read trace.jsonl")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSON"))
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(
        lines[0].get("reason").and_then(|v| v.as_str()),
        Some("unconditional_starvation")
    );
    assert_eq!(
        lines[0].get("verification_status").and_then(|v| v.as_str()),
        Some("lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional")
    );
}

#[test]
fn test_compute_best_15_from_top_abundances_saturates_without_panicking() {
    // 1. Saturation via top_abundances product exceeding u128::MAX.
    let huge_ab = u128::MAX;
    let (sat_top, tail_padded_top) = super::bounds::compute_best_15_from_top_abundances(
        &[huge_ab, huge_ab, huge_ab],
        3,
        3,
        Uint::one() << 64,
    );
    assert_eq!(sat_top, u128::MAX);
    assert!(!tail_padded_top);

    // 2. Saturation via tail_multiplier_fp padding exceeding u128::MAX.
    let huge_tail_mult = Uint::from_u128(u128::MAX);
    let (sat_tail, tail_padded_tail) =
        super::bounds::compute_best_15_from_top_abundances(&[1u128 << 64], 1, 10, huge_tail_mult);
    assert_eq!(sat_tail, u128::MAX);
    assert!(tail_padded_tail);
}
