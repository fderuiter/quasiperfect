use super::*;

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
            sigma_mod72: 13,
            sigma_mod5: 3,
            special_factor_parity: 0,
            euler_num: Uint::from_u64(3),
            euler_den: Uint::from_u64(2),
            euler_overflowed: false,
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
        let undo_stride = curr.active_mask.len();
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
            undo_slab: vec![0u64; 64 * undo_stride],
            undo_stride,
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
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
            euler_num: Uint::one(),
            euler_den: Uint::one(),
            euler_overflowed: false,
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
        explore_prefix_with_shutdown(ExploreParams {
            start_bound: None,
            end_bound: None,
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
            trace_sink: Some(&trace_sink),
            work_unit_id: 0,
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            shutdown_flag: None,
        });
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
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
            euler_num: Uint::one(),
            euler_den: Uint::one(),
            euler_overflowed: false,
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
        explore_prefix_with_shutdown(ExploreParams {
            start_bound: None,
            end_bound: None,
            curr: &mut curr_seq,
            components: &comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &target_bound,
            illegal_valuations: &[],
            suffix_abundance: &suffix_abundance,
            count: &count_seq,
            pruned_count: &pruned_seq,
            abundance_pruned: &abundance_seq,
            boundary_pruned: &boundary_seq,
            completed_weight_scaled: &completed_seq,
            math_interruptions: &interruptions_seq,
            total_weight_scaled: 1,
            active_primes: &active_primes_seq,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: 0,
            max_idx_5: 1,
            lazy_cache: &lazy_cache,
            backbone: &backbone,
            trace_sink: Some(&trace_sink_seq),
            work_unit_id: 0,
            partition,
            shutdown_flag: None,
        });
        drop(trace_sink_seq);
        assert_eq!(get_ffi_dfs_callback_counters(), (0, 0));
        let events_seq: Vec<crate::trace::TraceEvent> = trace_rx_seq.try_iter().collect();

        // 2. Run reference recursive DFS (matching active_mask semantics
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
                let (euler_num, euler_den, euler_overflowed) =
                    Prefix::compute_euler_product(&new_factors);
                let mut next_prefix = Prefix {
                    n_l: new_n,
                    s_l: new_s,
                    last_idx: j + 1,
                    factors: new_factors,
                    sigma_factors: new_sf,
                    sigma_factors_u64: new_sf64,
                    active_mask: new_mask.into(),
                    sigma_mod24: u32::try_from(new_s % Uint::from_u64(24)).unwrap_or(0),
                    sigma_mod72: u8::try_from(new_s % Uint::from_u64(72)).unwrap_or(0),
                    sigma_mod5: u8::try_from(new_s % Uint::from_u64(5)).unwrap_or(0),
                    special_factor_parity: 0,
                    euler_num,
                    euler_den,
                    euler_overflowed,
                };
                let eval_ctx = TestEvalContextBuilder::new(comps, backbone)
                    .stop_threshold(stop_threshold)
                    .target_min(target_min)
                    .target_bound(target_bound)
                    .suffix_abundance(suffix_abundance)
                    .count(count)
                    .pruned_count(pruned_count)
                    .abundance_pruned(abundance_pruned)
                    .completed_weight_scaled(completed_weight_scaled)
                    .math_interruptions(math_interruptions)
                    .total_weight_scaled(1)
                    .active_primes(active_primes)
                    .sigma_cache(sigma_cache)
                    .max_idx_5(1)
                    .trace_tx(trace_emitter)
                    .step_counter(step_counter)
                    .partition(partition);
                let should_explore = check_and_evaluate_node(&next_prefix, &eval_ctx.build());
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
                let undo_stride = curr.active_mask.len();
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
                    undo_slab: vec![0u64; 64 * undo_stride],
                    undo_stride,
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
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
            euler_num: Uint::one(),
            euler_den: Uint::one(),
            euler_overflowed: false,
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
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
            euler_num: Uint::one(),
            euler_den: Uint::one(),
            euler_overflowed: false,
        };
        let shutdown = std::sync::atomic::AtomicBool::new(true);
        let count = AtomicUsize::new(0);
        let pruned = AtomicUsize::new(0);
        let abundance = AtomicUsize::new(0);
        let boundary = AtomicUsize::new(0);
        let completed = AtomicUsize::new(0);
        let interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();

        explore_prefix_with_shutdown(ExploreParams {
            start_bound: None,
            end_bound: None,
            curr: &mut curr,
            components: &comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &target_bound,
            illegal_valuations: &[],
            suffix_abundance: &suffix_abundance,
            count: &count,
            pruned_count: &pruned,
            abundance_pruned: &abundance,
            boundary_pruned: &boundary,
            completed_weight_scaled: &completed,
            math_interruptions: &interruptions,
            total_weight_scaled: 1,
            active_primes: &active_primes,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: 0,
            max_idx_5: 1,
            lazy_cache: &lazy_cache,
            backbone: &backbone,
            trace_sink: None,
            work_unit_id: 0,
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            shutdown_flag: Some(&shutdown),
        });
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

        explore_prefix_with_shutdown(ExploreParams {
            start_bound: None,
            end_bound: None,
            curr: &mut curr,
            components: &comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &target_bound,
            illegal_valuations: &[],
            suffix_abundance: &suffix_abundance,
            count: &count,
            pruned_count: &pruned,
            abundance_pruned: &abundance,
            boundary_pruned: &boundary,
            completed_weight_scaled: &completed,
            math_interruptions: &interruptions,
            total_weight_scaled: 1,
            active_primes: &active_primes,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: 0,
            max_idx_5: 1,
            lazy_cache: &lazy_cache,
            backbone: &backbone,
            trace_sink: Some(&trace_sink),
            work_unit_id: 0,
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            shutdown_flag: None,
        });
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
