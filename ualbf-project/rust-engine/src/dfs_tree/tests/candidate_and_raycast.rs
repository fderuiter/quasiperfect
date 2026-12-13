use super::*;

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
        curr_valid.sigma_mod72 = 19;
        curr_valid.sigma_mod5 = 1;
        curr_valid.sigma_chi16 = 1;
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
        curr_exact_abundancy.sigma_mod72 = 19;
        curr_exact_abundancy.sigma_mod5 = 1;
        curr_exact_abundancy.sigma_chi16 = 1;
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
        curr_overflow.sigma_mod72 = 19;
        curr_overflow.sigma_mod5 = 1;
        curr_overflow.sigma_chi16 = 1;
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
        curr_exact.sigma_mod72 = 19;
        curr_exact.sigma_mod5 = 1;
        curr_exact.sigma_chi16 = 1;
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
        curr_exceeded.sigma_mod72 = 19;
        curr_exceeded.sigma_mod5 = 1;
        curr_exceeded.sigma_chi16 = 1;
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
            curr_touchard.sigma_mod72 = res as u8;
            curr_touchard.sigma_mod5 = 1;
            curr_touchard.sigma_chi16 = 1;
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
    curr_inconclusive.sigma_mod72 = 19;
    curr_inconclusive.sigma_mod5 = 1;
    curr_inconclusive.sigma_chi16 = 1;

    let eval_ctx_inc = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold_zero)
        .target_min(&target_min)
        .target_bound(&tb)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .pruned_count(&pruned_count)
        .math_interruptions(&math_interruptions)
        .total_weight_scaled(1)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(100)
        .max_idx_5(100)
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let res_inconclusive = check_and_evaluate_node(&curr_inconclusive, &eval_ctx_inc.build());
    assert!(
        res_inconclusive,
        "Inconclusive raycasting must return true for DFS fallback"
    );

    // Case 2: Handled raycasting -> check_and_evaluate_node returns false
    let mut curr_handled = make_prefix(100, 195, 0);
    curr_handled.active_mask = vec![0; 1].into();
    curr_handled.factors = vec![3, 5, 7, 11, 13, 17, 19];
    curr_handled.sigma_mod24 = 3;

    let eval_ctx_handled = TestEvalContextBuilder::new(&comps, &backbone)
        .stop_threshold(&stop_threshold)
        .target_min(&target_min)
        .target_bound(&tb)
        .illegal_valuations(&illegal_valuations)
        .suffix_abundance(&suffix_abundance)
        .pruned_count(&pruned_count)
        .math_interruptions(&math_interruptions)
        .total_weight_scaled(1)
        .active_primes(&active_primes)
        .sigma_cache(&sigma_cache)
        .max_idx_3(100)
        .max_idx_5(100)
        .partition(crate::obstruction::Mod3Partition::DivisibleBy3);
    let res_handled = check_and_evaluate_node(&curr_handled, &eval_ctx_handled.build());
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
    let mut curr_3_two = make_prefix(100, 199, 9);
    curr_3_two.factors = vec![3];
    curr_3_two.sigma_mod72 = 19;
    curr_3_two.sigma_mod5 = 1;
    curr_3_two.sigma_chi16 = 1;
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
    let mut curr_3_five = make_prefix(100, 199, 6);
    curr_3_five.factors = vec![3];
    curr_3_five.sigma_mod72 = 19;
    curr_3_five.sigma_mod5 = 1;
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

    // 3. Pure mode, coprime to 3 with 6 possible factors -> pruned with lean 9-factor theorem
    let mut curr_c3 = make_prefix(100, 199, 4);
    curr_c3.sigma_mod72 = 19;
    curr_c3.sigma_mod5 = 1;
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
        } => assert_eq!(
            dynamic_min_factors,
            crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize
        ),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // 4. Pure mode, coprime to 15 with 6 possible factors -> pruned with lean coprime-15 theorem
    let mut curr_c15 = make_prefix(100, 199, 4);
    curr_c15.sigma_mod72 = 19;
    curr_c15.sigma_mod5 = 1;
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
        } => assert_eq!(
            dynamic_min_factors,
            crate::manifest_constants::PRASAD_SUNITHA_PROOF_BOUND as usize
        ),
        other => panic!("Expected MinFactors, got {:?}", other),
    }

    // --- AXIOMATIC MODE ---
    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");

    // 5. Axiomatic mode, 3-divisible with 5 possible factors -> pruned with lean 7-factor theorem (no gap)
    let mut curr_ax_gap = make_prefix(100, 199, 6);
    curr_ax_gap.factors = vec![3];
    curr_ax_gap.sigma_mod72 = 19;
    curr_ax_gap.sigma_mod5 = 1;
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
    let mut curr_ax_proved = make_prefix(100, 199, 9);
    curr_ax_proved.factors = vec![3];
    curr_ax_proved.sigma_mod72 = 19;
    curr_ax_proved.sigma_mod5 = 1;
    curr_ax_proved.sigma_chi16 = 1;
    curr_ax_proved.active_mask = vec![0x3FF; 1].into();
    let (explore, ev) = eval_with_trace(curr_ax_proved, 0, 0, tb_1_rem);
    assert!(!explore);
    let ev = ev.expect("Expected MinFactors trace event for < 3 factors in axiomatic mode");
    assert_eq!(
        ev.verification_status,
        "lean: UALBF.Engine.baseline_component_bound_qpn"
    );
}
