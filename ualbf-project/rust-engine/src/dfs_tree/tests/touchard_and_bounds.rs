use super::*;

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
                        crate::trace::PruneReason::Mod3Reachability { .. }
                        | crate::trace::PruneReason::Mod72Reachability { .. }
                        | crate::trace::PruneReason::Mod5Reachability { .. }
                        | crate::trace::PruneReason::SpecialFactorParity
                        | crate::trace::PruneReason::Mod16Conservation => {
                            panic!("Case 1: Pruned by modular/parity reachability")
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
                            assert_eq!(
                                dynamic_min_factors,
                                crate::manifest_constants::PRASAD_SUNITHA_PROOF_BOUND as usize,
                                "Expected Prasad-Sunitha manifest bound when both factor 3 and 5 are starved"
                            );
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
                        crate::trace::PruneReason::Mod3Reachability { .. }
                        | crate::trace::PruneReason::Mod72Reachability { .. }
                        | crate::trace::PruneReason::Mod5Reachability { .. }
                        | crate::trace::PruneReason::SpecialFactorParity
                        | crate::trace::PruneReason::Mod16Conservation => {
                            panic!("Case 2: Pruned by modular/parity reachability")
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
                        crate::trace::PruneReason::Mod3Reachability { .. }
                        | crate::trace::PruneReason::Mod72Reachability { .. }
                        | crate::trace::PruneReason::Mod5Reachability { .. }
                        | crate::trace::PruneReason::SpecialFactorParity
                        | crate::trace::PruneReason::Mod16Conservation => {
                            panic!("Case 3: Pruned by modular/parity reachability")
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

            let mut diff = vec![0u64; 1];
            ctx_ref.intersect_bit_set(&[0b0011], 0, &mut diff);
            assert_eq!(ctx_ref.bit_set().blocks, vec![0b0011]);

            ctx_ref.undo_intersect_bit_set(0, &diff);
            assert_eq!(ctx_ref.bit_set().blocks, vec![0b1111]);

            let _mut_ref = ctx_ref.bit_set_mut();
            let _ref_back = ctx_ref.get_ref();
        }
    );

    let limit = get_conjectural_limit();
    assert!(limit > Uint::from_u64(0));
}
