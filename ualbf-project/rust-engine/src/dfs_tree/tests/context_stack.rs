use super::*;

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

#[cfg(feature = "allow-unverified-stub-fallback")]
#[test]
fn test_pure_rust_dfs_loop_drives_callbacks_and_restores_stack() {
    crate::lean_ffi::initialize_lean_runtime();
    crate::lean_ffi::initialize_lean_worker_thread();

    let mut curr = make_prefix(1, 1, 0);
    let p3 = make_prime_power(3, 9, 13);
    let p5 = make_prime_power(5, 25, 31);
    let p7 = make_prime_power(7, 49, 57);
    let comps = vec![p3, p5, p7];
    let tb = Uint::from_u64(1_000_000);
    with_dfs_ctx!(
        curr = curr,
        components = &comps,
        target_bound = tb,
        max_idx_3 = 0,
        max_idx_5 = 1,
        saved_states = vec![],
        |ptr| {
            let small_stop = Uint::from_u64(10);
            let low_suffix = [1u128 << 64; 129];
            unsafe {
                let ctx_mut = &mut *(ptr as *mut DfsContext);
                ctx_mut.stop_threshold = &small_stop;
                ctx_mut.suffix_abundance = &low_suffix;
            }
            crate::dfs_tree::lean_callbacks::run_rust_dfs_loop(ptr);

            assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l must be restored");
            assert_eq!(ctx_s_l(ptr), Uint::from_u64(1), "s_l must be restored");
            assert_eq!(ctx_last_idx(ptr), 0, "last_idx must be restored");
            assert!(ctx_factors(ptr).is_empty(), "factors must be restored");
            assert_eq!(
                ctx_saved_states_len(ptr),
                0,
                "saved_states stack must be empty after DFS loop finishes"
            );

            let ctx_ref = DfsContextRef::from_handle(ptr).expect("valid handle");
            let total_activity = ctx_ref.get_ref().count.load(Ordering::Relaxed)
                + ctx_ref.get_ref().pruned_count.load(Ordering::Relaxed)
                + ctx_ref.get_ref().abundance_pruned.load(Ordering::Relaxed)
                + ctx_ref.get_ref().boundary_pruned.load(Ordering::Relaxed);
            assert!(
                total_activity > 0,
                "pure-Rust DFS loop must traverse and evaluate/prune nodes via callbacks"
            );

            #[cfg(unverified_build)]
            {
                let before_activity = total_activity;
                let io_res =
                    crate::dfs_tree::lean_callbacks::ualbf_dfs_loop(ptr, std::ptr::null_mut());
                assert!(
                    !io_res.is_null(),
                    "ualbf_dfs_loop FFI symbol must return a valid IO result"
                );
                let after_activity = ctx_ref.get_ref().count.load(Ordering::Relaxed)
                    + ctx_ref.get_ref().pruned_count.load(Ordering::Relaxed)
                    + ctx_ref.get_ref().abundance_pruned.load(Ordering::Relaxed)
                    + ctx_ref.get_ref().boundary_pruned.load(Ordering::Relaxed);
                assert!(
                    after_activity > before_activity,
                    "ualbf_dfs_loop FFI symbol must execute the pure-Rust DFS loop (not a no-op)"
                );
                assert_eq!(ctx_saved_states_len(ptr), 0);
            }
        }
    );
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
        sigma_mod72: 1,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    };
    let count_b = AtomicUsize::new(0);
    let pruned_b = AtomicUsize::new(0);
    let abundance_b = AtomicUsize::new(0);
    let boundary_b = AtomicUsize::new(0);
    let completed_b = AtomicUsize::new(0);
    let interruptions_b = AtomicUsize::new(0);
    let active_primes_b = make_active_primes();
    let t0_before = std::time::Instant::now();
    explore_prefix_with_shutdown(ExploreParams {
        start_bound: None,
        end_bound: None,
        curr: &mut curr_before,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &[],
        suffix_abundance: &suffix_abundance,
        count: &count_b,
        pruned_count: &pruned_b,
        abundance_pruned: &abundance_b,
        boundary_pruned: &boundary_b,
        completed_weight_scaled: &completed_b,
        math_interruptions: &interruptions_b,
        total_weight_scaled: 1,
        active_primes: &active_primes_b,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 1,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        trace_sink: None,
        work_unit_id: 0,
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        shutdown_flag: None,
    });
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
        sigma_mod72: 1,
        sigma_mod5: 1,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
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
    explore_prefix_with_shutdown(ExploreParams {
        start_bound: None,
        end_bound: None,
        curr: &mut curr_after,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &target_bound,
        illegal_valuations: &[],
        suffix_abundance: &suffix_abundance,
        count: &count_a,
        pruned_count: &pruned_a,
        abundance_pruned: &abundance_a,
        boundary_pruned: &boundary_a,
        completed_weight_scaled: &completed_a,
        math_interruptions: &interruptions_a,
        total_weight_scaled: 1,
        active_primes: &active_primes_a,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 1,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        trace_sink: None,
        work_unit_id: 0,
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        shutdown_flag: None,
    });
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
