use super::*;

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
        &[Uint::from_u64(3), Uint::from_u64(3), Uint::from_u64(17)][..]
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
