use super::*;
use crate::math_utils::quick_factor_u256;
use proptest::prelude::*;

#[test]
fn test_phase1_sieve_logic() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 50;
    let max_e = 2;
    let target_bound = Uint::from_u32(10).pow(crate::policy::get_safe_config().target_max_log10);
    let result = phase1_global_annihilation_sieve(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(!result.components.is_empty());
    for comp in result.components {
        let fact_res = quick_factor_u256(comp.sigma);
        let factors = fact_res.factors();
        for q in factors {
            let q_mod_8 = (q % Uint::from_u32(8)).as_u32();
            assert!(
                q_mod_8 != 5 && q_mod_8 != 7,
                "Invalid sigma component leaked into valid_components!"
            );
        }
    }
}

#[test]
fn test_parameterized_sieve_target_bound_completeness() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 100;
    let max_e = 2;

    // Custom target bound log10 = 10 (target_bound = 10^10)
    let custom_target_log10 = 10u32;
    let custom_target_bound = Uint::from_u32(10).pow(custom_target_log10);

    let result = phase1_global_annihilation_sieve(
        limit,
        max_e,
        custom_target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    // Verify all retained components have val <= custom_target_bound
    for comp in &result.components {
        assert!(
            comp.val <= custom_target_bound,
            "Component {}^2e = {} exceeds target_bound {}",
            comp.p,
            comp.val,
            custom_target_bound
        );
    }

    // Verify component 17^2 = 289 <= 10^10 is present
    let has_17_squared = result.components.iter().any(|c| c.p == 17 && c.two_e == 2);
    assert!(
        has_17_squared,
        "Candidate component 17^2 should be present in valid_components"
    );
}

#[test]
fn test_high_range_prime_conversions() {
    // A prime exceeding 2^32 - 1
    let p: usize = 4294967311;

    // 1. Safe conversion
    let p_bu = Uint::from_usize(p);

    // Old conversion would have been:
    let p_truncated = Uint::from_u128((p as u32) as u128);

    assert_ne!(p_bu, p_truncated, "Conversion must not truncate!");
    assert_eq!(p_bu.to_string(), "4294967311");
    assert_eq!(p_truncated.to_string(), "15");

    // 2. Compute components without truncation
    let two_e = 2;
    let val = p_bu.checked_pow(two_e).unwrap();

    let mut sum = Uint::one();
    let mut p_pow = Uint::one();
    for _ in 0..two_e {
        p_pow *= Uint::from_usize(p);
        sum += p_pow;
    }
    let sigma = sum;

    // Correct mathematical values
    // p^2 = 4294967311^2 = 18446744202558570721
    // sigma(p^2) = 1 + p + p^2 = 18446744206853538033
    assert_eq!(val.to_string(), "18446744202558570721");
    assert_eq!(sigma.to_string(), "18446744206853538033");
}

#[test]
fn test_checked_sieve_bounds_and_overflow() {
    crate::lean_ffi::initialize_lean_runtime();

    // 1. Test index overflow handling
    assert!(get_sieve_index(usize::MAX, 10, 1).is_none());
    assert!(get_sieve_index(usize::MAX, u32::MAX, 1).is_none());
    assert_eq!(get_sieve_index(1, 10, 5), Some(16));

    // 2. Test check_sieve_bit bounds check and overflow
    let bitset = vec![0u64; 2];
    assert!(check_sieve_bit(&bitset, usize::MAX, 10, 1).is_none());
    assert_eq!(check_sieve_bit(&bitset, 0, 1, 1), Some(false));

    let mut bitset_mut = vec![0u64; 2];
    bitset_mut[0] |= 1 << 1;
    assert_eq!(check_sieve_bit(&bitset_mut, 0, 1, 1), Some(true));

    // Verify conservative fallback behavior for stage 2 exponent filtering:
    // Only Some(false) prunes candidates; None (overflow/out-of-bounds) and Some(true) do NOT prune.
    let is_pruned_overflow = matches!(check_sieve_bit(&bitset, usize::MAX, 10, 1), Some(false));
    assert!(
        !is_pruned_overflow,
        "None on index overflow must not prune candidates (conservative fallback)"
    );

    let is_pruned_obstructed = matches!(check_sieve_bit(&bitset, 0, 1, 1), Some(false));
    assert!(
        is_pruned_obstructed,
        "Some(false) must prune explicitly obstructed candidates"
    );

    let is_pruned_allowed = matches!(check_sieve_bit(&bitset_mut, 0, 1, 1), Some(false));
    assert!(
        !is_pruned_allowed,
        "Some(true) must retain allowed candidates"
    );

    // 3. Test compute_sigma_checked overflow monadic Option propagation
    assert!(crate::lean_ffi::compute_sigma_checked(12345, 1000).is_none());

    // 4. Test sidecar overflow logging and verification
    let test_log = "test_overflow_sidecar.log";
    init_sidecar_logger(test_log).unwrap();
    log_overflow(Uint::from_u64(12345), 1000);

    // Test high-range 512-bit prime candidate exceeding u64::MAX (e.g. 2^100 + 1)
    let p_512 = (Uint::one() << 100) + Uint::one();
    log_overflow(p_512, 10);

    finalize_sidecar_logger();

    let content = std::fs::read_to_string(test_log).unwrap();
    let lines: Vec<&str> = content.trim().lines().collect();
    assert_eq!(lines.len(), 2);
    assert_eq!(
        lines[0],
        serde_json::to_string(&crate::events::SearchEvent::Overflow {
            p: "12345".to_string(),
            pow: 1000
        })
        .unwrap()
    );
    assert_eq!(
        lines[1],
        serde_json::to_string(&crate::events::SearchEvent::Overflow {
            p: p_512.to_string(),
            pow: 10
        })
        .unwrap()
    );

    assert!(run_offline_verification(test_log).is_ok());

    let _ = std::fs::remove_file(test_log);
}

#[test]
fn test_large_prime_asymptotic_abundance_calculation() {
    // Boundary check p <= 1
    assert_eq!(compute_asymptotic_abundance(0), 0);
    assert_eq!(compute_asymptotic_abundance(1), 0);

    // Small prime boundary values: p = 2, 3, 5
    let base = 1u128 << 64;
    assert_eq!(compute_asymptotic_abundance(2), base * 2);
    assert_eq!(compute_asymptotic_abundance(3), 3u128 << 63);
    assert_eq!(compute_asymptotic_abundance(5), 5u128 << 62);

    // Boundary around 2^64
    let p_2_64 = base; // p = 2^64
    assert_eq!(compute_asymptotic_abundance(p_2_64), base + 2);

    let p_2_64_plus_1 = base + 1; // p = 2^64 + 1
    assert_eq!(compute_asymptotic_abundance(p_2_64_plus_1), base + 1);

    let p_2_64_plus_17 = base + 17; // p > 2^64 + 1
    assert_eq!(compute_asymptotic_abundance(p_2_64_plus_17), base + 1);

    // Very large prime candidate p = u128::MAX
    let p_max = u128::MAX;
    assert_eq!(compute_asymptotic_abundance(p_max), base + 1);
}

#[test]
fn test_phase1_candidate_inclusion() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 50;
    let max_e = 2;
    let target_bound = Uint::from_u128(u128::MAX);
    let result = phase1_global_annihilation_sieve(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );

    assert!(
        !result.components.is_empty(),
        "Phase 1 sieve should retain valid candidate components"
    );

    // Check specific known valid candidate prime powers (e.g. p = 7, 2e = 4 and p = 17, 2e = 2)
    let p7_retained = result
        .components
        .iter()
        .any(|comp| comp.p == 7 && comp.two_e == 4);
    assert!(
        p7_retained,
        "Valid candidate component p=7, 2e=4 must be retained in sieve result"
    );

    let p17_retained = result
        .components
        .iter()
        .any(|comp| comp.p == 17 && comp.two_e == 2);
    assert!(
        p17_retained,
        "Valid candidate component p=17, 2e=2 must be retained in sieve result"
    );

    // Verify all retained components satisfy candidate inclusion invariants
    for comp in &result.components {
        assert!(comp.p > 1, "Prime base must be > 1");
        assert!(
            comp.two_e >= 2 && comp.two_e % 2 == 0,
            "Exponent two_e must be even and >= 2"
        );
        assert!(
            comp.abundance_fp > (1u128 << 64),
            "Abundance ratio must exceed 1.0 (in 2^64 fixed point)"
        );

        let fact_res = quick_factor_u256(comp.sigma);
        let factors = fact_res.factors();
        for q in factors {
            let q_mod_8 = (q % Uint::from_u32(8)).as_u32();
            assert!(
                q_mod_8 != 5 && q_mod_8 != 7,
                "Candidate p={} 2e={} has invalid prime factor q={} mod 8 = {}",
                comp.p,
                comp.two_e,
                q,
                q_mod_8
            );
        }
    }
}

#[test]
fn test_phase1_mod3_partitions_disjoint_and_sound() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 50;
    let max_e = 2;
    let target_bound = Uint::from_u128(u128::MAX);

    let (div3_tx, div3_rx) = crossbeam_channel::unbounded();
    let div3_res = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        Some(&div3_tx),
        None,
    );
    drop(div3_tx);
    let div3_events: Vec<_> = div3_rx.iter().collect();

    let (cop3_tx, cop3_rx) = crossbeam_channel::unbounded();
    let cop3_res = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::CoprimeTo3,
        Some(&cop3_tx),
        None,
    );
    drop(cop3_tx);
    let cop3_events: Vec<_> = cop3_rx.iter().collect();

    // DivisibleBy3 retains p = 3 components and excludes p = 7, 2e = 2 (sigma = 57, 3 | 57)
    assert!(div3_res.components.iter().any(|c| c.p == 3));
    assert!(!div3_res.components.iter().any(|c| c.p == 7 && c.two_e == 2));
    assert!(div3_events.iter().any(|e| {
        e.partition == Some(crate::obstruction::Mod3Partition::DivisibleBy3)
            && e.verification_status
                == "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi"
    }));

    // CoprimeTo3 excludes all p = 3 components, retains p = 7, 2e = 2, and emits NO mod3 rejections
    assert!(cop3_res.components.iter().all(|c| c.p != 3));
    assert!(cop3_res.components.iter().any(|c| c.p == 7 && c.two_e == 2));
    assert!(cop3_events.iter().all(|e| {
        e.partition == Some(crate::obstruction::Mod3Partition::CoprimeTo3)
            && e.verification_status
                != "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi"
    }));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn prop_get_sieve_index_and_check_sieve_bit_bounds(
        p_mod_8 in any::<usize>(),
        max_e in any::<u32>(),
        e in any::<u32>(),
    ) {
        let idx_opt = get_sieve_index(p_mod_8, max_e, e);
        if let Some(idx) = idx_opt {
            let term1 = p_mod_8.checked_mul((max_e as usize).saturating_add(1));
            if let Some(t1) = term1 {
                prop_assert_eq!(idx, t1 + e as usize);
            }
        }

        let bitset = vec![0u64; 16];
        let bit_res = check_sieve_bit(&bitset, p_mod_8, max_e, e);
        if let Some(idx) = idx_opt {
            let block = idx / 64;
            if block < bitset.len() {
                prop_assert_eq!(bit_res, Some(false));
            } else {
                prop_assert_eq!(bit_res, None);
            }
        } else {
            prop_assert_eq!(bit_res, None);
        }

        // Assert conservative non-pruning behavior across wide parameter ranges
        let is_pruned = matches!(bit_res, Some(false));
        if bit_res.is_none() {
            prop_assert!(!is_pruned, "Lookup overflow (None) must yield is_pruned = false for conservative fallback");
        }
    }

    #[test]
    fn prop_compute_asymptotic_abundance(
        p in any::<u128>(),
    ) {
        let res = compute_asymptotic_abundance(p);
        if p <= 1 {
            prop_assert_eq!(res, 0);
        } else {
            let base = num_bigint::BigUint::from(1u128 << 64);
            let p_big = num_bigint::BigUint::from(p);
            let den = &p_big - num_bigint::BigUint::from(1u32);
            let num = &p_big * &base;
            let expected_ceil = (&num + &den - num_bigint::BigUint::from(1u32)) / &den;
            let expected_u128 = u128::try_from(expected_ceil).unwrap();
            prop_assert_eq!(res, expected_u128, "compute_asymptotic_abundance overflow/mismatch for p = {}", p);
        }
    }
}

#[test]
fn test_phase1_sieve_emits_search_events() {
    let (tx, rx) = crossbeam_channel::unbounded();
    let target_bound = Uint::from_u32(10).pow(12);
    let _res = phase1_global_annihilation_sieve_with_trace(
        500,
        2,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        None,
        Some(&tx),
    );
    drop(tx);
    let events: Vec<crate::events::SearchEvent> = rx.iter().collect();
    assert!(
        matches!(
            events.first(),
            Some(crate::events::SearchEvent::Phase { phase: 1, .. })
        ),
        "First Phase 1 event must be SearchEvent::Phase(1)"
    );
    assert!(
        events.iter().any(|e| matches!(
            e,
            crate::events::SearchEvent::SieveProgress {
                current_count,
                total_primes,
                ..
            } if *current_count > 0 && *total_primes > 0
        )),
        "Phase 1 must emit at least one SearchEvent::SieveProgress event"
    );
}

#[test]
fn test_dynamic_exponent_and_sieve_limit_no_truncation() {
    // Verify max_exponent_for_prime derives 2e > 8 dynamically from p^(2e) <= target_bound
    let tb_10e10 = Uint::from_u128(10_000_000_000);
    // 3^20 = 3,486,784,401 <= 10^10 < 3^22 = 31,381,059,609 => e = 10, 2e = 20
    assert_eq!(max_exponent_for_prime(3, tb_10e10), 10);
    // 5^14 = 6,103,515,625 <= 10^10 < 5^16 => e = 7, 2e = 14
    assert_eq!(max_exponent_for_prime(5, tb_10e10), 7);
    assert_eq!(max_exponent_for_prime(3, Uint::from_u64(8)), 0);
    assert_eq!(max_exponent_for_prime(3, Uint::from_u64(9)), 1);

    // Verify compute_effective_sieve_limit derives isqrt(min(prefix_stop, target_bound)) when limit == 0
    assert_eq!(
        compute_effective_sieve_limit(0, Uint::from_u64(1_000_000), tb_10e10),
        1000
    );
    assert_eq!(
        compute_effective_sieve_limit(0, tb_10e10, Uint::from_u64(40_000)),
        200
    );
    // Explicit non-zero limit is honored
    assert_eq!(
        compute_effective_sieve_limit(500, Uint::from_u64(1_000_000), tb_10e10),
        500
    );

    // Verify phase1_global_annihilation_sieve with max_e = 0 enumerates 2e > 8 and primes up to limit
    let sieve_res = phase1_global_annihilation_sieve(
        200,
        0,
        Uint::from_u128(100_000_000),
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    let comps = sieve_res.components;
    assert!(
        comps.iter().any(|c| c.two_e > 8),
        "Dynamic sieve (max_e=0) must enumerate prime powers with 2e > 8"
    );
    assert!(
        comps.iter().any(|c| c.p > 100),
        "Dynamic sieve must enumerate primes beyond small fixed tables"
    );
}

fn component_key(
    c: &PrimePower,
) -> (
    std::cmp::Reverse<u128>,
    u64,
    u32,
    Uint,
    Uint,
    Vec<Uint>,
    Vec<Uint>,
) {
    (
        std::cmp::Reverse(c.abundance_fp),
        c.p,
        c.two_e,
        c.val,
        c.sigma,
        c.sigma_factors.clone(),
        c.needs_rho.clone(),
    )
}

fn assert_sieve_results_equivalent(label: &str, expected: &SieveResult, actual: &SieveResult) {
    assert_eq!(
        actual.pruned, expected.pruned,
        "{}: pruned count mismatch",
        label
    );
    assert_eq!(
        actual.trial_only, expected.trial_only,
        "{}: trial_only count mismatch",
        label
    );
    assert_eq!(
        actual.ecm_fallback, expected.ecm_fallback,
        "{}: ecm_fallback count mismatch",
        label
    );
    assert_eq!(
        actual.sigma_cache, expected.sigma_cache,
        "{}: sigma_cache mismatch",
        label
    );
    assert_eq!(
        actual.components.len(),
        expected.components.len(),
        "{}: component count mismatch",
        label
    );
    // Verify descending abundance_fp sort order
    for win in actual.components.windows(2) {
        assert!(
            win[0].abundance_fp >= win[1].abundance_fp,
            "{}: components not sorted by Reverse(abundance_fp)",
            label
        );
    }
    let mut expected_keys: Vec<_> = expected.components.iter().map(component_key).collect();
    let mut actual_keys: Vec<_> = actual.components.iter().map(component_key).collect();
    expected_keys.sort();
    actual_keys.sort();
    assert_eq!(actual_keys, expected_keys, "{}: components mismatch", label);
}

#[test]
fn test_dual_partition_equivalence_with_single_pass() {
    crate::lean_ffi::initialize_lean_runtime();

    let cases: &[(usize, u32, Uint, &str)] = &[
        (200, 4, Uint::from_u128(u128::MAX), "limit=200,max_e=4"),
        (200, 0, Uint::from_u128(100_000_000), "limit=200,max_e=0"),
    ];

    for &(limit, max_e, target_bound, name) in cases {
        let baseline_div3 = phase1_global_annihilation_sieve_with_trace(
            limit,
            max_e,
            target_bound,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            None,
            None,
        );
        let baseline_cop3 = phase1_global_annihilation_sieve_with_trace(
            limit,
            max_e,
            target_bound,
            crate::obstruction::Mod3Partition::CoprimeTo3,
            None,
            None,
        );

        let (dual_div3, dual_cop3) =
            phase1_dual_partition_sieve_with_trace(limit, max_e, target_bound, None, None);

        assert_sieve_results_equivalent(
            &format!("{} (DivisibleBy3)", name),
            &baseline_div3,
            &dual_div3,
        );
        assert_sieve_results_equivalent(
            &format!("{} (CoprimeTo3)", name),
            &baseline_cop3,
            &dual_cop3,
        );
    }
}

#[test]
fn test_dual_partition_trace_equivalence() {
    use std::collections::BTreeMap;

    crate::lean_ffi::initialize_lean_runtime();
    // limit=40, max_e=7 exercises (p=31, 2e=14), which fails BOTH check_mod_3 and check_mod_5
    let limit = 40;
    let max_e = 7;
    let target_bound = Uint::from_u128(u128::MAX);

    let (base_tx, base_rx) = crossbeam_channel::unbounded();
    let _base_div3 = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        Some(&base_tx),
        None,
    );
    let _base_cop3 = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::CoprimeTo3,
        Some(&base_tx),
        None,
    );
    drop(base_tx);
    let base_events: Vec<TraceEvent> = base_rx.iter().collect();

    let (dual_tx, dual_rx) = crossbeam_channel::unbounded();
    let (_dual_div3, _dual_cop3) =
        phase1_dual_partition_sieve_with_trace(limit, max_e, target_bound, Some(&dual_tx), None);
    drop(dual_tx);
    let dual_events: Vec<TraceEvent> = dual_rx.iter().collect();

    type TraceKey = (
        Option<crate::obstruction::Mod3Partition>,
        Vec<u64>,
        &'static str,
        &'static str,
    );
    let to_multiset = |events: &[TraceEvent]| {
        let mut counts: BTreeMap<TraceKey, usize> = BTreeMap::new();
        for ev in events {
            let rule = match ev.reason {
                PruneReason::StaticComponentObstruction { rule } => rule,
                _ => panic!("Unexpected non-static Phase 1 trace reason"),
            };
            let key = (
                ev.partition,
                ev.factors.to_vec(),
                rule,
                ev.verification_status,
            );
            *counts.entry(key).or_insert(0) += 1;
        }
        counts
    };

    let base_multiset = to_multiset(&base_events);
    let dual_multiset = to_multiset(&dual_events);
    assert_eq!(
        dual_multiset, base_multiset,
        "Dual-partition TraceEvent multiset must match two-pass baseline"
    );

    // Explicitly verify precedence for (p=31, 2e=14), which fails both mod3 and mod5:
    // DivisibleBy3 must emit mod3, CoprimeTo3 must emit mod5.
    let div3_p31_14 = (
        Some(crate::obstruction::Mod3Partition::DivisibleBy3),
        vec![31u64, 14u64],
        "mod3",
        "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi",
    );
    let cop3_p31_14 = (
        Some(crate::obstruction::Mod3Partition::CoprimeTo3),
        vec![31u64, 14u64],
        "mod5",
        "lean: UALBF.Engine.Mod5Bridge.ualbf_check_mod_5_soundness_ffi",
    );
    assert_eq!(
        dual_multiset.get(&div3_p31_14),
        Some(&1),
        "DivisibleBy3 must emit mod3 trace event for (31, 14)"
    );
    assert_eq!(
        dual_multiset.get(&cop3_p31_14),
        Some(&1),
        "CoprimeTo3 must emit mod5 trace event for (31, 14)"
    );
}

#[test]
fn test_dual_partition_no_duplicate_trial_sieve_or_factorization() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 200;
    let max_e = 4;
    let target_bound = Uint::from_u128(u128::MAX);
    let metrics = Phase1WorkMetrics::default();

    let (div3, cop3) =
        phase1_dual_partition_sieve_inner(limit, max_e, target_bound, None, None, Some(&metrics));

    let first_builds = metrics.trial_sieve_builds.load(Ordering::Relaxed);
    assert!(
        first_builds <= 1,
        "TrialSieve must be constructed at most once across both partitions (got {})",
        first_builds
    );

    // A second call with the same trial_division_limit must reuse the cached TrialSieve.
    let second_metrics = Phase1WorkMetrics::default();
    let (div3_second, cop3_second) = phase1_dual_partition_sieve_inner(
        limit,
        max_e,
        target_bound,
        None,
        None,
        Some(&second_metrics),
    );
    assert_eq!(
        second_metrics.trial_sieve_builds.load(Ordering::Relaxed),
        0,
        "Second dual-partition sieve call must reuse cached TrialSieve without rebuilding"
    );
    assert_sieve_results_equivalent("repeat dual (DivisibleBy3)", &div3, &div3_second);
    assert_sieve_results_equivalent("repeat dual (CoprimeTo3)", &cop3, &cop3_second);

    let factored = metrics.factored_candidates.lock().unwrap();
    assert!(!factored.is_empty());
    for (&(p, two_e), &calls) in factored.iter() {
        assert_eq!(
            calls, 1,
            "Candidate ({}, {}) was factored {} times; expected exactly once",
            p, two_e, calls
        );
    }

    // Verify overlapping p >= 5 candidates exist in both partitions and were factored once
    let div3_set: std::collections::HashSet<(u64, u32)> =
        div3.components.iter().map(|c| (c.p, c.two_e)).collect();
    let cop3_set: std::collections::HashSet<(u64, u32)> =
        cop3.components.iter().map(|c| (c.p, c.two_e)).collect();
    let overlap: Vec<(u64, u32)> = div3_set
        .intersection(&cop3_set)
        .copied()
        .filter(|&(p, _)| p >= 5)
        .collect();
    assert!(
        !overlap.is_empty(),
        "Expected overlapping p >= 5 candidates across both partitions"
    );
    for key in overlap {
        assert_eq!(
            factored.get(&key),
            Some(&1),
            "Overlapping candidate {:?} must be factored exactly once",
            key
        );
    }

    // Verify p=7, 2e=2 fails mod3 (DivisibleBy3) but is factored once for CoprimeTo3
    assert!(!div3_set.contains(&(7, 2)));
    assert!(cop3_set.contains(&(7, 2)));
    assert_eq!(factored.get(&(7, 2)), Some(&1));

    // Verify p=3 is routed only to DivisibleBy3
    assert!(div3.components.iter().any(|c| c.p == 3));
    assert!(cop3.components.iter().all(|c| c.p != 3));
}

#[test]
fn test_dual_partition_sieve_emits_search_events() {
    crate::lean_ffi::initialize_lean_runtime();
    let (tx, rx) = crossbeam_channel::unbounded();
    let target_bound = Uint::from_u32(10).pow(12);
    let (_div3, _cop3) =
        phase1_dual_partition_sieve_with_trace(500, 2, target_bound, None, Some(&tx));
    drop(tx);
    let events: Vec<crate::events::SearchEvent> = rx.iter().collect();
    assert!(
        matches!(
            events.first(),
            Some(crate::events::SearchEvent::Phase { phase: 1, .. })
        ),
        "First dual-partition Phase 1 event must be SearchEvent::Phase(1)"
    );
    assert!(
        events.iter().any(|e| matches!(
            e,
            crate::events::SearchEvent::SieveProgress {
                current_count,
                total_primes,
                ..
            } if *current_count > 0 && *total_primes > 0
        )),
        "Dual-partition Phase 1 must emit at least one SearchEvent::SieveProgress event"
    );
}

#[test]
fn test_sieve_telemetry_clock_gated_by_mod_128() {
    let last = AtomicU64::new(TELEMETRY_UNINITIALIZED);
    let clock_calls = AtomicUsize::new(0);

    // Non-multiples of 128 must never invoke the clock closure
    for count in 1..128 {
        let emitted = should_emit_sieve_telemetry_with(count, &last, 100, || {
            clock_calls.fetch_add(1, Ordering::Relaxed);
            500
        });
        assert!(!emitted);
    }
    assert_eq!(
        clock_calls.load(Ordering::Relaxed),
        0,
        "Clock helper must not be called when current_count is not a multiple of 128"
    );

    // First multiple of 128 emits even at t=0ms when uninitialized
    assert!(should_emit_sieve_telemetry_with(128, &last, 100, || {
        clock_calls.fetch_add(1, Ordering::Relaxed);
        0
    }));
    assert_eq!(clock_calls.load(Ordering::Relaxed), 1);

    // Next multiple of 128 within interval_ms reads clock once but does not emit
    assert!(!should_emit_sieve_telemetry_with(256, &last, 100, || {
        clock_calls.fetch_add(1, Ordering::Relaxed);
        50
    }));
    assert_eq!(clock_calls.load(Ordering::Relaxed), 2);

    // Next multiple of 128 at or beyond interval_ms emits
    assert!(should_emit_sieve_telemetry_with(384, &last, 100, || {
        clock_calls.fetch_add(1, Ordering::Relaxed);
        100
    }));
    assert_eq!(clock_calls.load(Ordering::Relaxed), 3);
}

#[test]
fn test_component_export_disabled_by_default_and_buffered_when_enabled() {
    crate::lean_ffi::initialize_lean_runtime();
    let target_bound = Uint::from_u32(10).pow(10);
    let (div3, cop3) = phase1_dual_partition_sieve_with_trace(80, 4, target_bound, None, None);

    // Default config must have export_components disabled
    assert!(!crate::policy::get_safe_config().export_components);

    // Disabled mode emits zero bytes
    let mut disabled_buf = Vec::new();
    maybe_export_components_to(
        false,
        &mut disabled_buf,
        div3.components.iter().chain(cop3.components.iter()),
    )
    .unwrap();
    assert!(
        disabled_buf.is_empty(),
        "Disabled component export must emit zero DATA|COMP| bytes"
    );

    // Enabled mode matches legacy formatting byte-for-byte (including empty, 1, and >1 factors)
    let mut enabled_buf = Vec::new();
    let synthetic_empty = PrimePower {
        p: 3,
        two_e: 2,
        val: Uint::from_u64(9),
        sigma: Uint::from_u64(13),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 123456,
    };
    let all_components: Vec<&PrimePower> = std::iter::once(&synthetic_empty)
        .chain(div3.components.iter())
        .chain(cop3.components.iter())
        .collect();

    maybe_export_components_to(true, &mut enabled_buf, all_components.iter().copied()).unwrap();
    let actual = String::from_utf8(enabled_buf).unwrap();

    let mut expected = String::new();
    for comp in &all_components {
        let factors_str = comp
            .sigma_factors
            .iter()
            .map(|f| f.to_string())
            .collect::<Vec<_>>()
            .join(",");
        expected.push_str(&format!(
            "DATA|COMP|{}|{}|{:.6}|{}\n",
            comp.p, comp.two_e, comp.abundance_fp, factors_str
        ));
    }
    assert_eq!(actual, expected);
    assert!(actual.starts_with("DATA|COMP|3|2|123456|\n"));
}

#[test]
fn test_run_offline_verification_fails_closed_on_invalid_and_passes_valid() {
    let dir = std::env::temp_dir().join(format!(
        "ualbf_offline_verify_test_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::create_dir_all(&dir);

    // 1. Valid log with a 512-bit overflow + resolved non-match
    let valid_log = dir.join("valid.log");
    std::fs::write(
        &valid_log,
        "{\"event\":\"overflow\",\"p\":\"1000003\",\"pow\":30}\n{\"event\":\"unresolved_candidate\",\"n_l\":\"9\",\"z\":\"35\",\"required_s_r\":\"1\",\"reason\":\"test\"}\n",
    )
    .unwrap();
    assert!(
        run_offline_verification(&valid_log.to_string_lossy()).is_ok(),
        "Valid discharged sidecar log must pass offline verification"
    );

    // 2. Non-overflowing Overflow record (p=3, pow=2 => 9, neither >= 512 bits nor > 10^35) must fail closed
    let bad_overflow = dir.join("bad_overflow.log");
    std::fs::write(
        &bad_overflow,
        "{\"event\":\"overflow\",\"p\":\"3\",\"pow\":2}\n",
    )
    .unwrap();
    assert!(
        run_offline_verification(&bad_overflow.to_string_lossy()).is_err(),
        "Non-overflowing Overflow record must fail closed"
    );

    // 3. Matching UnresolvedCandidate (z=5 => sigma(25)=31, required_s_r=31) must fail closed
    let match_log = dir.join("match.log");
    std::fs::write(
        &match_log,
        "{\"event\":\"unresolved_candidate\",\"n_l\":\"9\",\"z\":\"5\",\"required_s_r\":\"31\",\"reason\":\"test\"}\n",
    )
    .unwrap();
    assert!(
        run_offline_verification(&match_log.to_string_lossy()).is_err(),
        "Matching UnresolvedCandidate must fail closed"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn test_phase1_single_and_dual_repeat_calls_reuse_cached_trial_sieve() {
    crate::lean_ffi::initialize_lean_runtime();
    let limit = 150;
    let max_e = 4;
    let target_bound = Uint::from_u128(100_000_000_000);

    // Warm the cache via single-partition call, then verify a second single-partition call
    // and a dual-partition call both hit the cache and match results.
    let first_single = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        None,
        None,
    );
    let second_single = phase1_global_annihilation_sieve_with_trace(
        limit,
        max_e,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        None,
        None,
    );
    assert_sieve_results_equivalent(
        "repeat single (DivisibleBy3)",
        &first_single,
        &second_single,
    );

    let trial_limit = crate::policy::get_safe_config().trial_division_limit as u64;
    let (cached_a, built_a) = TrialSieve::cached_with_status(trial_limit);
    let (cached_b, built_b) = TrialSieve::cached_with_status(trial_limit);
    assert!(
        !built_a,
        "Cache must already be warm after single-partition sieve"
    );
    assert!(!built_b, "Repeated cache lookup must be a cache hit");
    assert!(std::sync::Arc::ptr_eq(&cached_a, &cached_b));

    let metrics = Phase1WorkMetrics::default();
    let (dual_div3, _dual_cop3) =
        phase1_dual_partition_sieve_inner(limit, max_e, target_bound, None, None, Some(&metrics));
    assert_eq!(
        metrics.trial_sieve_builds.load(Ordering::Relaxed),
        0,
        "Dual-partition sieve after single-partition warm-up must reuse cached TrialSieve"
    );
    assert_sieve_results_equivalent("single vs dual (DivisibleBy3)", &first_single, &dual_div3);
}
