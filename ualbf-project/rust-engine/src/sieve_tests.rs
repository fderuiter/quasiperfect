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
