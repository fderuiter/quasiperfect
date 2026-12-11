use super::*;
use ualbf_macros::lean_ffi_export;

#[lean_ffi_export]
pub fn rust_dummy_macro_test(a: Uint, b: Uint) -> Uint {
    a + b
}

fn setup() {
    initialize_lean_runtime();
    initialize_lean_worker_thread();
}

#[test]
fn test_obstruction_differential_fuzzing() {
    setup();
    run_obstruction_differential_fuzzing();
}

#[test]
fn test_512bit_cyclotomic_eval_overflow_logging() {
    setup();
    let test_log = "test_512bit_eval_overflow_sidecar.log";
    crate::sieve::init_sidecar_logger(test_log).unwrap();

    // 512-bit prime value > u64::MAX (2^100 + 1)
    let p_512 = (Uint::one() << 100) + Uint::one();
    let eval_res = native_cyclotomic_eval(10, &p_512);
    assert_eq!(eval_res, None);

    crate::sieve::finalize_sidecar_logger();

    let content = std::fs::read_to_string(test_log).unwrap();
    assert!(content.contains(&p_512.to_string()));

    assert!(crate::sieve::run_offline_verification(test_log).is_ok());

    let _ = std::fs::remove_file(test_log);
}

#[test]
fn test_signature_and_alignment_guarantees() {
    setup();
    assert_eq!(
        std::mem::size_of::<[u64; 4]>(),
        32,
        "Lean 256-bit integer must be exactly 32 bytes"
    );
    assert_eq!(
        std::mem::align_of::<[u64; 4]>(),
        8,
        "Lean 256-bit integer must have 8-byte alignment"
    );

    // Native rust engine Uint mapping (bnum U512 is an array of bytes, align 1)
    assert_eq!(
        std::mem::size_of::<Uint>(),
        64,
        "Rust engine Uint (512-bit) must be exactly 64 bytes"
    );
    assert!(
        std::mem::align_of::<Uint>() >= 1,
        "Rust engine Uint alignment is sufficient"
    );
}

/// get_baseline_min_prime_factors must return a positive value.
/// When built without Lean (dummy_ffi.c), the stub returns 7.
#[test]
fn test_get_baseline_min_prime_factors_nonzero() {
    setup();
    let value = get_baseline_min_prime_factors();
    assert!(
        value > 0,
        "baseline_min_prime_factors must be positive, got {}",
        value
    );
}

/// get_prasad_sunitha_bound must return a positive value.
/// When built without Lean (dummy_ffi.c), the stub returns 15.
#[test]
fn test_get_prasad_sunitha_bound_nonzero() {
    setup();
    let value = get_prasad_sunitha_bound();
    assert!(
        value > 0,
        "prasad_sunitha_bound must be positive, got {}",
        value
    );
}

/// The Prasad-Sunitha bound must exceed the baseline minimum prime factors.
/// This invariant reflects the mathematical requirement that the Prasad-Sunitha
/// result (coprime-to-15 case) forces a strictly higher prime count floor.
#[test]
fn test_prasad_sunitha_bound_exceeds_baseline() {
    setup();
    let baseline = get_baseline_min_prime_factors();
    let ps_bound = get_prasad_sunitha_bound();
    assert!(
        ps_bound > baseline,
        "prasad_sunitha_bound ({}) must be strictly greater than baseline_min_prime_factors ({})",
        ps_bound,
        baseline
    );
}

/// Verify the dummy stub value for baseline_min_prime_factors.
/// When Lean is not present, dummy_ffi.c provides the return value 7 in axiomatic mode.
#[test]
fn test_dummy_baseline_min_prime_factors_value() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    std::env::remove_var("UALBF_PROOF_MODE");
    let value = get_baseline_min_prime_factors();
    // The dummy stub (dummy_ffi.c) returns 7 in axiomatic mode. The real Lean proof also exports 7.
    assert_eq!(
        value, 7,
        "expected baseline_min_prime_factors == 7, got {}",
        value
    );
}

/// Verify the dummy stub value for prasad_sunitha_bound.
#[test]
fn test_dummy_prasad_sunitha_bound_value() {
    setup();
    let value = get_prasad_sunitha_bound();
    assert_eq!(value, 15, "expected prasad_sunitha_bound to match 15");
}

/// Verify the dummy stub value for div_5_coprime_3_bound.
#[test]
fn test_dummy_div_5_coprime_3_bound_value() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    let value = get_div_5_coprime_3_bound();
    assert_eq!(
        value,
        crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize,
        "expected div_5_coprime_3_bound to match the manifest proof bound"
    );
}

/// Repeated calls to get_baseline_min_prime_factors must return the same value,
/// since the result comes from a constant C export (or a Lean proof constant).
#[test]
fn test_get_baseline_min_prime_factors_idempotent() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    let first = get_baseline_min_prime_factors();
    let second = get_baseline_min_prime_factors();
    assert_eq!(
        first, second,
        "get_baseline_min_prime_factors must be deterministic"
    );
}

/// Repeated calls to get_prasad_sunitha_bound must return the same value.
#[test]
fn test_get_prasad_sunitha_bound_idempotent() {
    setup();
    let first = get_prasad_sunitha_bound();
    let second = get_prasad_sunitha_bound();
    assert_eq!(
        first, second,
        "get_prasad_sunitha_bound must be deterministic"
    );
}

/// Repeated calls to get_div_5_coprime_3_bound must return the same value.
#[test]
fn test_get_div_5_coprime_3_bound_idempotent() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    let first = get_div_5_coprime_3_bound();
    let second = get_div_5_coprime_3_bound();
    assert_eq!(
        first, second,
        "get_div_5_coprime_3_bound must be deterministic"
    );
}

// -----------------------------------------------------------------------
// Tests for get_static_suffix_bound (PR change: now computes locally)
// -----------------------------------------------------------------------

/// k=0 means no primes accumulated; the bound is just ceil(2^64), which as
/// a u128 value equals 2^64.
#[test]
fn test_static_suffix_bound_k0() {
    setup();
    let bound = get_static_suffix_bound(0);
    // With no primes, bound = ceil(2^64 as f64) = 2^64
    assert_eq!(bound, 1u128 << 64);
}

/// k=1: only the first odd prime (3) is collected.
/// bound = ceil(2^64 * 3/2) = ceil(27670116110564327424.0) = 27670116110564327424
#[test]
fn test_static_suffix_bound_k1() {
    setup();
    let bound = get_static_suffix_bound(1);
    let expected = ((1u128 << 64) as f64 * 3.0 / 2.0).ceil() as u128;
    assert_eq!(bound, expected);
    // Must be strictly larger than 2^64
    assert!(bound > 1u128 << 64);
}

/// k=2: primes [3, 5].
/// bound = ceil(2^64 * 3/2 * 5/4)
#[test]
fn test_static_suffix_bound_k2() {
    setup();
    let bound = get_static_suffix_bound(2);
    let expected = ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0).ceil() as u128;
    assert_eq!(bound, expected);
    assert!(bound > get_static_suffix_bound(1));
}

/// k=3: primes [3, 5, 7].
#[test]
fn test_static_suffix_bound_k3() {
    setup();
    let bound = get_static_suffix_bound(3);
    let expected = ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0 * 7.0 / 6.0).ceil() as u128;
    assert_eq!(bound, expected);
    assert!(bound > get_static_suffix_bound(2));
}

/// The function skips 2 (starts at 3) so collected primes are odd primes.
/// For k=4, primes should be [3, 5, 7, 11].
#[test]
fn test_static_suffix_bound_k4_uses_odd_primes_starting_at_3() {
    setup();
    let bound = get_static_suffix_bound(4);
    // Primes collected: 3, 5, 7, 11 (not 2)
    let expected =
        ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0 * 7.0 / 6.0 * 11.0 / 10.0).ceil() as u128;
    assert_eq!(bound, expected);
}

/// The bound must be monotonically non-decreasing as k grows, because each
/// additional prime p contributes a factor p/(p-1) >= 1.
#[test]

fn test_static_suffix_bound_monotone_increasing() {
    setup();
    let bounds: Vec<u128> = (0..=8).map(get_static_suffix_bound).collect();
    for w in bounds.windows(2) {
        assert!(
            w[1] >= w[0],
            "bound should be non-decreasing: bounds[k+1]={} < bounds[k]={}",
            w[1],
            w[0]
        );
    }
}

/// Each factor p/(p-1) is strictly > 1 for any prime p >= 2, so bounds are
/// strictly increasing.
#[test]
fn test_static_suffix_bound_strictly_increasing_for_k_gt_0() {
    setup();
    for k in 1..=6u32 {
        assert!(
            get_static_suffix_bound(k) > get_static_suffix_bound(k - 1),
            "bound(k={}) should be strictly greater than bound(k={})",
            k,
            k - 1
        );
    }
}

#[test]
fn test_static_suffix_bound_from_matches_offset_primes_and_is_monotone() {
    setup();
    // Offset 0 matches get_static_suffix_bound for k = 0..8
    for k in 0..=8u32 {
        assert_eq!(
            get_static_suffix_bound_from(0, k),
            get_static_suffix_bound(k)
        );
    }
    // Offset 1 starts at p = 5: k=1 -> ceil(2^64 * 5/4) = 23058430092136939520
    assert_eq!(get_static_suffix_bound_from(1, 0), 1u128 << 64);
    assert_eq!(
        get_static_suffix_bound_from(1, 1),
        ((1u128 << 64) * 5).div_ceil(4)
    );
    // Offset 1 at k=3 is strictly below 2.0 (unlike offset 0 at k=3 which exceeds 2.0)
    assert!(get_static_suffix_bound_from(1, 3) < (2u128 << 64));
    assert!(get_static_suffix_bound_from(0, 3) > (2u128 << 64));
    // Larger offsets give tighter (smaller or equal) bounds for the same k
    for off in 1..crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT as u32 {
        for k in 1..=8u32 {
            assert!(
                get_static_suffix_bound_from(off, k) <= get_static_suffix_bound_from(off - 1, k)
            );
            assert!(
                get_static_suffix_bound_from(off, k) >= get_static_suffix_bound_from(off, k - 1)
            );
        }
    }
}

/// check_mod_8 edge cases covering mod-8 residues 5 and 7 (the "difficult" cases).
#[test]
fn test_check_mod_8_returns_true_for_1_mod_8() {
    setup();
    assert!(check_mod_8(1)); // 1 % 8 = 1
    assert!(check_mod_8(9)); // 9 % 8 = 1
    assert!(check_mod_8(17)); // 17 % 8 = 1
}

#[test]
fn test_check_mod_8_returns_true_for_3_mod_8() {
    setup();
    assert!(check_mod_8(3)); // 3 % 8 = 3
    assert!(check_mod_8(11)); // 11 % 8 = 3
    assert!(check_mod_8(19)); // 19 % 8 = 3
}

#[test]
fn test_check_mod_8_returns_false_for_other_residues() {
    setup();
    assert!(!check_mod_8(5)); // 5 % 8 = 5
    assert!(!check_mod_8(2)); // 2 % 8 = 2
    assert!(!check_mod_8(7)); // 7 % 8 = 7
    assert!(!check_mod_8(8)); // 8 % 8 = 0
    assert!(!check_mod_8(13)); // 13 % 8 = 5
    assert!(!check_mod_8(15)); // 15 % 8 = 7
}

#[test]
fn test_check_mod_8_boundary_zero() {
    setup();
    assert!(!check_mod_8(0)); // 0 % 8 = 0
}

#[test]
fn test_cyclotomic_eval_arbitrary_degrees() {
    setup();
    use crate::types::UintExt;
    // Test evaluation for degrees > 9 outside the original {3, 5, 7, 9} set.
    let p = Uint::from_u128(2);
    // Phi_10(2) = 2^4 - 2^3 + 2^2 - 2 + 1 = 16 - 8 + 4 - 2 + 1 = 11
    assert_eq!(cyclotomic_eval(10, p).unwrap(), Uint::from_u128(11));
    // Phi_11(2) = 2^10 + 2^9 + ... + 1 = 2047
    assert_eq!(cyclotomic_eval(11, p).unwrap(), Uint::from_u128(2047));
    // Phi_13(2) = 2^12 + ... + 1 = 8191
    assert_eq!(cyclotomic_eval(13, p).unwrap(), Uint::from_u128(8191));
    // Phi_14(2) = 2^6 - 2^5 + 2^3 - 2^2 + 1? No, Phi_14 is cyclotomic(14). Phi_14(x) = X^6 - X^5 + X^4 - X^3 + X^2 - X + 1
    // For x=2: 64 - 32 + 16 - 8 + 4 - 2 + 1 = 43
    assert_eq!(cyclotomic_eval(14, p).unwrap(), Uint::from_u128(43));
    // Phi_15(2) = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1
    // For x=2: 256 - 128 + 32 - 16 + 8 - 2 + 1 = 151
    assert_eq!(cyclotomic_eval(15, p).unwrap(), Uint::from_u128(151));
}

#[test]
#[should_panic(expected = "compute_sigma overflow")]
fn test_compute_sigma_overflow_sentinel() {
    setup();
    // Trigger the FFI overflow sentinel by requesting sigma of a value that exceeds 256-bits.
    // u64::MAX ^ 100 heavily exceeds 256 bits, triggering the FFI None sentinel.
    let p = u64::MAX;
    let pow = 100;
    let _ = compute_sigma(p, pow);
}

#[test]
fn test_check_touchard_cases() {
    setup();
    // 1. p = 3, 2e = 2 => sigma(3^2) = 13 % 24 = 13.
    // sum % 2 != 0 and sum != 9. Should return false (not forbidden).
    assert!(!check_touchard(3, 2));

    // 2. p = 5, 2e = 2 => sigma(5^2) = 31 % 24 = 7.
    // Should return false (not forbidden).
    assert!(!check_touchard(5, 2));

    // 3. p = 3, 2e = 1 => sigma(3^1) = 4 % 24 = 4.
    // sum % 2 == 0. Should return true (forbidden).
    assert!(check_touchard(3, 1));

    // 4. p = 7, 2e = 2 => sigma(7^2) = 57 % 24 = 9.
    // Since 9 is odd, it should return false (not forbidden).
    assert!(!check_touchard(7, 2));
}

#[test]
fn test_dynamic_bounds_under_proof_modes() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    std::env::remove_var("UALBF_PROOF_MODE");
    assert_eq!(
        get_baseline_min_prime_factors_proof_bound(),
        crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND as usize
    );
    assert_eq!(
        get_baseline_min_prime_factors(),
        crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS as usize
    );
    let div_5_bound_axiomatic = get_div_5_coprime_3_bound();
    assert_eq!(
        div_5_bound_axiomatic,
        crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize
    );
    assert_eq!(get_prasad_sunitha_bound(), 15);

    std::env::set_var("UALBF_PROOF_MODE", "pure");
    let baseline_pure = get_baseline_min_prime_factors();
    let baseline_proof_pure = get_baseline_min_prime_factors_proof_bound();
    let div_5_bound_pure = get_div_5_coprime_3_bound();
    let ps_bound_pure = get_prasad_sunitha_bound();
    std::env::remove_var("UALBF_PROOF_MODE");

    assert_eq!(baseline_pure, 7);
    assert_eq!(baseline_proof_pure, 7);
    assert_eq!(
        div_5_bound_pure,
        crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize
    );
    assert_eq!(ps_bound_pure, 15);

    // Verify all 16 masks of ualbf_evaluate_baseline_min_ffi match manifest bounds
    for i in 0..16u32 {
        let c3 = (i & 1) as u8;
        let c5 = ((i >> 1) & 1) as u8;
        let s3 = ((i >> 2) & 1) as u8;
        let s5 = ((i >> 3) & 1) as u8;
        let ffi_res = unsafe { ualbf_evaluate_baseline_min_ffi(c3, c5, s3, s5) };
        let expected = if (i & 3) == 0 && (i & 12) == 12 {
            crate::manifest_constants::PRASAD_SUNITHA_BOUND_NO_3_5 as u32
        } else if (i & 1) == 0 && (i & 4) != 0 {
            crate::manifest_constants::DIV_5_COPRIME_3_BOUND as u32
        } else {
            crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS as u32
        };
        assert_eq!(ffi_res, expected, "FFI mismatch at mask {}", i);
    }
}

#[test]
fn test_lean_ffi_export_null_and_panic_safety() {
    let res = rust_dummy_macro_test(std::ptr::null_mut(), std::ptr::null_mut());
    assert!(res.is_null());
}

#[test]
fn test_get_logic_hash_caching_and_concurrency() {
    setup();
    let hash1 = get_logic_hash();
    assert!(!hash1.is_empty());

    let hash2 = get_logic_hash();
    assert_eq!(hash1, hash2);

    let handles: Vec<_> = (0..10)
        .map(|_| std::thread::spawn(get_logic_hash))
        .collect();

    for h in handles {
        let thread_hash = h.join().expect("Thread panicked");
        assert_eq!(thread_hash, hash1);
    }
}

#[test]
fn test_get_u512_ptr_scalar_and_null_safety() {
    setup();

    // 1. Null pointer
    let null_obj: *mut lean_object = std::ptr::null_mut();
    assert_eq!(get_u512_ptr(null_obj), None);
    assert_eq!(rust_u512_get_w0(null_obj), 0);
    assert_eq!(rust_u512_get_w1(null_obj), 0);
    assert_eq!(rust_u512_get_w2(null_obj), 0);
    assert_eq!(rust_u512_get_w3(null_obj), 0);
    assert_eq!(rust_u512_get_w4(null_obj), 0);
    assert_eq!(rust_u512_get_w5(null_obj), 0);
    assert_eq!(rust_u512_get_w6(null_obj), 0);
    assert_eq!(rust_u512_get_w7(null_obj), 0);

    // 2. Scalar handles (lean_box(0) == 1, tagged scalars with LSB set)
    let scalar_obj_0: *mut lean_object = std::ptr::dangling_mut::<lean_object>();
    assert_eq!(get_u512_ptr(scalar_obj_0), None);
    assert_eq!(rust_u512_get_w0(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w1(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w2(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w3(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w4(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w5(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w6(scalar_obj_0), 0);
    assert_eq!(rust_u512_get_w7(scalar_obj_0), 0);

    let scalar_obj_42: *mut lean_object = ((42 << 1) | 1) as *mut lean_object;
    assert_eq!(get_u512_ptr(scalar_obj_42), None);
    assert_eq!(rust_u512_get_w0(scalar_obj_42), 0);
    assert_eq!(rust_u512_get_w7(scalar_obj_42), 0);

    // 3. Valid allocated U512 object
    let data: crate::lean_ffi::U512Data = [10, 20, 30, 40, 50, 60, 70, 80];
    let valid_obj = alloc_u512(data);
    assert!(!valid_obj.is_null());
    let ptr_res = get_u512_ptr(valid_obj);
    assert_eq!(ptr_res, Some(&data));

    assert_eq!(rust_u512_get_w0(valid_obj), 10);
    assert_eq!(rust_u512_get_w1(valid_obj), 20);
    assert_eq!(rust_u512_get_w2(valid_obj), 30);
    assert_eq!(rust_u512_get_w3(valid_obj), 40);
    assert_eq!(rust_u512_get_w4(valid_obj), 50);
    assert_eq!(rust_u512_get_w5(valid_obj), 60);
    assert_eq!(rust_u512_get_w6(valid_obj), 70);
    assert_eq!(rust_u512_get_w7(valid_obj), 80);
}

#[test]
fn test_target_abundance_constants_separate_from_euler_ceiling() {
    setup();
    assert_eq!(get_target_abundance_num(), 2);
    assert_eq!(get_target_abundance_den(), 1);
    let (euler_num, euler_den) = get_euler_ceiling();
    assert_eq!(
        euler_num,
        Uint::from_u64(crate::manifest_constants::EULER_CEILING_NUM)
    );
    assert_eq!(
        euler_den,
        Uint::from_u64(crate::manifest_constants::EULER_CEILING_DEN)
    );
    assert_ne!(
        (
            Uint::from_u64(get_target_abundance_num()),
            Uint::from_u64(get_target_abundance_den()),
        ),
        (euler_num, euler_den)
    );
}

#[test]
fn test_pruning_checks_differential_parity_with_lean() {
    setup();
    let starvation_cases = [
        (10u128, 10u128, 1u128 << 63, 1u128 << 63),
        (10, 10, 3 << 63, 1 << 63),
        (10, 10, 2 << 63, 1 << 63),
        (13, 9, 1000, 700),
        (31, 25, 5000, 3000),
        (1 << 40, 1 << 40, (1 << 40) + 1, 1 << 39),
    ];
    for (sl, nl, bnum, bden) in starvation_cases {
        let rust_res = crate::pruning_dispatch::check_starvation_kill(sl, nl, bnum, bden);
        let lean_res = check_starvation_kill_lean(sl, nl, bnum, bden);
        assert_eq!(
            rust_res, lean_res,
            "Starvation parity mismatch for ({}, {}, {}, {})",
            sl, nl, bnum, bden
        );
    }

    let cdg_cases = [
        (10u128, 10u128, 3u128, 1u128, 2u64, 1u64),
        (10, 10, 2, 1, 2, 1),
        (10, 10, 1, 1, 2, 1),
        (13, 9, 31, 25, 2, 1),
        (57, 49, 13, 9, 20442, 10000),
        (1 << 40, 1 << 40, 20443, 10000, 20442, 10000),
    ];
    for (sl, nl, fnum, fden, tnum, tden) in cdg_cases {
        let rust_res = crate::pruning_dispatch::check_cdg_forced_kill(
            sl,
            nl,
            fnum,
            fden,
            tnum as u128,
            tden as u128,
        );
        let lean_res = check_cdg_forced_kill_lean(sl, nl, fnum, fden, tnum, tden);
        assert_eq!(
            rust_res, lean_res,
            "CDG forced pruning parity mismatch for ({}, {}, {}, {}, {}, {})",
            sl, nl, fnum, fden, tnum, tden
        );
    }
}

#[test]
fn test_run_runtime_parity_check_under_stub_fallback() {
    setup();
    if cfg!(all(
        feature = "allow-unverified-stub-fallback",
        unverified_build
    )) {
        assert_eq!(get_logic_hash(), "dummy_hash");
        assert!(is_unverified_stub_runtime());
        // Must warn and return without panicking under unverified stub fallback.
        run_runtime_parity_check();
        run_cyclotomic_differential_fuzzing();
    } else {
        assert!(!is_unverified_stub_runtime());
    }
}

#[test]
fn test_bottom_up_cyclotomic_eval_and_batch_divisors_parity() {
    setup();

    // Edge cases
    let p0 = Uint::zero();
    let p1 = Uint::one();
    let p3 = Uint::from_u64(3);
    assert_eq!(native_cyclotomic_eval(0, &p3), None);
    assert_eq!(native_cyclotomic_eval(1, &p0), Some(Uint::zero()));
    assert_eq!(native_cyclotomic_eval(1, &p1), Some(Uint::zero()));
    assert_eq!(native_cyclotomic_eval(1, &p3), Some(Uint::from_u64(2)));
    assert_eq!(native_cyclotomic_eval(2, &p0), None);
    assert_eq!(native_cyclotomic_eval(2, &p1), None);
    assert_eq!(native_cyclotomic_eval_aux(6, &p3, 6), Some(Uint::zero()));
    assert_eq!(native_cyclotomic_eval_aux(6, &p3, 7), Some(Uint::zero()));
    assert_eq!(native_cyclotomic_eval_aux(6, &p3, 0), Some(Uint::one()));
    assert_eq!(native_cyclotomic_eval_all_divisors(0, &p3), None);
    assert_eq!(native_cyclotomic_eval_all_divisors(1, &p3), Some(vec![]));

    // Verify batch helper matches individual native_cyclotomic_eval calls and
    // product_{d | n, d > 1} Phi_d(p) == (p^n - 1) / (p - 1) across composite n.
    for p_val in [2u64, 3, 5, 7, 11] {
        let p = Uint::from_u64(p_val);
        for n in 2u32..=30 {
            let batch = native_cyclotomic_eval_all_divisors(n, &p)
                .expect("batch cyclotomic eval must succeed within 512 bits");
            let divisors = crate::math::factorization::small_divisors_pub(n);
            let expected: Vec<Uint> = divisors
                .iter()
                .copied()
                .filter(|&d| d > 1)
                .map(|d| native_cyclotomic_eval(d, &p).unwrap())
                .collect();
            assert_eq!(
                batch, expected,
                "Batch cyclotomic eval mismatch for p={}, n={}",
                p_val, n
            );

            // Check multiplicative identity: prod_{d|n, d>1} Phi_d(p) * (p - 1) == p^n - 1
            let prod = batch
                .iter()
                .copied()
                .fold(p - Uint::one(), |acc, v| acc * v);
            assert_eq!(
                prod,
                p.pow(n) - Uint::one(),
                "Cyclotomic product identity failed for p={}, n={}",
                p_val,
                n
            );

            // Check native_cyclotomic_eval_aux(n, &p, n - 1) == (p^n - 1) / Phi_n(p)
            let aux = native_cyclotomic_eval_aux(n, &p, n - 1).unwrap();
            let phi_n = native_cyclotomic_eval(n, &p).unwrap();
            assert_eq!(
                aux * phi_n,
                p.pow(n) - Uint::one(),
                "native_cyclotomic_eval_aux mismatch for p={}, n={}",
                p_val,
                n
            );
        }
    }
}

#[test]
fn test_proof_mode_toggling_is_dynamic_under_cfg_test() {
    let _guard = ENV_LOCK.lock().unwrap();
    setup();
    let prev = std::env::var("UALBF_PROOF_MODE").ok();

    std::env::set_var("UALBF_PROOF_MODE", "pure");
    assert!(crate::policy::is_pure_proof_mode());
    assert!(!is_conjectural_active());

    std::env::set_var("UALBF_PROOF_MODE", "axiomatic");
    assert!(!crate::policy::is_pure_proof_mode());
    assert_eq!(is_conjectural_active(), get_conjectural_active());

    std::env::set_var("UALBF_PROOF_MODE", "pure");
    assert!(crate::policy::is_pure_proof_mode());
    assert!(!is_conjectural_active());

    match prev {
        Some(v) => std::env::set_var("UALBF_PROOF_MODE", v),
        None => std::env::remove_var("UALBF_PROOF_MODE"),
    }
}
