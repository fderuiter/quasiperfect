use super::*;

#[test]
fn test_hensels_lift_residue_failure() {
    crate::lean_ffi::initialize_lean_runtime();
    let root = Int::from_u128(1);
    let n = Int::from_u128(1);
    let p = Int::from_u128(2);
    let k = 3;
    assert_eq!(hensels_lift(root, n, p, k), None);
}

#[test]
fn test_tonelli_shanks_large_two_adicity() {
    // p = 3 * 2^36 + 1 = 206,158,430,209 (two-adicity s = 36)
    let p1 = Int::from_u128(206158430209);
    let n1 = p1 - Int::one(); // -1 mod p, triggers m - i - 1 = 34
    let root1 = tonelli_shanks(n1, p1).expect("Square root of -1 mod p1 should exist");
    let sq1 = mul_mod_u256(root1.as_uint(), root1.as_uint(), p1.as_uint()).as_int();
    assert_eq!(sq1, n1);

    // p = 3 * 2^41 + 1 = 6,597,069,766,657 (two-adicity s = 41)
    let p2 = Int::from_u128(6597069766657);
    let n2 = p2 - Int::one(); // triggers m - i - 1 = 39
    let root2 = tonelli_shanks(n2, p2).expect("Square root of -1 mod p2 should exist");
    let sq2 = mul_mod_u256(root2.as_uint(), root2.as_uint(), p2.as_uint()).as_int();
    assert_eq!(sq2, n2);

    // Test a basic square n = 25
    let n3 = Int::from_u32(25);
    let root3 = tonelli_shanks(n3, p1).expect("Square root of 25 mod p1 should exist");
    let sq3 = mul_mod_u256(root3.as_uint(), root3.as_uint(), p1.as_uint()).as_int();
    assert_eq!(sq3, n3);

    // Test a non-quadratic residue (e.g. n = 11 mod p1)
    let n4 = Int::from_u32(11);
    assert_eq!(tonelli_shanks(n4, p1), None);
}

#[test]
fn test_mul_mod_u512_and_modpow_u256_microbenchmark() {
    let iterations: u64 = 20_000;
    let m64 = Uint::from_u64(18_446_744_073_709_551_557); // largest 64-bit prime
    let m128 = Uint::from_u128(u128::MAX - 158); // largest 128-bit prime (2^128 - 159)

    let mut acc64 = Uint::from_u64(123_456_789_012_345_679);
    let step64 = Uint::from_u64(9_876_543_210_987_654_323);
    let t0 = std::time::Instant::now();
    for _ in 0..iterations {
        acc64 = std::hint::black_box(mul_mod_u512(std::hint::black_box(acc64), step64, m64));
    }
    let mul64_us = t0.elapsed().as_micros();
    let expected_acc64 = modpow_u256(step64, Uint::from_u64(iterations), m64);
    let expected_acc64 =
        reference_mul_mod_u512(Uint::from_u64(123_456_789_012_345_679), expected_acc64, m64);
    assert_eq!(acc64, expected_acc64);

    let mut acc128 = Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211);
    let step128 = Uint::from_u128(0x0fed_cba9_8765_4321_1357_9bdf_2468_ace1);
    let t1 = std::time::Instant::now();
    for _ in 0..iterations {
        acc128 = std::hint::black_box(mul_mod_u512(std::hint::black_box(acc128), step128, m128));
    }
    let mul128_us = t1.elapsed().as_micros();
    let expected_acc128 = reference_mul_mod_u512(
        Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211),
        modpow_u256(step128, Uint::from_u64(iterations), m128),
        m128,
    );
    assert_eq!(acc128, expected_acc128);

    let pow_iters: u64 = 500;
    let exp64 = m64 - Uint::one();
    let t2 = std::time::Instant::now();
    for i in 2..(2 + pow_iters) {
        let r = std::hint::black_box(modpow_u256(Uint::from_u64(i), exp64, m64));
        assert_eq!(r, Uint::one()); // Fermat's Little Theorem
    }
    let pow64_us = t2.elapsed().as_micros();

    let exp128 = m128 - Uint::one();
    let t3 = std::time::Instant::now();
    for i in 2..(2 + pow_iters) {
        let r = std::hint::black_box(modpow_u256(Uint::from_u64(i), exp128, m128));
        assert_eq!(r, Uint::one()); // Fermat's Little Theorem
    }
    let pow128_us = t3.elapsed().as_micros();

    let mut add_acc = Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211);
    let t4 = std::time::Instant::now();
    for _ in 0..iterations {
        add_acc = std::hint::black_box(add_mod_u256(std::hint::black_box(add_acc), step128, m128));
    }
    let add128_us = t4.elapsed().as_micros();
    let expected_add = add_mod_u256(
        Uint::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211),
        mul_mod_u512(step128, Uint::from_u64(iterations), m128),
        m128,
    );
    assert_eq!(add_acc, expected_add);

    let gcd_iters: u64 = 10_000;
    let t5 = std::time::Instant::now();
    for i in 0..gcd_iters {
        let a = Uint::from_u64(18_446_744_073_709_551_557 - i);
        let b = Uint::from_u64(9_876_543_210_987_654_323 + i);
        let g = std::hint::black_box(gcd_u256(std::hint::black_box(a), std::hint::black_box(b)));
        assert!(g >= Uint::one());
    }
    let gcd64_us = t5.elapsed().as_micros();

    let t6 = std::time::Instant::now();
    for i in 0..gcd_iters {
        let a = m128 - Uint::from_u64(i);
        let b = step128 + Uint::from_u64(i);
        let g = std::hint::black_box(gcd_u256(std::hint::black_box(a), std::hint::black_box(b)));
        assert!(g >= Uint::one());
    }
    let gcd128_us = t6.elapsed().as_micros();

    let prime_iters: u64 = 500;
    let t7 = std::time::Instant::now();
    for i in 0..prime_iters {
        let cand = Uint::from_u64(18_446_744_073_709_551_557 - 2 * i);
        let _ = std::hint::black_box(verified_is_prime_low(std::hint::black_box(cand)));
    }
    let prime_low_us = t7.elapsed().as_micros();

    let rho_iters: u64 = 20;
    let rho_semiprime_68 = Uint::from_u128(1_000_003u128 * 1_000_000_000_039u128);
    let t8 = std::time::Instant::now();
    for _ in 0..rho_iters {
        let f = std::hint::black_box(pollard_rho_brent_u256(std::hint::black_box(
            rho_semiprime_68,
        )))
        .expect("pollard_rho_brent_u256 should factor 68-bit semiprime");
        assert!(f > Uint::one() && f < rho_semiprime_68);
        assert_eq!(rho_semiprime_68 % f, Uint::zero());
    }
    let rho_us = t8.elapsed().as_micros();

    let qf_iters: u64 = 50;
    let qf_prime_above_64 = Uint::from_u128(18_446_744_073_709_551_629u128); // 2^64 + 13
    let qf_smooth_above_64 = Uint::from_u128(2 * 3 * 5 * 7 * 9_973u128) * m64;
    let t9 = std::time::Instant::now();
    for _ in 0..qf_iters {
        let r1 = std::hint::black_box(quick_factor_u256(std::hint::black_box(qf_prime_above_64)));
        assert!(r1.is_complete());
        let r2 = std::hint::black_box(quick_factor_u256(std::hint::black_box(qf_smooth_above_64)));
        assert!(r2.is_complete());
    }
    let quick_factor_us = t9.elapsed().as_micros();

    eprintln!(
        "[microbench] mul_mod_u512(64b x{iterations})={mul64_us}us, mul_mod_u512(128b x{iterations})={mul128_us}us, modpow_u256(64b x{pow_iters})={pow64_us}us, modpow_u256(128b x{pow_iters})={pow128_us}us, add_mod_u256(128b x{iterations})={add128_us}us, gcd_u256(64b x{gcd_iters})={gcd64_us}us, gcd_u256(128b x{gcd_iters})={gcd128_us}us, verified_is_prime_low(64b x{prime_iters})={prime_low_us}us, pollard_rho_brent_u256(68b x{rho_iters})={rho_us}us, quick_factor_u256(>64b x{qf_iters})={quick_factor_us}us"
    );
}

#[test]
#[ignore]
fn bench_phase1_167_prime_baseline() {
    crate::lean_ffi::initialize_lean_runtime();
    let target_bound = Uint::from_u128(u128::MAX);
    let t0 = std::time::Instant::now();
    let res = crate::sieve::phase1_global_annihilation_sieve(
        1000,
        4,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(!res.components.is_empty());
    eprintln!(
        "[phase1-167-prime-baseline] elapsed={}ms, components={}",
        elapsed_ms,
        res.components.len()
    );
}

#[test]
fn test_composite_tonelli_shanks_zero_ffi_calls_during_iteration() {
    crate::lean_ffi::initialize_lean_runtime();
    let factors: Vec<Uint> = [3u64, 5, 7, 11, 13]
        .into_iter()
        .map(Uint::from_u64)
        .collect();

    let calls_before_build = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    let mut iter = composite_tonelli_shanks(Int::one(), &factors);
    let calls_after_build = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());

    // Construction precomputes CRT weights with exactly k = 5 mod_inverse FFI calls.
    assert_eq!(
        calls_after_build - calls_before_build,
        factors.len(),
        "Expected exactly k modular inverse calls during composite_tonelli_shanks construction"
    );

    let roots: Vec<Int> = iter.by_ref().collect();
    let calls_after_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());

    assert_eq!(roots.len(), 32);
    assert!(!iter.math_interruption);
    assert_eq!(
        calls_after_iter, calls_after_build,
        "RootIterator::next must make zero modular inverse FFI calls after construction"
    );

    // Also verify next_big() uses cached weights with zero extra FFI calls.
    let mut iter_big = composite_tonelli_shanks(Int::one(), &factors);
    let calls_before_big_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    let mut big_count = 0usize;
    while iter_big.next_big().is_some() {
        big_count += 1;
    }
    let calls_after_big_iter = crate::lean_ffi::TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.get());
    assert_eq!(big_count, 32);
    assert!(!iter_big.math_interruption);
    assert_eq!(calls_after_big_iter, calls_before_big_iter);
}

#[test]
fn test_composite_tonelli_shanks_parity_with_solve_crt() {
    crate::lean_ffi::initialize_lean_runtime();

    // Multi-factor including prime powers and powers of 2: 2^4 * 3^2 * 5 * 7 = 5040
    let factors: Vec<Uint> = [2u64, 2, 2, 2, 3, 3, 5, 7]
        .into_iter()
        .map(Uint::from_u64)
        .collect();
    let total_mod = Uint::from_u64(16 * 9 * 5 * 7);
    let n = Int::one();

    let mut iter = composite_tonelli_shanks(n, &factors);
    let mut actual: Vec<Int> = iter.by_ref().collect();
    assert!(!iter.math_interruption);
    actual.sort();

    // Build expected roots directly via solve_crt
    let r2 = solve_mod_2_k(n, 4);
    let r3 = vec![Int::from_u32(1), Int::from_u32(8)];
    let r5 = vec![Int::from_u32(1), Int::from_u32(4)];
    let r7 = vec![Int::from_u32(1), Int::from_u32(6)];
    let moduli = [
        Int::from_u32(16),
        Int::from_u32(9),
        Int::from_u32(5),
        Int::from_u32(7),
    ];
    let mut expected = Vec::new();
    for &a in &r2 {
        for &b in &r3 {
            for &c in &r5 {
                for &d in &r7 {
                    expected.push(solve_crt(&[a, b, c, d], &moduli).unwrap());
                }
            }
        }
    }
    expected.sort();
    assert_eq!(actual, expected);
    for &r in &actual {
        assert_eq!(
            mul_mod_u512(r.as_uint(), r.as_uint(), total_mod),
            Uint::one()
        );
    }

    // Single prime factor
    let single: Vec<Int> =
        composite_tonelli_shanks(Int::from_u32(4), &[Uint::from_u64(17)]).collect();
    let mut single_sorted = single;
    single_sorted.sort();
    assert_eq!(single_sorted, vec![Int::from_u32(2), Int::from_u32(15)]);

    // Quadratic non-residue (2 is a non-residue mod 5)
    let mut nr_iter =
        composite_tonelli_shanks(Int::from_u32(2), &[Uint::from_u64(3), Uint::from_u64(5)]);
    assert_eq!(nr_iter.next(), None);
    assert!(!nr_iter.math_interruption);
}

#[test]
fn test_tonelli_shanks_multi_width_and_cached_crt_parity() {
    // Primes across 64-bit, 128-bit, and 256-bit widths
    let primes = [
        Uint::from_u64(2),
        Uint::from_u64(18_446_744_073_709_551_557), // 2^64 - 59
        Uint::from_u128(u128::MAX - 158),           // 2^128 - 159
        (Uint::one() << 255) - Uint::from_u64(19),  // 2^255 - 19
    ];

    assert_eq!(tonelli_shanks(Int::from_u32(5), Int::zero()), None);
    assert_eq!(tonelli_shanks(Int::from_u32(5), -Int::from_u32(7)), None);

    for &p_u in &primes {
        let p = p_u.as_int();
        assert_eq!(tonelli_shanks(Int::zero(), p), Some(Int::zero()));
        let x = Uint::from_u64(123_456_789) % p_u;
        let sq = mul_mod_u512(x, x, p_u).as_int();
        let r = tonelli_shanks(sq, p).expect("square must have a root");
        assert_eq!(mul_mod_u512(r.as_uint(), r.as_uint(), p_u), sq.as_uint());
        // Negative and unreduced residue inputs
        let r_neg = tonelli_shanks(sq - p, p).expect("negative congruent square must have a root");
        assert_eq!(
            mul_mod_u512(r_neg.as_uint(), r_neg.as_uint(), p_u),
            sq.as_uint()
        );
        let r_unred =
            tonelli_shanks(sq + p, p).expect("unreduced congruent square must have a root");
        assert_eq!(
            mul_mod_u512(r_unred.as_uint(), r_unred.as_uint(), p_u),
            sq.as_uint()
        );
    }

    // Verify cached CRT via composite_tonelli_shanks across >128-bit product of odd primes
    let p1 = Uint::from_u64(18_446_744_073_709_551_557);
    let p2 = Uint::from_u64(18_446_744_073_709_551_533);
    let p3 = Uint::from_u64(1_000_000_007);
    let factors = [p1, p2, p3];
    let n = Int::from_u64(49); // 7^2 is a quadratic residue mod every prime
    let mut iter = composite_tonelli_shanks(n, &factors);
    let roots: Vec<Int> = iter.by_ref().collect();
    assert!(!iter.math_interruption);
    assert_eq!(roots.len(), 8);
    let total_mod = p1 * p2 * p3;
    for r in roots {
        assert!(r >= Int::zero());
        assert!(r.as_uint() < total_mod);
        assert_eq!(
            mul_mod_u512(r.as_uint(), r.as_uint(), total_mod),
            Uint::from_u64(49)
        );
    }
}
