use super::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn prop_mul_mod_u512_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        a_unreduced in any::<bool>(),
        b_unreduced in any::<bool>(),
    ) {
        let mut m_bytes = [0u8; 64];
        let active_limbs = match m_regime {
            0 => 1, // m < 2^64
            1 => 2, // m < 2^128
            2 => 4, // m < 2^256
            _ => 8, // m up to 2^512 - 1
        };
        for (i, &limb) in m_limbs.iter().take(active_limbs).enumerate() {
            m_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        let mut m = Uint::from_le_bytes(m_bytes);
        if m == Uint::zero() {
            m = Uint::one();
        }

        let mut a_bytes = [0u8; 64];
        let mut b_bytes = [0u8; 64];
        for (i, &limb) in a_limbs.iter().enumerate() {
            a_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        for (i, &limb) in b_limbs.iter().enumerate() {
            b_bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        let a_raw = Uint::from_le_bytes(a_bytes);
        let b_raw = Uint::from_le_bytes(b_bytes);
        let a = if a_unreduced { a_raw } else { a_raw % m };
        let b = if b_unreduced { b_raw } else { b_raw % m };

        let res = mul_mod_u512(a, b, m);
        let expected = reference_mul_mod_u512(a, b, m);
        prop_assert_eq!(res, expected);
        prop_assert_eq!(res, mul_mod_u512(b, a, m));
    }

    #[test]
    fn prop_mul_mod_u128(
        a in any::<u128>(),
        b in any::<u128>(),
        m in 1u128..=u128::MAX,
    ) {
        let res = mul_mod_u128(a, b, m);
        let expected = if m == 1 {
            0
        } else {
            let a_big = num_bigint::BigUint::from(a);
            let b_big = num_bigint::BigUint::from(b);
            let m_big = num_bigint::BigUint::from(m);
            u128::try_from((a_big * b_big) % m_big).unwrap()
        };
        prop_assert_eq!(res, expected);
        prop_assert_eq!(mul_mod_u128(a, b, m), mul_mod_u128(b, a, m));
    }

    #[test]
    fn prop_modpow_u256(
        base_u in any::<u128>(),
        exp_u in 0u64..10000u64,
        m_u in 1u128..=u128::MAX,
    ) {
        let base = Uint::from_u128(base_u);
        let exp = Uint::from_u64(exp_u);
        let modulus = Uint::from_u128(m_u);
        let res = modpow_u256(base, exp, modulus);
        if modulus <= Uint::one() {
            prop_assert_eq!(res, Uint::zero());
        } else {
            let base_big = num_bigint::BigUint::from(base_u);
            let exp_big = num_bigint::BigUint::from(exp_u);
            let m_big = num_bigint::BigUint::from(m_u);
            let expected_big = base_big.modpow(&exp_big, &m_big);
            let expected_u128 = u128::try_from(expected_big).unwrap();
            prop_assert_eq!(res, Uint::from_u128(expected_u128));
        }
    }

    #[test]
    fn prop_mod_inverse_u512_identity(
        a_u in 1u128..=u128::MAX,
        m_u in 2u128..=u128::MAX,
    ) {
        let a = Uint::from_u128(a_u);
        let m = Uint::from_u128(m_u);
        let g = gcd_u256(a, m);
        let inv_opt = mod_inverse_u512(a, m);
        if g == Uint::one() {
            let inv = inv_opt.expect("Inverse must exist for coprime a and m");
            prop_assert!(inv < m, "a_inv must be less than m");
            let prod_mod = mul_mod_u512(a, inv, m);
            prop_assert_eq!(prod_mod, Uint::one(), "Modular inverse identity (a * a_inv) % m == 1 failed");
        } else {
            prop_assert_eq!(inv_opt, None, "Inverse should not exist when gcd(a, m) > 1");
        }
    }

    #[test]
    fn prop_tonelli_shanks_quadratic_residue(
        p_idx in 0usize..1000usize,
        x_raw in any::<u64>(),
    ) {
        let primes = [
            3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
            79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
            10007, 10009, 1000003, 1000033, 1000000007, 206158430209
        ];
        let p_val = primes[p_idx % primes.len()];
        let p = Int::from_u64(p_val);
        let x = Int::from_u64(x_raw % p_val);
        let n = mul_mod_u256(x.as_uint(), x.as_uint(), p.as_uint()).as_int();

        if let Some(r) = tonelli_shanks(n, p) {
            let sq = mul_mod_u256(r.as_uint(), r.as_uint(), p.as_uint()).as_int();
            prop_assert_eq!(sq, n, "Tonelli-Shanks output r^2 % p must equal n % p");
        } else {
            prop_assert!(false, "Tonelli-Shanks failed for valid quadratic residue n = x^2 mod p");
        }
    }

    #[test]
    fn prop_sigma_cached_multiplicativity(
        p_idx1 in 0usize..500usize,
        p_idx2 in 0usize..500usize,
        pow1 in 1u32..=5u32,
        pow2 in 1u32..=5u32,
    ) {
        let primes = [
            2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
            73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151
        ];
        let p1_val = primes[p_idx1 % primes.len()];
        let p2_val = primes[p_idx2 % primes.len()];
        if p1_val != p2_val {
            let cache = HashMap::new();
            let sig1 = sigma_cached(&cache, Uint::from_u64(p1_val), pow1);
            let sig2 = sigma_cached(&cache, Uint::from_u64(p2_val), pow2);

            let combined_sigma = sig1 * sig2;

            let mut sum = Uint::zero();
            let mut p1_p = Uint::one();
            let p1_u = Uint::from_u64(p1_val);
            let p2_u = Uint::from_u64(p2_val);

            for _ in 0..=pow1 {
                let mut p2_p = Uint::one();
                for _ in 0..=pow2 {
                    sum += p1_p * p2_p;
                    p2_p *= p2_u;
                }
                p1_p *= p1_u;
            }

            prop_assert_eq!(combined_sigma, sum, "sigma_cached multiplicativity failed for coprime inputs");
        }
    }

    #[test]
    fn prop_composite_tonelli_shanks_matches_solve_crt(
        mask in 1u8..32u8,
        x_raw in any::<u64>(),
    ) {
        let pool = [3u64, 5, 7, 11, 13];
        let mut factors = Vec::new();
        let mut total_mod = Uint::one();
        for (i, &p) in pool.iter().enumerate() {
            if (mask & (1u8 << i)) != 0 {
                let p_u = Uint::from_u64(p);
                factors.push(p_u);
                total_mod *= p_u;
            }
        }
        let x = Uint::from_u64(x_raw) % total_mod;
        let n = mul_mod_u512(x, x, total_mod).as_int();

        let mut iter = composite_tonelli_shanks(n, &factors);
        let mut roots: Vec<Int> = iter.by_ref().collect();
        prop_assert!(!iter.math_interruption);
        roots.sort();
        prop_assert!(roots.contains(&x.as_int()));
        for &r in &roots {
            prop_assert!(r >= Int::zero() && r < total_mod.as_int());
            prop_assert_eq!(mul_mod_u512(r.as_uint(), r.as_uint(), total_mod), n.as_uint());
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn prop_add_mod_u256_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        a_unreduced in any::<bool>(),
        b_unreduced in any::<bool>(),
    ) {
        let active_limbs = match m_regime {
            0 => 1,
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let mut m = limbs_to_uint(m_limbs, active_limbs);
        if m == Uint::zero() {
            m = Uint::one();
        }
        let a_raw = limbs_to_uint(a_limbs, 8);
        let b_raw = limbs_to_uint(b_limbs, 8);
        let a = if a_unreduced { a_raw } else { a_raw % m };
        let b = if b_unreduced { b_raw } else { b_raw % m };

        let a_big = crate::biguint_verify::uint_to_biguint(a);
        let b_big = crate::biguint_verify::uint_to_biguint(b);
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        let expected =
            crate::biguint_verify::biguint_to_uint(&((a_big + b_big) % m_big)).unwrap();
        prop_assert_eq!(add_mod_u256(a, b, m), expected);
    }

    #[test]
    fn prop_modpow_u256_all_widths(
        base_limbs in any::<[u64; 8]>(),
        exp_u in 0u64..2000u64,
        m_limbs in any::<[u64; 8]>(),
        m_regime in 0u8..4u8,
        base_unreduced in any::<bool>(),
    ) {
        let active_limbs = match m_regime {
            0 => 1,
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let mut m = limbs_to_uint(m_limbs, active_limbs);
        if m <= Uint::one() {
            m = Uint::from_u64(2);
        }
        let base_raw = limbs_to_uint(base_limbs, 8);
        let base = if base_unreduced { base_raw } else { base_raw % m };
        let exp = Uint::from_u64(exp_u);

        let b_big = crate::biguint_verify::uint_to_biguint(base);
        let e_big = crate::biguint_verify::uint_to_biguint(exp);
        let m_big = crate::biguint_verify::uint_to_biguint(m);
        let expected =
            crate::biguint_verify::biguint_to_uint(&b_big.modpow(&e_big, &m_big)).unwrap();
        prop_assert_eq!(modpow_u256(base, exp, m), expected);
    }

    #[test]
    fn prop_gcd_u256_all_widths(
        a_limbs in any::<[u64; 8]>(),
        b_limbs in any::<[u64; 8]>(),
        a_regime in 0u8..4u8,
        b_regime in 0u8..4u8,
    ) {
        let a_active = match a_regime { 0 => 1, 1 => 2, 2 => 4, _ => 8 };
        let b_active = match b_regime { 0 => 1, 1 => 2, 2 => 4, _ => 8 };
        let a = limbs_to_uint(a_limbs, a_active);
        let b = limbs_to_uint(b_limbs, b_active);

        let a_big = crate::biguint_verify::uint_to_biguint(a);
        let b_big = crate::biguint_verify::uint_to_biguint(b);
        let expected =
            crate::biguint_verify::biguint_to_uint(&reference_gcd_biguint(a_big, b_big)).unwrap();
        prop_assert_eq!(gcd_u256(a, b), expected);
    }

    #[test]
    fn prop_quick_factor_u256_multi_width_products(
        small_exp_2 in 0u32..140u32,
        small_idx_a in 0usize..10usize,
        small_idx_b in 0usize..10usize,
        med_idx in 0usize..4usize,
    ) {
        let small_primes = [3u64, 5, 7, 11, 13, 97, 997, 4999, 9967, 9973];
        let med_primes = [10_007u64, 10_009, 100_003, 1_000_003];
        let n = (Uint::one() << small_exp_2)
            * Uint::from_u64(small_primes[small_idx_a])
            * Uint::from_u64(small_primes[small_idx_b])
            * Uint::from_u64(med_primes[med_idx]);

        match quick_factor_u256(n) {
            FactorizationResult::Complete(facs) => {
                let mut prod = Uint::one();
                for window in facs.windows(2) {
                    prop_assert!(window[0] <= window[1]);
                }
                for &f in &facs {
                    prop_assert!(verified_is_prime(f));
                    prod *= f;
                }
                prop_assert_eq!(prod, n);
            }
            other => prop_assert!(false, "Expected Complete factorization, got {:?}", other),
        }
    }
}
