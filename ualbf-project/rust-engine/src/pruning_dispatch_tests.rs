use super::*;

#[test]
fn test_starvation_under_128bit_bounds() {
    // Values that fit inside 128-bit bounds and trigger the fast path correctly.
    let s_l = Uint::from_u64(10);
    let n_l = Uint::from_u64(10);
    let best_remaining = 1u128 << 63; // ratio of 0.5
    let target_num = 2u64;
    let target_den = 1u64;

    // lhs ratio s_l/n_l * best_remaining/2^64 = 1 * 0.5 = 0.5
    // target ratio * 2 = 2 * 2 = 4
    // 0.5 < 4, so it should prune.
    let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
    assert!(result, "Should prune under 128-bit bounds");
}

#[test]
fn test_starvation_overflow_fallback() {
    // s_l = 1 << 130, n_l = 1 << 130 (overflows u128)
    let s_l = Uint::one() << 130;
    let n_l = Uint::one() << 130;
    // best_remaining = 3 << 63
    let best_remaining = 3u128 << 63;
    let target_num = 2u64;
    let target_den = 1u64;

    // This should trigger the 512-bit fallback (since s_l and n_l overflow 128 bits)
    // and return true (prune) because lhs < rhs.
    let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
    assert!(result, "Should prune using 512-bit fallback");
}

#[test]
fn test_starvation_overflow_fallback_no_prune() {
    // s_l = 1 << 130, n_l = 1 << 130
    let s_l = Uint::one() << 130;
    let n_l = Uint::one() << 130;
    // best_remaining = 5 << 63
    let best_remaining = 5u128 << 63;
    let target_num = 2u64;
    let target_den = 1u64;

    // s_l * best_remaining * target_den = 5 * (1 << 193)
    // (n_l * target_num) << 64 = 4 * (1 << 193)
    // lhs > rhs, so it should NOT prune.
    let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
    assert!(!result, "Should not prune using 512-bit fallback");
}

#[test]
fn test_starvation_intermediate_overflow_fallback() {
    // s_l = 1 << 100, n_l = 1 << 100 (both fit in u128)
    let s_l = Uint::from_u128(1u128 << 100);
    let n_l = Uint::from_u128(1u128 << 100);
    // best_remaining = 1 << 63 (fits in u128)
    // best_num = (1 << 63) * 1
    // s_l * best_num = (1 << 100) * (1 << 63) = 1 << 163 (overflows u128!)
    let best_remaining = 1u128 << 63;
    let target_num = 2u64;
    let target_den = 1u64;

    // Intermediate multiplication overflows u128, so 128-bit fast path bounds check fails.
    // It must fallback directly to exact 512-bit check without mutating terms.
    // s_l * best_remaining * target_den = (1 << 100) * (1 << 63) * 1 = 1 << 163
    // n_l * target_num * (1 << 64) = (1 << 100) * 2 * (1 << 64) = 1 << 165
    // lhs < rhs (1 << 163 < 1 << 165), so it should prune.
    let result = dispatch_starvation_check(s_l, n_l, best_remaining, target_num, target_den);
    assert!(
        result,
        "Should prune using 512-bit fallback when intermediate product overflows u128"
    );
}

#[test]
fn test_cdg_forced_overflow_fallback() {
    // s_l = 1 << 130, n_l = 1 << 130
    let s_l = Uint::one() << 130;
    let n_l = Uint::one() << 130;
    // forced_num = 3 << 64, forced_den = 1 << 64
    let forced_num = Uint::from_u128(3u128 << 64);
    let forced_den = Uint::from_u128(1u128 << 64);
    let target_num = 2u64;
    let target_den = 1u64;

    // lhs = s_l * forced_num * target_den = (1 << 130) * (3 << 64) * 1 = 3 * (1 << 194)
    // rhs = n_l * forced_den * target_num = (1 << 130) * (1 << 64) * 2 = 2 * (1 << 194)
    // lhs > rhs, so it should prune (returns true)
    let result =
        dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
    assert!(result, "Should prune in CDG forced fallback");
}

#[test]
fn test_cdg_forced_overflow_fallback_no_prune() {
    // s_l = 1 << 130, n_l = 1 << 130
    let s_l = Uint::one() << 130;
    let n_l = Uint::one() << 130;
    // forced_num = 1 << 64, forced_den = 1 << 64
    let forced_num = Uint::from_u128(1u128 << 64);
    let forced_den = Uint::from_u128(1u128 << 64);
    let target_num = 2u64;
    let target_den = 1u64;

    // lhs = 1 * (1 << 194)
    // rhs = 2 * (1 << 194)
    // lhs < rhs, so it should NOT prune
    let result =
        dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
    assert!(!result, "Should not prune in CDG forced fallback");
}

#[test]
fn test_cdg_forced_512bit_lhs_overflow() {
    let s_l = Uint::MAX;
    let n_l = Uint::from_u64(10);
    let forced_num = Uint::from_u64(2);
    let forced_den = Uint::from_u64(1);
    let target_num = 2u64;
    let target_den = 1u64;

    let result =
        dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
    assert!(!result, "Should return false on 512-bit lhs overflow");
}

#[test]
fn test_cdg_forced_512bit_rhs_overflow() {
    let s_l = Uint::from_u64(10);
    let n_l = Uint::MAX;
    let forced_num = Uint::from_u64(2);
    let forced_den = Uint::from_u64(1);
    let target_num = 2u64;
    let target_den = 1u64;

    let result =
        dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
    assert!(!result, "Should return false on 512-bit rhs overflow");
}

#[test]
fn test_cdg_forced_512bit_both_overflow() {
    let s_l = Uint::MAX;
    let n_l = Uint::MAX;
    let forced_num = Uint::from_u64(2);
    let forced_den = Uint::from_u64(1);
    let target_num = 2u64;
    let target_den = 1u64;

    let result =
        dispatch_cdg_forced_check(s_l, n_l, forced_num, forced_den, target_num, target_den);
    assert!(!result, "Should return false on 512-bit both overflow");
}

#[test]
fn test_touchard_reachability_dispatch_reachable() {
    let active_mask = vec![1u64];
    let components = vec![];
    // sigma_mod24 = 3 is in {3, 19}, so reachable
    let result = dispatch_touchard_reachability_check(3, &active_mask, 0, &components);
    assert!(!result, "Reachable residue 3 must not be pruned");
}

#[test]
fn test_touchard_reachability_dispatch_unreachable_pruned() {
    let active_mask = vec![1u64];
    // Component with sigma % 24 = 2.
    // Starting at sigma_mod24 = 2, multiplying by 2 yields 4, 8, 16, 8... None in {3, 19}.
    let comp = crate::types::PrimePower {
        p: 2,
        two_e: 2,
        val: Uint::from_u64(4),
        sigma: Uint::from_u64(2),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let components = vec![comp];
    let result = dispatch_touchard_reachability_check(2, &active_mask, 0, &components);
    assert!(
        result,
        "Unreachable mod-24 state should be pruned when verified"
    );
}

#[test]
fn test_touchard_reachability_dispatch_pure_unverified_fallback() {
    let active_mask = vec![1u64];
    let comp = crate::types::PrimePower {
        p: 2,
        two_e: 2,
        val: Uint::from_u64(4),
        sigma: Uint::from_u64(2),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let components = vec![comp];

    let result_unverified =
        dispatch_touchard_reachability_check_internal(2, &active_mask, 0, &components, false);

    if crate::policy::get_proof_mode() == "pure" {
        assert!(
            !result_unverified,
            "Unverified reachability in pure proof mode must fall back (not prune)"
        );
    } else {
        assert!(
            result_unverified,
            "Axiomatic mode allows pruning even if unverified"
        );
    }
}

#[test]
fn test_touchard_universe_sound_global_mod24() {
    // Even with an empty truncated component list, every odd sigma_mod24 residue
    // can still be multiplied by an omitted odd prime power q^(2e) to reach 3 or 19 mod 24,
    // so it must NEVER be pruned. Every even residue is permanently obstructed and MUST prune.
    let active_mask = vec![0u64];
    let empty_components: Vec<crate::types::PrimePower> = vec![];
    for r in 0u32..24 {
        let pruned = dispatch_touchard_reachability_check(r, &active_mask, 0, &empty_components);
        if r % 2 == 0 {
            assert!(
                pruned,
                "Even residue {} mod 24 must be pruned (permanently obstructed)",
                r
            );
        } else {
            assert!(
                !pruned,
                "Odd residue {} mod 24 must NOT be pruned over empty/truncated components",
                r
            );
        }
    }
}

#[test]
fn test_conditioned_mod72_reachability_dispatch() {
    use crate::obstruction::Mod3Partition;
    use crate::state::BitSet;

    let empty_mask = BitSet::new();
    let empty_mod72: Vec<u8> = vec![];
    let empty_mod24: Vec<u8> = vec![];

    // DivisibleBy3 with 3 committed: 3 | sigma_mod72 is globally obstructed even if omitted primes fit.
    assert!(dispatch_conditioned_mod72_reachability_check(
        3,
        Mod3Partition::DivisibleBy3,
        true,
        true,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));
    // DivisibleBy3 with 3 committed, odd & coprime to 3, omitted primes fit -> not pruned.
    assert!(!dispatch_conditioned_mod72_reachability_check(
        13,
        Mod3Partition::DivisibleBy3,
        true,
        true,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));
    // Terminal (!omitted_prime_fits) with 3 committed and no active components:
    // only sigma_mod72 == 19 survives; 43 (≡ 19 mod 24, != 19 mod 72) is pruned.
    assert!(dispatch_conditioned_mod72_reachability_check(
        43,
        Mod3Partition::DivisibleBy3,
        true,
        false,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));
    assert!(!dispatch_conditioned_mod72_reachability_check(
        19,
        Mod3Partition::DivisibleBy3,
        true,
        false,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));

    // DivisibleBy3 with non-empty active mask: 13 * 7 = 91 ≡ 19 (mod 72) -> reachable (not pruned).
    let active_two: BitSet = vec![0b11u64].into();
    let mod72_reachable = [1u8, 7u8];
    let mod24_reachable = [1u8, 7u8];
    assert!(!dispatch_conditioned_mod72_reachability_check(
        13,
        Mod3Partition::DivisibleBy3,
        true,
        false,
        &active_two,
        0,
        &mod72_reachable,
        &mod24_reachable,
    ));
    // Active mask with residue 5: {13, 65} mod 72 cannot reach 19 -> pruned.
    let mod72_unreachable = [1u8, 5u8];
    let mod24_unreachable = [1u8, 5u8];
    assert!(dispatch_conditioned_mod72_reachability_check(
        13,
        Mod3Partition::DivisibleBy3,
        true,
        false,
        &active_two,
        0,
        &mod72_unreachable,
        &mod24_unreachable,
    ));
    // Active mask with out-of-bounds bit set must not panic.
    let active_oob: BitSet = vec![(1u64 << 10) | 0b10u64].into();
    assert!(!dispatch_conditioned_mod72_reachability_check(
        13,
        Mod3Partition::DivisibleBy3,
        true,
        false,
        &active_oob,
        0,
        &mod72_reachable,
        &mod24_reachable,
    ));

    // CoprimeTo3: terminal (!omitted_prime_fits) with empty active components:
    // sigma_mod72 == 19 (≡ 19 mod 24 != 3) is pruned; sigma_mod72 == 3 (≡ 3 mod 24) survives.
    assert!(dispatch_conditioned_mod72_reachability_check(
        19,
        Mod3Partition::CoprimeTo3,
        false,
        false,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));
    assert!(!dispatch_conditioned_mod72_reachability_check(
        3,
        Mod3Partition::CoprimeTo3,
        false,
        false,
        &empty_mask,
        0,
        &empty_mod72,
        &empty_mod24,
    ));
    // CoprimeTo3 with non-empty active mask: 19 * 3 = 57 ≡ 9 (mod 24), 19 * 9 = 171 ≡ 3 (mod 24).
    let mod72_coprime = [3u8, 3u8];
    let mod24_coprime = [3u8, 3u8];
    assert!(!dispatch_conditioned_mod72_reachability_check(
        19,
        Mod3Partition::CoprimeTo3,
        false,
        false,
        &active_two,
        0,
        &mod72_coprime,
        &mod24_coprime,
    ));
    // Only single residue 5 available: {19, 23} mod 24 cannot reach 3 -> pruned (with OOB bit guard).
    assert!(dispatch_conditioned_mod72_reachability_check(
        19,
        Mod3Partition::CoprimeTo3,
        false,
        false,
        &active_oob,
        0,
        &mod72_unreachable,
        &mod24_unreachable,
    ));
}

#[test]
fn test_mod5_reachability_dispatch() {
    use crate::state::BitSet;

    let empty_mask = BitSet::new();
    let empty_mod5: Vec<u8> = vec![];

    // r5 == 0 is always globally obstructed regardless of omitted_prime_fits.
    assert!(dispatch_mod5_reachability_check(
        0,
        false,
        true,
        &empty_mask,
        0,
        &empty_mod5
    ));
    assert!(dispatch_mod5_reachability_check(
        0,
        true,
        true,
        &empty_mask,
        0,
        &empty_mod5
    ));

    // Nonzero r5 with omitted primes fitting -> never pruned.
    for r in 1u8..5 {
        assert!(!dispatch_mod5_reachability_check(
            r,
            true,
            true,
            &empty_mask,
            0,
            &empty_mod5
        ));
    }

    // Terminal (!omitted_prime_fits) with empty active components:
    // 5 | N => target {1}; 5 ∤ N => target {1, 3, 4}.
    assert!(!dispatch_mod5_reachability_check(
        1,
        true,
        false,
        &empty_mask,
        0,
        &empty_mod5
    ));
    assert!(dispatch_mod5_reachability_check(
        3,
        true,
        false,
        &empty_mask,
        0,
        &empty_mod5
    ));
    assert!(!dispatch_mod5_reachability_check(
        3,
        false,
        false,
        &empty_mask,
        0,
        &empty_mod5
    ));
    assert!(dispatch_mod5_reachability_check(
        2,
        false,
        false,
        &empty_mask,
        0,
        &empty_mod5
    ));

    // Non-empty active mask: 3 * 2 = 6 ≡ 1 (mod 5) reaches target {1} when 5 | N.
    let active_two: BitSet = vec![0b11u64].into();
    let mod5_with_two = [1u8, 2u8];
    assert!(!dispatch_mod5_reachability_check(
        3,
        true,
        false,
        &active_two,
        0,
        &mod5_with_two
    ));
    // Non-empty active mask with only residue 4: 3 * 4 = 12 ≡ 2 (mod 5) -> {3, 2} misses {1}.
    let mod5_with_four = [1u8, 4u8];
    assert!(dispatch_mod5_reachability_check(
        3,
        true,
        false,
        &active_two,
        0,
        &mod5_with_four
    ));
    // Active mask with out-of-bounds bit set must not panic and still reach target {1, 3, 4}:
    // 2 * 2 = 4 (mod 5) -> survives.
    let active_oob: BitSet = vec![(1u64 << 12) | 0b10u64].into();
    assert!(!dispatch_mod5_reachability_check(
        2,
        false,
        false,
        &active_oob,
        0,
        &mod5_with_two
    ));
}

#[test]
fn test_mod16_conservation_dispatch_weight2_and_weight3_witnesses() {
    use crate::state::BitSet;

    let empty_mask = BitSet::new();
    let empty_comps: Vec<crate::types::PrimePower> = vec![];

    let make_comp = |p: u64, two_e: u32, val: u64, sigma: u64| crate::types::PrimePower {
        p,
        two_e,
        val: Uint::from_u64(val),
        sigma: Uint::from_u64(sigma),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 0,
    };

    // Verify chi16 values for weight-2 (3^4, 7^2, 17^8) and weight-3 (5^6) witnesses.
    // sigma(3^4) = 121 ≡ 9 (mod 16) => chi16 = 2
    assert_eq!(chi16_of_sigma(Uint::from_u64(121)), Some(2));
    // sigma(7^2) = 57 ≡ 9 (mod 16) => chi16 = 2
    assert_eq!(chi16_of_sigma(Uint::from_u64(57)), Some(2));
    // sigma(17^8) = (17^9 - 1) / 16 = 7411742281 ≡ 9 (mod 16) => chi16 = 2
    let sigma_17_8 = Uint::from_u64((17u64.pow(9) - 1) / 16);
    assert_eq!(chi16_of_sigma(sigma_17_8), Some(2));
    // sigma(5^6) = 19531 ≡ 11 (mod 16) => chi16 = 3
    assert_eq!(chi16_of_sigma(Uint::from_u64(19_531)), Some(3));
    // sigma(17^2) = 307 ≡ 3 (mod 16) => chi16 = 1
    assert_eq!(chi16_of_sigma(Uint::from_u64(307)), Some(1));

    // Weight-2 witnesses (3^4, 7^2, 17^8): chi16 = 2.
    // Even if an omitted q ≡ 3 (mod 4) fits (even shift), residue 1 is still unreachable -> pruned.
    for &sigma_w2 in &[Uint::from_u64(121), Uint::from_u64(57), sigma_17_8] {
        let chi = chi16_of_sigma(sigma_w2).unwrap();
        assert_eq!(chi, 2);
        assert!(dispatch_mod16_conservation_check(
            chi,
            false,
            false,
            &empty_mask,
            0,
            &empty_comps
        ));
        assert!(dispatch_mod16_conservation_check(
            chi,
            true,
            false,
            &empty_mask,
            0,
            &empty_comps
        ));
    }

    // Weight-3 witness (5^6): chi16 = 3 (odd parity, so legacy mod-4 check could NOT prune it!).
    // When no omitted prime fits and no remaining active component shifts 3 -> 1, prune!
    let chi_5_6 = chi16_of_sigma(Uint::from_u64(19_531)).unwrap();
    assert_eq!(chi_5_6, 3);
    assert!(dispatch_mod16_conservation_check(
        chi_5_6,
        false,
        false,
        &empty_mask,
        0,
        &empty_comps
    ));
    // If an active weight-2 component (7^2, chi16 = 2) is available, 3 + 2 ≡ 1 (mod 4) -> NOT pruned.
    let comp_7_2 = make_comp(7, 2, 49, 57);
    let mask_one: BitSet = vec![1u64].into();
    assert!(!dispatch_mod16_conservation_check(
        chi_5_6,
        false,
        false,
        &mask_one,
        0,
        &[comp_7_2]
    ));
    // If an omitted prime q ≡ 3 (mod 4) fits, even shift +2 can reach 3 + 2 ≡ 1 (mod 4) -> NOT pruned.
    assert!(!dispatch_mod16_conservation_check(
        chi_5_6,
        true,
        false,
        &empty_mask,
        0,
        &empty_comps
    ));

    // Weight-2 witness (chi16 = 2) + active weight-3 witness (5^6, chi16 = 3): 2 + 3 ≡ 1 (mod 4) -> NOT pruned.
    let comp_5_6 = make_comp(5, 6, 15_625, 19_531);
    assert!(!dispatch_mod16_conservation_check(
        2,
        false,
        false,
        &mask_one,
        0,
        &[comp_5_6]
    ));

    // Weight-2 witness (chi16 = 2) + active weight-1 component (17^2, chi16 = 1): 2 + 1 = 3 != 1 -> pruned!
    let comp_17_2 = make_comp(17, 2, 289, 307);
    assert!(dispatch_mod16_conservation_check(
        2,
        false,
        false,
        &mask_one,
        0,
        &[comp_17_2]
    ));

    // Residue 1 already reached -> never pruned.
    assert!(!dispatch_mod16_conservation_check(
        1,
        false,
        false,
        &empty_mask,
        0,
        &empty_comps
    ));

    // Omitted prime q ≡ 1 (mod 4) fits -> all residues reachable -> never pruned.
    assert!(!dispatch_mod16_conservation_check(
        0,
        true,
        true,
        &empty_mask,
        0,
        &empty_comps
    ));
}
