use super::*;
use crate::types::UintExt;

#[test]
fn test_uint_biguint_roundtrip() {
    let vals = [
        <Uint as UintExt>::zero(),
        Uint::from_u32(1),
        Uint::from_u128(u128::MAX),
        Uint::MAX,
        Uint::from_u32(1) << 300u32,
    ];
    for v in vals {
        let b = uint_to_biguint(v);
        assert_eq!(biguint_to_uint(&b), Some(v));
    }

    let over_512 = BigUint::one() << 512usize;
    assert_eq!(biguint_to_uint(&over_512), None);
}

#[test]
fn test_solve_crt_biguint_exceeds_512_bits() {
    // Three 200-bit pairwise coprime moduli whose product is ~600 bits (> 512 bits).
    let m1: Uint = (Uint::from_u32(1) << 200u32) + Uint::from_u32(3);
    let m2: Uint = (Uint::from_u32(1) << 200u32) + Uint::from_u32(5);
    let m3: Uint = (Uint::from_u32(1) << 200u32) + Uint::from_u32(7);
    let moduli = [m1.as_int(), m2.as_int(), m3.as_int()];
    let residues = [Int::from_u32(17), Int::from_u32(17), Int::from_u32(17)];

    let (x, total_mod) =
        solve_crt_biguint(&residues, &moduli).expect("CRT over 600-bit modulus must succeed");
    assert!(total_mod.bits() > 512);
    assert_eq!(x, BigUint::from(17u32));
}

#[test]
fn test_solve_crt_biguint_non_coprime_returns_none() {
    let moduli = [Int::from_u32(6), Int::from_u32(10)];
    let residues = [Int::from_u32(1), Int::from_u32(3)];
    assert!(solve_crt_biguint(&residues, &moduli).is_none());
}

#[test]
fn test_sigma_power_biguint_above_512_bits() {
    let base = BigUint::one() << 260usize;
    let sig = sigma_power_biguint(&base, 2);
    assert!(sig.bits() > 512);
    assert_eq!(sig, &base * &base + &base + BigUint::one());
}

#[test]
fn test_evaluate_raycast_candidate_biguint_overflows_512_bits_cleanly() {
    // Choose n_l and z so that n_l * z^2 > 2^512, verifying exact BigUint resolution.
    // Let z = 3, sigma(z^2) = 13. Pick n_l = 2^510, s_l such that 2*n_l*9 + 1 = s_l * 13?
    // Easier: pick s_l = 13, n_l = 2^510 + k such that (2*(n_l*9) + 1) = 13 * 13 = 169 mod?
    // Actually construct exact match:
    // Pick z = 5 (sigma(25) = 31), n_l = 2^508 + 1, total_n = 25 * n_l > 2^512.
    // We need 2*total_n + 1 = 31 * s_l => 50*n_l + 1 ≡ 0 (mod 31).
    // 50 ≡ 19 (mod 31). Find k in 0..31 such that 19*(2^508 + k) + 1 ≡ 0 (mod 31).
    let z = BigUint::from(5u32);
    let base_nl = BigUint::one() << 508usize;
    let mut chosen_nl = None;
    for k in 0u32..31 {
        let cand_nl = &base_nl + BigUint::from(k);
        let two_n_plus_1 = (&cand_nl * BigUint::from(50u32)) + BigUint::one();
        if (&two_n_plus_1 % BigUint::from(31u32)).is_zero() {
            chosen_nl = Some((cand_nl, two_n_plus_1 / BigUint::from(31u32)));
            break;
        }
    }
    let (n_l, s_l) = chosen_nl.expect("must find residue class mod 31");
    assert!((&n_l * &z * &z).bits() > 512);

    assert_eq!(
        evaluate_raycast_candidate_biguint(&n_l, &s_l, &z),
        CandidateCheckOutcome::Match
    );

    // Perturb s_l by +2 => ProvenNonMatch
    let bad_s_l = &s_l + BigUint::from(2u32);
    assert_eq!(
        evaluate_raycast_candidate_biguint(&n_l, &bad_s_l, &z),
        CandidateCheckOutcome::ProvenNonMatch
    );
}
