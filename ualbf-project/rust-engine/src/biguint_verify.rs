use crate::math::factorization::{quick_factor_u256, FactorizationResult};
use crate::types::{Int, IntExt, Uint};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};

/// Tri-state result of verifying a candidate `z` against a required `sigma(z^2)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CandidateCheckOutcome {
    /// Exact verification succeeded: `sigma(z^2) == required_s_r`.
    Match,
    /// Exact verification proved `sigma(z^2) != required_s_r` (or candidate violates necessary conditions).
    ProvenNonMatch,
    /// Candidate could not be definitively resolved on the fast path (e.g., partial/failed factorization
    /// or unverified primality) and must be queued for extended sidecar resolution.
    Unresolved {
        z: String,
        required_s_r: String,
        reason: String,
    },
}

/// Convert a 512-bit `Uint` into an arbitrary-precision `BigUint`.
#[inline]
pub fn uint_to_biguint(val: Uint) -> BigUint {
    BigUint::from_bytes_le(&val.to_le_bytes())
}

/// Convert a non-negative 512-bit `Int` into a `BigInt`.
#[inline]
pub fn int_to_bigint(val: Int) -> BigInt {
    if val < Int::zero() {
        // Handle two's complement safely even for Int::MIN by negating magnitude via bytes
        let neg_bytes = val.to_le_bytes();
        // Two's complement magnitude of negative 512-bit integer: (!bytes) + 1
        let mut mag = [0u8; 64];
        let mut carry = 1u16;
        for (i, &b) in neg_bytes.iter().enumerate() {
            let sum = (!b) as u16 + carry;
            mag[i] = sum as u8;
            carry = sum >> 8;
        }
        BigInt::from_bytes_le(Sign::Minus, &mag)
    } else {
        BigInt::from_bytes_le(Sign::Plus, &val.to_le_bytes())
    }
}

/// Try to convert an arbitrary-precision `BigUint` back into a 512-bit `Uint`.
/// Returns `None` if `val` exceeds 512 bits.
pub fn biguint_to_uint(val: &BigUint) -> Option<Uint> {
    let bytes = val.to_bytes_le();
    if bytes.len() > 64 {
        return None;
    }
    let mut padded = [0u8; 64];
    padded[..bytes.len()].copy_from_slice(&bytes);
    Some(Uint::from_le_bytes(padded))
}

/// Try to convert a non-negative `BigUint` into a non-negative 512-bit `Int`.
/// Returns `None` if `val > Int::MAX` (i.e. >= 2^511).
pub fn biguint_to_int(val: &BigUint) -> Option<Int> {
    let u = biguint_to_uint(val)?;
    Int::try_from(u).ok()
}

/// Compute modular inverse `a^{-1} mod m` in arbitrary-precision arithmetic.
/// Returns `None` if `m == 0` or `gcd(a, m) != 1`.
pub fn mod_inverse_biguint(a: &BigUint, m: &BigUint) -> Option<BigUint> {
    if m.is_zero() {
        return None;
    }
    if m.is_one() {
        return Some(BigUint::zero());
    }

    let m_signed = BigInt::from_biguint(Sign::Plus, m.clone());
    let mut r = m_signed.clone();
    let mut new_r = BigInt::from_biguint(Sign::Plus, a % m);
    let mut t = BigInt::zero();
    let mut new_t = BigInt::one();

    while !new_r.is_zero() {
        let q = &r / &new_r;
        let next_r = &r - &q * &new_r;
        let next_t = &t - &q * &new_t;
        r = new_r;
        new_r = next_r;
        t = new_t;
        new_t = next_t;
    }

    if r != BigInt::one() {
        return None;
    }

    if t < BigInt::zero() {
        t += &m_signed;
    }
    t.to_biguint()
}

/// Arbitrary-precision Chinese Remainder Theorem solver for pairwise coprime moduli.
/// Returns `Some((x, total_mod))` where `0 <= x < total_mod` and `x ≡ residues[i] (mod moduli[i])`,
/// or `None` if inputs are empty, mismatched, contain non-positive moduli, or moduli are not coprime.
pub fn solve_crt_biguint(residues: &[Int], moduli: &[Int]) -> Option<(BigUint, BigUint)> {
    if residues.len() != moduli.len() || moduli.is_empty() {
        return None;
    }

    let mut total_mod = BigUint::one();
    let mut moduli_big = Vec::with_capacity(moduli.len());
    for &m in moduli {
        if m <= Int::zero() {
            return None;
        }
        let m_big = uint_to_biguint(m.as_uint());
        total_mod *= &m_big;
        moduli_big.push(m_big);
    }

    let mut x = BigUint::zero();
    for (&r, m_big) in residues.iter().zip(moduli_big.iter()) {
        let m_signed = BigInt::from_biguint(Sign::Plus, m_big.clone());
        let mut r_mod = int_to_bigint(r) % &m_signed;
        if r_mod < BigInt::zero() {
            r_mod += &m_signed;
        }
        let r_big = r_mod.to_biguint()?;

        let m_i = &total_mod / m_big;
        let m_i_mod_m = &m_i % m_big;
        let y_i = mod_inverse_biguint(&m_i_mod_m, m_big)?;

        let term = ((r_big * y_i) % &total_mod * m_i) % &total_mod;
        x = (x + term) % &total_mod;
    }

    Some((x, total_mod))
}

/// Exact geometric sum `sigma(base^{two_e}) = 1 + base + base^2 + ... + base^{two_e}` in `BigUint`.
/// Never overflows.
pub fn sigma_power_biguint(base: &BigUint, two_e: u32) -> BigUint {
    let mut sum = BigUint::one();
    let mut current = BigUint::one();
    for _ in 1..=two_e {
        current *= base;
        sum += &current;
    }
    sum
}

/// Compute exact `sigma(z^2)` from a sorted slice of prime factors of `z` using `BigUint`.
pub fn sigma_square_from_sorted_factors_biguint(factors: &[BigUint]) -> BigUint {
    let mut s_r = BigUint::one();
    let mut idx = 0;
    while idx < factors.len() {
        let p = &factors[idx];
        let mut count = 1u32;
        while idx + (count as usize) < factors.len() && &factors[idx + (count as usize)] == p {
            count += 1;
        }
        s_r *= sigma_power_biguint(p, 2 * count);
        idx += count as usize;
    }
    s_r
}

/// Compute exact `sigma(z^2)` from a sorted slice of 512-bit `Uint` prime factors using `BigUint`.
pub fn sigma_square_from_sorted_uint_factors_biguint(factors: &[Uint]) -> BigUint {
    let mut s_r = BigUint::one();
    let mut idx = 0;
    while idx < factors.len() {
        let p_u = factors[idx];
        let mut count = 1u32;
        while idx + (count as usize) < factors.len() && factors[idx + (count as usize)] == p_u {
            count += 1;
        }
        let p_big = uint_to_biguint(p_u);
        s_r *= sigma_power_biguint(&p_big, 2 * count);
        idx += count as usize;
    }
    s_r
}

/// Cold-path `BigUint` candidate verifier for `sigma(z^2) == required_s_r`.
///
/// If `complete_factors` is `Some(factors)`, uses the already-computed complete sorted prime
/// factorization of `z` directly (e.g., when only the `s_r` product overflowed 512 bits).
/// Otherwise attempts fast factoring when `z` fits in `Uint`, returning `Unresolved` if
/// factorization is partial/failed or `z` exceeds 512 bits.
pub fn verify_candidate_biguint(
    z: &BigUint,
    required_s_r: &BigUint,
    complete_factors: Option<&[Uint]>,
) -> CandidateCheckOutcome {
    if z.is_zero() {
        return CandidateCheckOutcome::ProvenNonMatch;
    }
    if z.is_one() {
        return if required_s_r.is_one() {
            CandidateCheckOutcome::Match
        } else {
            CandidateCheckOutcome::ProvenNonMatch
        };
    }

    if let Some(factors) = complete_factors {
        let s_r = sigma_square_from_sorted_uint_factors_biguint(factors);
        return if &s_r == required_s_r {
            CandidateCheckOutcome::Match
        } else {
            CandidateCheckOutcome::ProvenNonMatch
        };
    }

    if let Some(z_uint) = biguint_to_uint(z) {
        match quick_factor_u256(z_uint) {
            FactorizationResult::Complete(factors) => {
                let s_r = sigma_square_from_sorted_uint_factors_biguint(&factors);
                if &s_r == required_s_r {
                    CandidateCheckOutcome::Match
                } else {
                    CandidateCheckOutcome::ProvenNonMatch
                }
            }
            FactorizationResult::Partial { remaining, .. } => CandidateCheckOutcome::Unresolved {
                z: z.to_string(),
                required_s_r: required_s_r.to_string(),
                reason: format!("partial_factorization:remaining={}", remaining),
            },
            FactorizationResult::Failure(u) => CandidateCheckOutcome::Unresolved {
                z: z.to_string(),
                required_s_r: required_s_r.to_string(),
                reason: format!("factorization_failure:cofactor={}", u),
            },
        }
    } else {
        CandidateCheckOutcome::Unresolved {
            z: z.to_string(),
            required_s_r: required_s_r.to_string(),
            reason: "z_exceeds_512_bits".to_string(),
        }
    }
}

/// Cold-path `BigUint` evaluation of a ray-casting candidate `(n_l, s_l, z)` when any intermediate
/// value (`n_r = z^2`, `total_n = n_l * n_r`, `2 * total_n + 1`, or `s_r`) overflows 512 bits.
pub fn evaluate_raycast_candidate_biguint(
    n_l: &BigUint,
    s_l: &BigUint,
    z: &BigUint,
) -> CandidateCheckOutcome {
    if s_l.is_zero() || z.is_zero() {
        return CandidateCheckOutcome::ProvenNonMatch;
    }

    let n_r = z * z;
    let total_n = n_l * &n_r;
    let two_n_plus_one = (&total_n << 1usize) + BigUint::one();

    if !(&two_n_plus_one % s_l).is_zero() {
        return CandidateCheckOutcome::ProvenNonMatch;
    }

    let required_s_r = two_n_plus_one / s_l;

    if required_s_r <= n_r {
        return CandidateCheckOutcome::ProvenNonMatch;
    }

    let three_n_r = &n_r * BigUint::from(3u32);
    if required_s_r > three_n_r {
        return CandidateCheckOutcome::ProvenNonMatch;
    }

    if !required_s_r.bit(0) {
        return CandidateCheckOutcome::ProvenNonMatch;
    }

    verify_candidate_biguint(z, &required_s_r, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::UintExt;

    #[test]
    fn test_uint_biguint_roundtrip() {
        let vals = [
            Uint::zero(),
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
}
