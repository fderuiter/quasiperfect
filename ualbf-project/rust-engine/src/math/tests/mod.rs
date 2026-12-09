use super::*;
use crate::types::{Int, Uint};
use crate::types::{IntExt, UintExt};
use proptest::prelude::*;
use std::collections::HashMap;

pub(super) fn uint_to_biguint(val: Uint) -> num_bigint::BigUint {
    num_bigint::BigUint::from_bytes_le(&val.to_le_bytes())
}

pub(super) fn biguint_to_uint(val: &num_bigint::BigUint) -> Uint {
    let bytes = val.to_bytes_le();
    assert!(bytes.len() <= 64, "BigUint exceeds 512 bits");
    let mut buf = [0u8; 64];
    buf[..bytes.len()].copy_from_slice(&bytes);
    Uint::from_le_bytes(buf)
}

pub(super) fn reference_mul_mod_u512(a: Uint, b: Uint, m: Uint) -> Uint {
    let a_big = uint_to_biguint(a);
    let b_big = uint_to_biguint(b);
    let m_big = uint_to_biguint(m);
    biguint_to_uint(&((a_big * b_big) % m_big))
}

pub(super) fn limbs_to_uint(limbs: [u64; 8], active_limbs: usize) -> Uint {
    let mut bytes = [0u8; 64];
    for (i, &limb) in limbs.iter().take(active_limbs).enumerate() {
        bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
    }
    Uint::from_le_bytes(bytes)
}

pub(super) fn reference_gcd_biguint(
    mut a: num_bigint::BigUint,
    mut b: num_bigint::BigUint,
) -> num_bigint::BigUint {
    use num_traits::Zero;
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

mod crt_and_tonelli;
mod modular_arithmetic;
mod primality_and_factorization;
mod proptests;
