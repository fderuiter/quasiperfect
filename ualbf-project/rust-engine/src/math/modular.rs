use crate::types::{Int, Uint};
use crate::types::{IntExt, UintExt};
use std::collections::HashMap;

/// Computes the product of `a` and `b` modulo `m` without overflowing `u128`.
pub fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    assert!(m > 0, "m must be greater than 0");
    if m == 1 || a == 0 || b == 0 {
        return 0;
    }
    let a_mod = if a >= m { a % m } else { a };
    let b_mod = if b >= m { b % m } else { b };
    if a_mod == 0 || b_mod == 0 {
        return 0;
    }
    if let Some(prod) = a_mod.checked_mul(b_mod) {
        return prod % m;
    }

    let a_256 = <bnum::types::U256 as bnum::cast::CastFrom<u128>>::cast_from(a_mod);
    let b_256 = <bnum::types::U256 as bnum::cast::CastFrom<u128>>::cast_from(b_mod);
    let m_256 = <bnum::types::U256 as bnum::cast::CastFrom<u128>>::cast_from(m);
    let res_256 = (a_256 * b_256) % m_256;
    <u128 as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(res_256)
}

/// Compute modular exponentiation: base^exp modulo m.
pub fn pow_mod_u128(mut base: u128, mut exp: u128, m: u128) -> u128 {
    assert!(m > 0, "m must be greater than 0");
    if m == 1 {
        return 0;
    }
    let mut res = 1u128;
    if base >= m {
        base %= m;
    }
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod_u128(res, base, m);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_mod_u128(base, base, m);
        }
    }
    res
}

pub fn mul_mod_u512(mut a: Uint, mut b: Uint, m: Uint) -> Uint {
    assert!(m > Uint::zero(), "m must be greater than 0");
    if m == Uint::one() || a == Uint::zero() || b == Uint::zero() {
        return Uint::zero();
    }

    // Fast path 1: Modulus fits within native u128
    if let Some(m_128) = m.try_as_u128() {
        let a_128 = a.try_as_u128().unwrap_or_else(|| (a % m).as_u128());
        let b_128 = b.try_as_u128().unwrap_or_else(|| (b % m).as_u128());
        return Uint::from_u128(mul_mod_u128(a_128, b_128, m_128));
    }

    // Fast path 2: Modulus fits within 256-bit U256
    let u256_max_as_512 =
        <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(bnum::types::U256::MAX);
    if m <= u256_max_as_512 {
        if a > u256_max_as_512 {
            a %= m;
        }
        if b > u256_max_as_512 {
            b %= m;
        }
        let mut a_256 = <bnum::types::U256 as bnum::cast::CastFrom<Uint>>::cast_from(a);
        let mut b_256 = <bnum::types::U256 as bnum::cast::CastFrom<Uint>>::cast_from(b);
        let m_256 = <bnum::types::U256 as bnum::cast::CastFrom<Uint>>::cast_from(m);
        if a_256 >= m_256 {
            a_256 %= m_256;
        }
        if b_256 >= m_256 {
            b_256 %= m_256;
        }
        if a_256 == bnum::types::U256::MIN || b_256 == bnum::types::U256::MIN {
            return Uint::zero();
        }
        if let Some(prod_256) = a_256.checked_mul(b_256) {
            let res_256 = prod_256 % m_256;
            return <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(res_256);
        }
        // Product exceeds 256 bits, but fits within Uint (U512) since a_256, b_256 < m_256 <= U256::MAX
        let a_512 = <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(a_256);
        let b_512 = <Uint as bnum::cast::CastFrom<bnum::types::U256>>::cast_from(b_256);
        return (a_512 * b_512) % m;
    }

    // Fallback: Modulus exceeds 256 bits
    if a >= m {
        a %= m;
    }
    if b >= m {
        b %= m;
    }
    if a == Uint::zero() || b == Uint::zero() {
        return Uint::zero();
    }
    if let Some(prod) = a.checked_mul(b) {
        return prod % m;
    }

    // Fallback: Product exceeds 512 bits
    let a_1024 = <bnum::types::U1024 as bnum::cast::CastFrom<Uint>>::cast_from(a);
    let b_1024 = <bnum::types::U1024 as bnum::cast::CastFrom<Uint>>::cast_from(b);
    let m_1024 = <bnum::types::U1024 as bnum::cast::CastFrom<Uint>>::cast_from(m);
    let res_1024 = (a_1024 * b_1024) % m_1024;
    <Uint as bnum::cast::CastFrom<bnum::types::U1024>>::cast_from(res_1024)
}

pub fn mul_mod_u256(a: Uint, b: Uint, m: Uint) -> Uint {
    mul_mod_u512(a, b, m)
}

pub fn add_mod_u256(a: Uint, b: Uint, m: Uint) -> Uint {
    assert!(m > Uint::zero(), "m must be greater than 0");
    let a = if a >= m { a % m } else { a };
    let b = if b >= m { b % m } else { b };
    if a >= m - b {
        a - (m - b)
    } else {
        debug_assert!(
            a.checked_add(b).is_some(),
            "Overflow detected in add_mod_u256"
        );
        a + b
    }
}

pub fn modpow_u256(mut base: Uint, mut exp: Uint, modulus: Uint) -> Uint {
    if modulus <= Uint::one() {
        return Uint::zero();
    }
    if let (Some(m_128), Some(e_128)) = (modulus.try_as_u128(), exp.try_as_u128()) {
        let base_128 = if let Some(b_128) = base.try_as_u128() {
            if b_128 >= m_128 {
                b_128 % m_128
            } else {
                b_128
            }
        } else {
            (base % modulus).as_u128()
        };
        return Uint::from_u128(pow_mod_u128(base_128, e_128, m_128));
    }
    if base >= modulus {
        base %= modulus;
    }
    let mut result = Uint::one();
    while exp > Uint::zero() {
        if exp & Uint::one() == Uint::one() {
            result = mul_mod_u256(result, base, modulus);
        }
        exp >>= 1;
        if exp > Uint::zero() {
            base = mul_mod_u256(base, base, modulus);
        }
    }
    result
}

#[inline]
pub(crate) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let temp = b;
        b = a % b;
        a = temp;
    }
    a
}

#[inline]
pub(crate) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        if (a | b) <= u64::MAX as u128 {
            return gcd_u64(a as u64, b as u64) as u128;
        }
        let temp = b;
        b = a % b;
        a = temp;
    }
    a
}

pub fn gcd_u256(mut a: Uint, mut b: Uint) -> Uint {
    if let (Some(a64), Some(b64)) = (a.try_as_u64(), b.try_as_u64()) {
        return Uint::from_u64(gcd_u64(a64, b64));
    }
    if let (Some(a128), Some(b128)) = (a.try_as_u128(), b.try_as_u128()) {
        return Uint::from_u128(gcd_u128(a128, b128));
    }
    while b != Uint::zero() {
        if let (Some(a128), Some(b128)) = (a.try_as_u128(), b.try_as_u128()) {
            return Uint::from_u128(gcd_u128(a128, b128));
        }
        let temp = b;
        b = a % b;
        a = temp;
    }
    a
}

pub fn mod_inverse_big(a: Int, m: Int) -> Option<Int> {
    if m <= Int::zero() {
        return None;
    }

    let a_neg = a < Int::zero();
    let a_abs = if a_neg { -a } else { a }.as_uint();

    crate::lean_ffi::compute_mod_inverse(&a_abs, a_neg, &m.as_uint()).map(|x| x.as_int())
}

pub fn mod_inverse_u512(a: Uint, m: Uint) -> Option<Uint> {
    if m <= Uint::one() {
        return None;
    }
    crate::lean_ffi::compute_mod_inverse(&a, false, &m)
}

pub fn mod_negate_big(val: Int, m: Int) -> Int {
    if m <= Int::zero() {
        return val;
    }
    let mut v = val % m;
    if v < Int::zero() {
        v += m;
    }
    if v == Int::zero() {
        Int::zero()
    } else {
        m - v
    }
}

pub fn solve_crt(residues: &[Int], moduli: &[Int]) -> Option<Int> {
    if residues.len() != moduli.len() || moduli.is_empty() {
        return None;
    }

    let mut total_mod = Uint::one();
    let mut overflowed_512 = false;
    for &m in moduli {
        if m <= Int::zero() {
            return None;
        }
        match total_mod.checked_mul(m.as_uint()) {
            Some(v) => total_mod = v,
            None => {
                overflowed_512 = true;
                break;
            }
        }
    }

    if overflowed_512 || Int::try_from(total_mod).is_err() {
        let (x_big, _) = crate::biguint_verify::solve_crt_biguint(residues, moduli)?;
        return crate::biguint_verify::biguint_to_int(&x_big);
    }

    let total_mod_int = Int::try_from(total_mod).ok()?;

    let mut x = Uint::zero();
    for (&r, &m) in residues.iter().zip(moduli.iter()) {
        let m_u = m.as_uint();
        let r_u = {
            let mut val = r % m;
            if val < Int::zero() {
                val += m;
            }
            val.as_uint()
        };
        let m_i = total_mod / m_u;
        let m_i_mod_m = m_i % m_u;

        let y_i = mod_inverse_u512(m_i_mod_m, m_u)?;

        let term1 = mul_mod_u512(r_u, y_i, total_mod);
        let term2 = mul_mod_u512(term1, m_i, total_mod);
        x = add_mod_u256(x, term2, total_mod);
    }

    let res_int = x.as_int();
    let mut normalized = res_int % total_mod_int;
    if normalized < Int::zero() {
        normalized += total_mod_int;
    }

    Some(normalized)
}

pub fn tonelli_shanks(n: Int, p: Int) -> Option<Int> {
    if p <= Int::zero() {
        return None;
    }
    let mut n_mod_p = n % p;
    if n_mod_p < Int::zero() {
        n_mod_p += p;
    }

    if n_mod_p == Int::zero() {
        return Some(Int::zero());
    }
    if p == Int::from_u128((2u32) as u128) {
        return Some(n_mod_p);
    }

    let p_u = p.as_uint();
    let n_u = n_mod_p.as_uint();
    let p_minus_one_u = p_u - Uint::one();
    let half_p_minus_one = p_minus_one_u >> 1;

    let mut q_u = p_minus_one_u;
    let mut s = 0u32;
    while q_u & Uint::one() == Uint::zero() {
        q_u >>= 1;
        s += 1;
    }

    if modpow_u256(n_u, half_p_minus_one, p_u) != Uint::one() {
        return None;
    }

    let mut z = Uint::from_u32(2);
    while modpow_u256(z, half_p_minus_one, p_u) != p_minus_one_u {
        z += Uint::one();
    }

    let mut m = s;
    let mut c = modpow_u256(z, q_u, p_u).as_int();
    let mut t = modpow_u256(n_u, q_u, p_u).as_int();
    let mut r = modpow_u256(n_u, (q_u + Uint::one()) >> 1, p_u).as_int();

    loop {
        if t == Int::zero() {
            return Some(Int::zero());
        }
        if t == Int::one() {
            return Some(r.as_int());
        }

        let mut t2i = t;
        let mut i = 0u32;
        while i < m {
            if t2i == Int::one() {
                break;
            }
            t2i = mul_mod_u256(t2i.as_uint(), t2i.as_uint(), p.as_uint()).as_int();
            i += 1;
        }

        if i == m {
            return None;
        }

        let mut b = c;
        for _ in 0..(m - i - 1) {
            b = mul_mod_u256(b.as_uint(), b.as_uint(), p.as_uint()).as_int();
        }

        m = i;
        c = mul_mod_u256(b.as_uint(), b.as_uint(), p.as_uint()).as_int();
        t = mul_mod_u256(t.as_uint(), c.as_uint(), p.as_uint()).as_int();
        r = mul_mod_u256(r.as_uint(), b.as_uint(), p.as_uint()).as_int();
    }
}

pub fn hensels_lift(root: Int, n: Int, p: Int, k: u32) -> Option<Int> {
    let mut current_r = root;
    let mut current_mod = p;

    for _ in 1..k {
        current_mod *= p;

        let r_sqr = mul_mod_u256(
            current_r.as_uint(),
            current_r.as_uint(),
            current_mod.as_uint(),
        )
        .as_int();
        let mut diff = (r_sqr.as_int() - n + current_mod) % current_mod;
        if diff < Int::zero() {
            diff += current_mod;
        }

        let two_r = (Int::from_u128((2u32) as u128) * current_r) % current_mod;

        {
            let inv_two_r = mod_inverse_big(two_r, current_mod)?;
            let adjustment =
                mul_mod_u256(diff.as_uint(), inv_two_r.as_uint(), current_mod.as_uint()).as_int();
            current_r = (current_r - adjustment) % current_mod;
            if current_r < Int::zero() {
                current_r += current_mod;
            }
        }
    }
    Some(current_r)
}

struct CrtCache {
    total_mod: Uint,
    weights: Vec<Uint>,
}

fn precompute_crt_cache(moduli: &[Int]) -> Option<CrtCache> {
    if moduli.is_empty() {
        return None;
    }

    let mut total_mod = Uint::one();
    for &m in moduli {
        if m <= Int::zero() {
            return None;
        }
        total_mod = total_mod.checked_mul(m.as_uint())?;
    }

    let _ = Int::try_from(total_mod).ok()?;

    let mut weights = Vec::with_capacity(moduli.len());
    for &m in moduli {
        let m_u = m.as_uint();
        let m_i = total_mod / m_u;
        let m_i_mod_m = m_i % m_u;
        let y_i = mod_inverse_u512(m_i_mod_m, m_u)?;
        weights.push(mul_mod_u512(y_i, m_i, total_mod));
    }

    Some(CrtCache { total_mod, weights })
}

fn combine_cached_crt(
    prime_roots: &[Vec<Int>],
    moduli: &[Int],
    indices: &[usize],
    cache: &CrtCache,
) -> Int {
    let mut x = Uint::zero();
    for (i, &idx) in indices.iter().enumerate() {
        let r = prime_roots[i][idx];
        let m = moduli[i];
        let val = if r >= Int::zero() && r < m {
            r
        } else {
            let mut v = r % m;
            if v < Int::zero() {
                v += m;
            }
            v
        };
        let term = mul_mod_u512(val.as_uint(), cache.weights[i], cache.total_mod);
        x = add_mod_u256(x, term, cache.total_mod);
    }

    debug_assert!(x < cache.total_mod);
    x.as_int()
}

pub struct RootIterator {
    prime_roots: Vec<Vec<Int>>,
    moduli: Vec<Int>,
    indices: Vec<usize>,
    crt_cache: Option<CrtCache>,
    done: bool,
    pub math_interruption: bool,
}

impl RootIterator {
    fn advance_indices(&mut self) {
        let mut carry = true;
        for i in 0..self.prime_roots.len() {
            if carry {
                self.indices[i] += 1;
                if self.indices[i] >= self.prime_roots[i].len() {
                    self.indices[i] = 0;
                } else {
                    carry = false;
                }
            }
        }
        if carry {
            self.done = true;
        }
    }

    /// Yield the next CRT root as an arbitrary-precision `BigUint`.
    /// Sets `self.math_interruption = true` and stops if CRT solving fails (fail-closed).
    #[allow(dead_code)]
    pub fn next_big(&mut self) -> Option<num_bigint::BigUint> {
        if self.done || self.prime_roots.is_empty() {
            return None;
        }

        if let Some(ref cache) = self.crt_cache {
            let combined_root =
                combine_cached_crt(&self.prime_roots, &self.moduli, &self.indices, cache);
            self.advance_indices();
            return Some(crate::biguint_verify::uint_to_biguint(
                combined_root.as_uint(),
            ));
        }

        let current_residues: Vec<Int> = self
            .indices
            .iter()
            .enumerate()
            .map(|(i, &idx)| self.prime_roots[i][idx])
            .collect();

        let root_opt = crate::biguint_verify::solve_crt_biguint(&current_residues, &self.moduli)
            .map(|(x_big, _)| x_big);

        self.advance_indices();

        match root_opt {
            Some(combined_root) => Some(combined_root),
            None => {
                self.math_interruption = true;
                self.done = true;
                None
            }
        }
    }
}

impl Iterator for RootIterator {
    type Item = Int;

    fn next(&mut self) -> Option<Self::Item> {
        if self.done || self.prime_roots.is_empty() {
            return None;
        }

        if let Some(ref cache) = self.crt_cache {
            let combined_root =
                combine_cached_crt(&self.prime_roots, &self.moduli, &self.indices, cache);
            self.advance_indices();
            return Some(combined_root);
        }

        loop {
            let current_residues: Vec<Int> = self
                .indices
                .iter()
                .enumerate()
                .map(|(i, &idx)| self.prime_roots[i][idx])
                .collect();

            self.advance_indices();

            // Cold-path BigUint CRT check: distinguish valid roots > Int::MAX (which exceed any
            // 512-bit raycast z_max < 2^256 and therefore contribute zero in-range candidates)
            // from genuine CRT failures (which must fail closed via math_interruption).
            match crate::biguint_verify::solve_crt_biguint(&current_residues, &self.moduli) {
                Some((x_big, _)) => {
                    if let Some(x_int) = crate::biguint_verify::biguint_to_int(&x_big) {
                        return Some(x_int);
                    }
                    // Valid root strictly greater than Int::MAX (> 2^511 - 1 > z_max);
                    // mathematically guaranteed to yield no in-range candidates.
                    if self.done {
                        return None;
                    }
                }
                None => {
                    self.math_interruption = true;
                    self.done = true;
                    return None;
                }
            }
        }
    }
}

pub fn solve_mod_2_k(n: Int, k: u32) -> Vec<Int> {
    assert!(k < 256, "k must be < 256 for solve_mod_2_k");
    let mask = (Uint::one() << k) - Uint::one();
    let n_u256 = n.as_uint() & mask;

    if k == 1 {
        return vec![(n_u256 % Uint::from_u128((2u32) as u128)).as_int()];
    }
    if k == 2 {
        if n_u256 % Uint::from_u128((4u32) as u128) == Uint::one() {
            return vec![Int::one(), Int::from_u128((3u32) as u128)];
        } else if n_u256 % Uint::from_u128((4u32) as u128) == Uint::zero() {
            return vec![Int::zero(), Int::from_u128((2u32) as u128)];
        } else {
            return vec![];
        }
    }

    if n_u256 % Uint::from_u128((8u32) as u128) != Uint::one() {
        if n_u256 % Uint::from_u128((2u32) as u128) == Uint::zero() && k <= 12 {
            let mut roots = vec![];
            let mod_k = Uint::one() << k;
            let mut i = Uint::zero();
            while i < mod_k {
                if mul_mod_u256(i, i, mod_k) == n_u256 {
                    roots.push(i.as_int());
                }
                i += Uint::one();
            }
            return roots;
        }
        return vec![];
    }

    let mut r = Uint::one();
    for m in 4..=k {
        let mod_m = Uint::one() << m;
        let r_sqr = mul_mod_u256(r, r, mod_m);
        let n_mod_m = n_u256 & ((Uint::one() << m) - Uint::one());
        if r_sqr != n_mod_m {
            r += Uint::one() << (m - 2);
        }
    }

    let mod_k = Uint::one() << k;
    let mut roots = vec![
        r.as_int(),
        (mod_k - r).as_int(),
        ((r + (Uint::one() << (k - 1))) % mod_k).as_int(),
        ((mod_k - ((r + (Uint::one() << (k - 1))) % mod_k)) % mod_k).as_int(),
    ];
    roots.sort_unstable();
    roots.dedup();
    roots
}

pub fn composite_tonelli_shanks(n: Int, m_factors: &[Uint]) -> RootIterator {
    let mut prime_counts: HashMap<Int, u32> = HashMap::new();
    for &f in m_factors {
        *prime_counts.entry(f.as_int()).or_insert(0) += 1;
    }

    let mut moduli = Vec::new();
    let mut prime_roots = Vec::new();

    for (p, k) in prime_counts {
        let p_pow_k = p.pow(k);

        if p == Int::from_u128((2u32) as u128) {
            let p_roots = solve_mod_2_k(n, k);
            if p_roots.is_empty() {
                return RootIterator {
                    prime_roots: vec![],
                    moduli: vec![],
                    indices: vec![],
                    crt_cache: None,
                    done: true,
                    math_interruption: true,
                };
            }
            prime_roots.push(p_roots);
            moduli.push(p_pow_k);
            continue;
        }

        let mut p_roots = Vec::new();
        if let Some(r) = tonelli_shanks(n, p) {
            if let Some(r_lifted) = hensels_lift(r, n, p, k) {
                p_roots.push(r_lifted);

                let mut neg_r = p_pow_k - r_lifted;
                neg_r %= p_pow_k;
                if neg_r != r_lifted {
                    p_roots.push(neg_r);
                }
            } else {
                return RootIterator {
                    prime_roots: vec![],
                    moduli: vec![],
                    indices: vec![],
                    crt_cache: None,
                    done: true,
                    math_interruption: true,
                };
            }
        } else {
            return RootIterator {
                prime_roots: vec![],
                moduli: vec![],
                indices: vec![],
                crt_cache: None,
                done: true,
                math_interruption: false,
            };
        }

        prime_roots.push(p_roots);
        moduli.push(p_pow_k);
    }

    let indices = vec![0; prime_roots.len()];
    let done = prime_roots.is_empty();
    let crt_cache = if done {
        None
    } else {
        precompute_crt_cache(&moduli)
    };

    RootIterator {
        prime_roots,
        moduli,
        indices,
        crt_cache,
        done,
        math_interruption: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_root_iterator_non_coprime_moduli_sets_math_interruption() {
        let mut iter = RootIterator {
            prime_roots: vec![vec![Int::from_u32(1)], vec![Int::from_u32(2)]],
            moduli: vec![Int::from_u32(6), Int::from_u32(10)],
            indices: vec![0, 0],
            crt_cache: None,
            done: false,
            math_interruption: false,
        };
        assert_eq!(iter.next(), None);
        assert!(
            iter.math_interruption,
            "Non-coprime CRT failure must set math_interruption = true (fail-closed)"
        );

        let mut iter_big = RootIterator {
            prime_roots: vec![vec![Int::from_u32(1)], vec![Int::from_u32(2)]],
            moduli: vec![Int::from_u32(6), Int::from_u32(10)],
            indices: vec![0, 0],
            crt_cache: None,
            done: false,
            math_interruption: false,
        };
        assert_eq!(iter_big.next_big(), None);
        assert!(iter_big.math_interruption);
    }

    #[test]
    fn test_root_iterator_over_512_bit_product_uses_biguint_fallback() {
        // Two coprime odd moduli whose product exceeds 512 bits:
        // m1 = 2^300 + 1, m2 = 2^300 + 3 (gcd(m1, m2) = gcd(m1, 2) = 1).
        let m1_u = (Uint::one() << 300u32) + Uint::from_u32(1);
        let m2_u = (Uint::one() << 300u32) + Uint::from_u32(3);
        let m1 = m1_u.as_int();
        let m2 = m2_u.as_int();

        // Small root x = 7 fits in Int, even though m1 * m2 > 2^600 > 2^512.
        let r = solve_crt(&[Int::from_u32(7), Int::from_u32(7)], &[m1, m2])
            .expect("solve_crt must fall back to BigUint when product exceeds 512 bits");
        assert_eq!(r, Int::from_u32(7));

        // Root x > Int::MAX: x ≡ 1 (mod m1), x ≡ 0 (mod m2).
        // next_big() returns the exact BigUint root without math_interruption.
        let mut iter_big = RootIterator {
            prime_roots: vec![vec![Int::from_u32(1)], vec![Int::from_u32(0)]],
            moduli: vec![m1, m2],
            indices: vec![0, 0],
            crt_cache: None,
            done: false,
            math_interruption: false,
        };
        let x_big = iter_big
            .next_big()
            .expect("next_big must return exact >512-bit CRT root");
        assert!(!iter_big.math_interruption);
        let m1_big = crate::biguint_verify::uint_to_biguint(m1_u);
        let m2_big = crate::biguint_verify::uint_to_biguint(m2_u);
        assert_eq!(&x_big % &m1_big, num_bigint::BigUint::from(1u32));
        assert_eq!(&x_big % &m2_big, num_bigint::BigUint::from(0u32));

        // On Int Iterator::next(), a valid root > Int::MAX is skipped cleanly with no math_interruption.
        let mut iter_int = RootIterator {
            prime_roots: vec![vec![Int::from_u32(1)], vec![Int::from_u32(0)]],
            moduli: vec![m1, m2],
            indices: vec![0, 0],
            crt_cache: None,
            done: false,
            math_interruption: false,
        };
        assert_eq!(iter_int.next(), None);
        assert!(!iter_int.math_interruption);
    }
}
