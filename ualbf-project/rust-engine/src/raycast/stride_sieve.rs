use crate::types::{Int, IntExt, Uint};
use std::cell::RefCell;

pub(super) const STRIDE_SIEVE_THRESHOLD: usize = 32;

/// Precomputed per-prefix stride parameters for a single `(pe, pe1)` illegal valuation pair
/// where `pe > 0`, `pe1 > 0`, `pe1 <= u128::MAX`, `pe1 % pe == 0`, and `q = pe1 / pe >= 2`.
#[derive(Debug, Clone, Copy)]
pub(super) struct StrideSieveEntry {
    pe: u128,
    pe1: u128,
    q: u128,
    g: u128,
    stride: u128,
    inv: u128,
    s_mod_pe1: u128,
    delta_a: u128,
}

/// Precomputed per-prefix stride parameters for a simple prime divisibility check (`z % p == 0`)
/// along the progression `z(offset) = z_start + offset * step_z`.
#[derive(Debug, Clone, Copy)]
pub(super) struct PrimeStrideEntry {
    pub(super) p: u64,
    pub(super) g: u64,
    pub(super) stride: u64,
    pub(super) inv: u64,
}

#[inline]
pub(super) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
pub(super) fn mod_inverse_u64(a: u64, m: u64) -> Option<u64> {
    if m == 0 {
        return None;
    }
    if m == 1 {
        return Some(0);
    }
    let m128 = m as u128;
    let mut r = m;
    let mut new_r = a % m;
    let mut t = 0u64;
    let mut new_t = 1u64;

    while new_r != 0 {
        let q = r / new_r;
        let rem = r - q * new_r;
        r = new_r;
        new_r = rem;

        let qt = ((q as u128 * new_t as u128) % m128) as u64;
        let next_t = if t >= qt { t - qt } else { m - (qt - t) };
        t = new_t;
        new_t = next_t;
    }

    if r == 1 {
        Some(t)
    } else {
        None
    }
}

#[inline]
pub(super) fn int_mod_u64(val: Int, modulus: u64) -> u64 {
    if let Some(v) = val.try_as_u64() {
        return v % modulus;
    }
    if let Some(v) = val.try_as_u128() {
        return (v % (modulus as u128)) as u64;
    }
    let m_int = Int::from_u64(modulus);
    let rem = val % m_int;
    if rem < Int::zero() {
        (rem + m_int).as_u64()
    } else {
        rem.as_u64()
    }
}

#[inline]
pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
pub(super) fn add_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    debug_assert!(m > 0 && a < m && b < m);
    let m_minus_b = m - b;
    if a >= m_minus_b {
        a - m_minus_b
    } else {
        a + b
    }
}

#[inline]
pub(super) fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    debug_assert!(m > 0);
    let mut x = a % m;
    let mut y = b % m;
    if let Some(prod) = x.checked_mul(y) {
        return prod % m;
    }
    let mut res = 0u128;
    while y > 0 {
        if (y & 1) != 0 {
            res = add_mod_u128(res, x, m);
        }
        x = add_mod_u128(x, x, m);
        y >>= 1;
    }
    res
}

/// Pure-Rust modular inverse `a^{-1} mod m` using unsigned modular Extended Euclidean algorithm.
/// Safe across the full `u128` range without signed overflow or Lean FFI overhead.
#[inline]
pub(super) fn mod_inverse_u128(a: u128, m: u128) -> Option<u128> {
    if m == 0 {
        return None;
    }
    if m == 1 {
        return Some(0);
    }
    let mut r = m;
    let mut new_r = a % m;
    let mut t = 0u128;
    let mut new_t = 1u128;

    while new_r != 0 {
        let q = r / new_r;
        let rem = r - q * new_r;
        r = new_r;
        new_r = rem;

        let qt = mul_mod_u128(q, new_t, m);
        let next_t = if t >= qt { t - qt } else { m - (qt - t) };
        t = new_t;
        new_t = next_t;
    }

    if r == 1 {
        Some(t)
    } else {
        None
    }
}

#[inline]
pub(super) fn int_mod_u128(val: Int, modulus: u128) -> u128 {
    if let Some(v) = val.try_as_u128() {
        return v % modulus;
    }
    let m_int = Int::from_u128(modulus);
    let rem = val % m_int;
    if rem < Int::zero() {
        (rem + m_int).as_u128()
    } else {
        rem.as_u128()
    }
}

pub(super) fn prepare_stride_sieve(
    step_z: Int,
    illegal_z_valuations: &[(Int, Int)],
    entries: &mut Vec<StrideSieveEntry>,
    fallback: &mut Vec<(Int, Int)>,
) {
    entries.clear();
    fallback.clear();

    for &(pe_int, pe1_int) in illegal_z_valuations {
        if pe_int > Int::zero() && pe1_int > Int::zero() {
            if let (Some(pe), Some(pe1)) = (pe_int.try_as_u128(), pe1_int.try_as_u128()) {
                if pe1 % pe == 0 {
                    let q = pe1 / pe;
                    if q <= 1 {
                        // When pe1 == pe, rem = z % pe satisfies rem % pe == 0 iff rem == 0,
                        // so (rem % pe == 0 && rem != 0) is impossible.
                        continue;
                    }
                    let s_mod_pe1 = int_mod_u128(step_z, pe1);
                    let s_mod_pe = s_mod_pe1 % pe;
                    let g = gcd_u128(s_mod_pe, pe);
                    let stride = pe / g;
                    let inv = if stride == 1 {
                        0
                    } else {
                        mod_inverse_u128(s_mod_pe / g, stride)
                            .expect("s_mod_pe / g and pe / g are coprime by definition")
                    };
                    debug_assert_eq!(s_mod_pe1 % g, 0);
                    let delta_a = (s_mod_pe1 / g) % q;
                    entries.push(StrideSieveEntry {
                        pe,
                        pe1,
                        q,
                        g,
                        stride,
                        inv,
                        s_mod_pe1,
                        delta_a,
                    });
                    continue;
                }
            }
        }
        fallback.push((pe_int, pe1_int));
    }
}

pub(super) fn prepare_prime_stride_sieve(
    step_z: Int,
    primes: &[u64],
    entries: &mut Vec<PrimeStrideEntry>,
) {
    entries.clear();
    for &p in primes {
        if p == 0 {
            continue;
        }
        let step_mod_p = int_mod_u64(step_z, p);
        let g = gcd_u64(step_mod_p, p);
        let stride = p / g;
        let inv = if stride == 1 {
            0
        } else {
            mod_inverse_u64(step_mod_p / g, stride)
                .expect("step_mod_p / g and p / g are coprime by definition")
        };
        entries.push(PrimeStrideEntry { p, g, stride, inv });
    }
}

pub(super) fn prepare_prime_stride_sieve_le(
    step_z: Int,
    primes: &[u64],
    max_p: u64,
    entries: &mut Vec<PrimeStrideEntry>,
) {
    entries.clear();
    for &p in primes {
        if p > max_p {
            break;
        }
        if p == 0 {
            continue;
        }
        let step_mod_p = int_mod_u64(step_z, p);
        let g = gcd_u64(step_mod_p, p);
        let stride = p / g;
        let inv = if stride == 1 {
            0
        } else {
            mod_inverse_u64(step_mod_p / g, stride)
                .expect("step_mod_p / g and p / g are coprime by definition")
        };
        entries.push(PrimeStrideEntry { p, g, stride, inv });
    }
}

pub(super) fn sieve_chunk_with_strides(
    z_start: Int,
    chunk_size: usize,
    entries: &[StrideSieveEntry],
    rejected_bits: &mut Vec<u64>,
) {
    let num_words = chunk_size.div_ceil(64);
    rejected_bits.clear();
    rejected_bits.resize(num_words, 0u64);

    if chunk_size == 0 || entries.is_empty() {
        return;
    }

    let z_start_u64 = z_start.try_as_u64();
    let z_start_u128 = if z_start_u64.is_none() {
        z_start.try_as_u128()
    } else {
        None
    };
    let chunk_size_u128 = chunk_size as u128;

    for entry in entries {
        let z_mod_pe1 = if let Some(v64) = z_start_u64 {
            if entry.pe1 <= u64::MAX as u128 {
                (v64 % (entry.pe1 as u64)) as u128
            } else {
                (v64 as u128) % entry.pe1
            }
        } else if let Some(v128) = z_start_u128 {
            v128 % entry.pe1
        } else {
            int_mod_u128(z_start, entry.pe1)
        };
        let z_mod_pe = z_mod_pe1 % entry.pe;

        if entry.g > 1 && z_mod_pe % entry.g != 0 {
            continue;
        }

        let first_offset = if entry.stride == 1 {
            0u128
        } else {
            let rhs = if z_mod_pe == 0 {
                0u128
            } else {
                (entry.pe - z_mod_pe) / entry.g
            };
            mul_mod_u128(rhs, entry.inv, entry.stride)
        };

        if first_offset >= chunk_size_u128 {
            continue;
        }

        let rem0 = add_mod_u128(
            z_mod_pe1,
            mul_mod_u128(first_offset, entry.s_mod_pe1, entry.pe1),
            entry.pe1,
        );
        debug_assert_eq!(rem0 % entry.pe, 0);
        let mut a = (rem0 / entry.pe) % entry.q;

        let mut offset = first_offset as usize;
        if entry.stride >= chunk_size_u128 {
            if a != 0 {
                rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
            }
            continue;
        }

        let stride = entry.stride as usize;
        if entry.delta_a == 0 {
            if a == 0 {
                continue;
            }
            if stride == 1 {
                rejected_bits.fill(!0u64);
                break;
            }
            while offset < chunk_size {
                rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
                offset = match offset.checked_add(stride) {
                    Some(next) => next,
                    None => break,
                };
            }
        } else {
            let q_minus_delta = entry.q - entry.delta_a;
            let delta_a = entry.delta_a;
            while offset < chunk_size {
                if a != 0 {
                    rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
                }
                a = if a >= q_minus_delta {
                    a - q_minus_delta
                } else {
                    a + delta_a
                };
                offset = match offset.checked_add(stride) {
                    Some(next) => next,
                    None => break,
                };
            }
        }
    }
}

pub(super) fn sieve_chunk_with_primes(
    z_start: Int,
    chunk_size: usize,
    entries: &[PrimeStrideEntry],
    rejected_bits: &mut Vec<u64>,
) {
    let num_words = chunk_size.div_ceil(64);
    rejected_bits.clear();
    rejected_bits.resize(num_words, 0u64);

    if chunk_size == 0 || entries.is_empty() {
        return;
    }

    let z_start_u64 = z_start.try_as_u64();
    let z_start_u128 = if z_start_u64.is_none() {
        z_start.try_as_u128()
    } else {
        None
    };
    let chunk_size_u64 = chunk_size as u64;

    for entry in entries {
        let z_mod_p = if let Some(v64) = z_start_u64 {
            v64 % entry.p
        } else if let Some(v128) = z_start_u128 {
            (v128 % (entry.p as u128)) as u64
        } else {
            int_mod_u64(z_start, entry.p)
        };

        if entry.g > 1 && z_mod_p % entry.g != 0 {
            continue;
        }

        if entry.stride == 1 {
            rejected_bits.fill(!0u64);
            break;
        }

        let rhs = if z_mod_p == 0 {
            0u64
        } else {
            (entry.p - z_mod_p) / entry.g
        };
        let first_offset = ((rhs as u128 * entry.inv as u128) % (entry.stride as u128)) as u64;

        if first_offset >= chunk_size_u64 {
            continue;
        }

        let mut offset = first_offset as usize;
        if entry.stride >= chunk_size_u64 {
            rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
            continue;
        }

        let stride = entry.stride as usize;
        while offset < chunk_size {
            rejected_bits[offset >> 6] |= 1u64 << (offset & 63);
            offset = match offset.checked_add(stride) {
                Some(next) => next,
                None => break,
            };
        }
    }
}

#[inline]
pub(super) fn is_rejected_direct(z: Int, valuations: &[(Int, Int)]) -> bool {
    for &(pe, pe1) in valuations {
        let rem = z % pe1;
        if rem % pe == Int::zero() && rem != Int::zero() {
            return true;
        }
    }
    false
}

thread_local! {
    /// Thread-local buffer for candidates passing initial sieving to be factored, reused across search chunks.
    pub(super) static CANDIDATES_TO_FACTOR_POOL: RefCell<Vec<(Uint, Uint)>> = const { RefCell::new(Vec::new()) };
    /// Thread-local bitset marking offsets rejected by the strided valuation chunk sieve.
    pub(super) static REJECTED_BITSET_POOL: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// Thread-local bitset marking offsets skipped due to non-coprimality with `prefix.factors`.
    pub(super) static COPRIME_SKIP_BITSET_POOL: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// Thread-local bitset marking offsets rejected by `min_suffix_prime` small odd prime sieving.
    pub(super) static SUFFIX_REJECTED_BITSET_POOL: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for per-prefix precomputed u128 stride sieve entries.
    pub(super) static STRIDE_ENTRIES_POOL: RefCell<Vec<StrideSieveEntry>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for per-prefix precomputed prime stride entries for `prefix.factors`.
    pub(super) static COPRIME_PRIME_ENTRIES_POOL: RefCell<Vec<PrimeStrideEntry>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for per-prefix precomputed prime stride entries for `min_suffix_prime`.
    pub(super) static SUFFIX_PRIME_ENTRIES_POOL: RefCell<Vec<PrimeStrideEntry>> = const { RefCell::new(Vec::new()) };
    /// Thread-local buffer for valuation pairs falling back to exact 512-bit checks.
    pub(super) static FALLBACK_VALUATIONS_POOL: RefCell<Vec<(Int, Int)>> = const { RefCell::new(Vec::new()) };
}

/// Cache-resident sub-tile size (65,536 offsets = 1,024 u64 words = 8 KB per bitset;
/// 3 bitsets = 24 KB total per thread, fitting comfortably inside L1/L2 cache).
pub(crate) const RAYCAST_TILE_SIZE: usize = 65_536;

#[cfg(test)]
pub(crate) fn reset_thread_local_tile_bitsets() {
    REJECTED_BITSET_POOL.with(|c| *c.borrow_mut() = Vec::new());
    COPRIME_SKIP_BITSET_POOL.with(|c| *c.borrow_mut() = Vec::new());
    SUFFIX_REJECTED_BITSET_POOL.with(|c| *c.borrow_mut() = Vec::new());
}

#[cfg(test)]
pub(crate) fn thread_local_tile_bitset_bytes() -> usize {
    let b1 = REJECTED_BITSET_POOL.with(|c| c.borrow().capacity() * std::mem::size_of::<u64>());
    let b2 = COPRIME_SKIP_BITSET_POOL.with(|c| c.borrow().capacity() * std::mem::size_of::<u64>());
    let b3 =
        SUFFIX_REJECTED_BITSET_POOL.with(|c| c.borrow().capacity() * std::mem::size_of::<u64>());
    b1 + b2 + b3
}

/// Precomputes primes whose squares yield sigma ≡ 5 or 7 mod 8
/// Returns tuples `(p^e, p^{e+1})` for the sieve.
/// Since we test `v_p(z) == e`, it corresponds to `v_p(N_R) == 2e`.
/// Thus the tuples track `e` such that `\sigma(p^{2e}) \equiv 5 \text{ or } 7 \pmod 8`.
pub fn generate_illegal_z_valuations(limit: u64, max_e: u32) -> Vec<(Int, Int)> {
    use crate::obstruction::{Mod8Obstruction, Obstruction};
    let mut illegal = Vec::new();
    let mod8 = Mod8Obstruction;
    for p in 3..limit {
        let mut is_prime = true;
        let mut d = 2;
        while d * d <= p {
            if p % d == 0 {
                is_prime = false;
                break;
            }
            d += 1;
        }
        if !is_prime {
            continue;
        }

        let p_int = Int::from_u64(p);

        for e in 1..=max_e {
            if mod8.check_component(p, 2 * e) {
                illegal.push((p_int.pow(e), p_int.pow(e + 1)));
            }
        }
    }
    illegal
}
