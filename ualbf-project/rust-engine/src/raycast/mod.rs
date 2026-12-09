use crate::types::Uint;

pub mod exact;
pub mod stride_sieve;

pub use exact::*;
pub use stride_sieve::*;

#[cfg(test)]
mod tests;

/// Compute the integer square root of an unsigned `Uint`.
///
/// Returns the greatest integer `r` such that `r * r <= n`. If `n` is zero, returns `Uint::zero()`.
///
/// # Examples
///
/// ```
/// let zero = Uint::zero();
/// assert_eq!(isqrt_uint(zero), Uint::zero());
/// assert_eq!(isqrt_uint(Uint::from_u32(16)), Uint::from_u32(4));
/// // floor(sqrt(15)) == 3
/// assert_eq!(isqrt_uint(Uint::from_u32(15)), Uint::from_u32(3));
/// ```
#[inline]
pub(crate) fn isqrt_uint(n: Uint) -> Uint {
    n.isqrt()
}
