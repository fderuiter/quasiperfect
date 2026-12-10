use crate::types::{PrimePower, Uint};

use super::LazyFactorError;

fn validate_unresolved_cofactor(
    cofactor: Uint,
    extra: &mut Vec<Uint>,
) -> Result<(), LazyFactorError> {
    // Verify cofactor primality
    if !crate::math_utils::verified_is_prime(cofactor) {
        return Err(LazyFactorError::FactorizationIncomplete);
    }
    // Validate modulo-8 congruence
    use crate::residue::IsValidMod8;
    if !cofactor.is_valid_mod_8() {
        return Err(LazyFactorError::Mod8Obstruction);
    }
    // Integrate prime cofactor
    extra.push(cofactor);
    Ok(())
}

/// Resolve and cache extra prime factors required by a PrimePower's rho remainders.
///
/// Computes and returns a sorted list of extra prime `Uint` factors for every remainder listed in
/// `comp.needs_rho`. Results are cached in `cache_slot` so subsequent calls return the same
/// computed value.
///
/// # Returns
///
/// - `Ok(Vec<Uint>)` with the sorted extra prime factors when factorization succeeds and all
///   factors satisfy the modulo-8 admissibility condition.
/// - `Err(LazyFactorError::Mod8Obstruction)` if any discovered prime factor is `5` or `7`
///   modulo `8`.
/// - `Err(LazyFactorError::FactorizationIncomplete)` if an unresolved cofactor from a partial or
///   failed factorization is not proven prime.
///
/// # Examples
///
/// ```no_run
/// // Example (illustrative): a PrimePower with no rho needs returns an empty vector.
/// let comp = PrimePower { needs_rho: Vec::new(), /* other fields omitted */ };
/// let slot: std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>> = std::sync::OnceLock::new();
/// let extra = resolve_lazy_factors(&comp, &slot).unwrap();
/// assert!(extra.is_empty());
/// ```
pub fn resolve_lazy_factors<'a>(
    comp: &PrimePower,
    cache_slot: &'a std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>>,
) -> Result<&'a [Uint], LazyFactorError> {
    match cache_slot.get_or_init(|| {
        if comp.needs_rho.is_empty() {
            return Ok(Vec::new());
        }
        let mut extra = Vec::new();
        for &rem in &comp.needs_rho {
            let fact_res = crate::math_utils::rho_factor_u256(rem);

            // Validate known prime factors
            let factors = fact_res.factors();
            for &q in factors {
                use crate::residue::IsValidMod8;
                if !q.is_valid_mod_8() {
                    return Err(LazyFactorError::Mod8Obstruction);
                }
            }
            extra.extend_from_slice(factors);

            // Handle unresolved cofactors for incomplete factorizations
            match fact_res {
                crate::math_utils::FactorizationResult::Complete(_) => {
                    // All factors were found and validated above.
                }
                crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
                    validate_unresolved_cofactor(remaining, &mut extra)?;
                }
                crate::math_utils::FactorizationResult::Failure(u) => {
                    validate_unresolved_cofactor(u, &mut extra)?;
                }
            }
        }
        extra.sort_unstable();
        Ok(extra)
    }) {
        Ok(factors) => Ok(factors.as_slice()),
        Err(err) => Err(*err),
    }
}
