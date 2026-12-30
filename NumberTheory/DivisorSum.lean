import NumberTheory.DivisorSum.Basic
import NumberTheory.DivisorSum.PrimeFactors
import NumberTheory.DivisorSum.PrimePower

/-!
# Canonical Layer 1 Divisor-Sum API — Re-Export Module

Re-exports the modularized pure divisor-sum, prime-power, prime-factor ordering,
and multiplicity library in `NumberTheory/DivisorSum/` (namespace `UALBF.Pure.DivisorSum`):
- `NumberTheory.DivisorSum.Basic`: `sigma` multiplicativity, lower bounds,
  geometric identities, prime-power divisibility, and `gcd_sigma_prime_pow_eq`.
- `NumberTheory.DivisorSum.PrimePower`: `r`-adic valuation cap, strict monotonicity,
  smoothness factorization, mod-8/mod-3 congruences, and rational abundancy bounds.
- `NumberTheory.DivisorSum.PrimeFactors`: `prodPow`/`prodSigma` split helpers,
  `largestPrimeFactor`..`fourthLargestPrimeFactor`, `cofactor_decomp_largestPrimeFactor`,
  `bigOmega_prod`, `one_le_bigOmega_of_two_le`, and `card_divisors_eq_prod_primeFactors`.
-/
