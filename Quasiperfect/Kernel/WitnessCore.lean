import Quasiperfect.Kernel.Core
/-!
# UALBF Pure-Kernel Primality and Compositeness Witness Core

Pure Lean 4 `Init` (`Nat`/`Bool`) schemas and executable boolean checkers for:
1. Recursive Pocklington and Brillhart–Lehmer–Selfridge (BLS) primality certificates.
2. Arbitrary-precision divisor and Miller–Rabin compositeness witnesses.

This module has ZERO Mathlib imports so pure kernel `decide` remains fast,
deterministic, and auditable.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Init Compositeness Helpers -/

abbrev stripTwosAux := UALBF.Pure.PrimalityCert.stripTwosAux
abbrev stripTwos := UALBF.Pure.PrimalityCert.stripTwos
abbrev CompositenessKind := UALBF.Pure.PrimalityCert.CompositenessKind
abbrev CompositenessWitness := UALBF.Pure.PrimalityCert.CompositenessWitness
abbrev mrNoNeg1 := UALBF.Pure.PrimalityCert.mrNoNeg1
abbrev checkCompositenessWitness := UALBF.Pure.PrimalityCert.checkCompositenessWitness

end UALBF.Certificate
