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

abbrev stripTwosAux := NumberTheory.PrimalityCert.stripTwosAux
abbrev stripTwos := NumberTheory.PrimalityCert.stripTwos
abbrev CompositenessKind := NumberTheory.PrimalityCert.CompositenessKind
abbrev CompositenessWitness := NumberTheory.PrimalityCert.CompositenessWitness
abbrev mrNoNeg1 := NumberTheory.PrimalityCert.mrNoNeg1
abbrev checkCompositenessWitness := NumberTheory.PrimalityCert.checkCompositenessWitness

end UALBF.Certificate
