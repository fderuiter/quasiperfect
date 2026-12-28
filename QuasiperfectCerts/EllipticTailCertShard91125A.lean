import Quasiperfect.Kernel.EllipticTailCore

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 91125`, Part A)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [3, 32771)`
for `m₀ = 91125 = 3^6 * 5^3` (`D = σ(91125²) = 15,569,351,491`).
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert

/-- FactorCert for `m₀ = 91125 = 3^6 * 5^3`. -/
def factorCert91125 : FactorCert :=
  { n := 91125, factors := [(3, 6), (5, 3)],
    primeCerts := [.smallPrime 3, .smallPrime 5] }

theorem ellipticTail_91125_chunk0_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 3 12) = true := by
  decide

theorem ellipticTail_91125_chunk1_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 8195 12) = true := by
  decide

theorem ellipticTail_91125_chunk2_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 16387 12) = true := by
  decide

theorem ellipticTail_91125_chunk3_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 24579 12) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
