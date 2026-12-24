import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 19125`)

Zero-Mathlib sharded pure-kernel `decide` certificates covering all odd `p ∈ [3, 32771)`
for `m₀ = 19125 = 3² * 5³ * 17` (`D = σ(19125²) = 725,518,057`, `√D ≈ 26,936`)
via `LeafPlugin.ellipticTail (.onePrimeRange ...)`.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert
open UALBF.Kernel

/-- FactorCert for `m₀ = 19125 = 3² * 5³ * 17`. -/
def factorCert19125 : FactorCert :=
  { n := 19125, factors := [(3, 2), (5, 3), (17, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17] }

theorem ellipticTail_19125_chunk0_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 19125 725518057 factorCert19125 3 12)) = true := by
  decide

theorem ellipticTail_19125_chunk1_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 19125 725518057 factorCert19125 8195 12)) = true := by
  decide

theorem ellipticTail_19125_chunk2_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 19125 725518057 factorCert19125 16387 12)) = true := by
  decide

theorem ellipticTail_19125_chunk3_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 19125 725518057 factorCert19125 24579 12)) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
