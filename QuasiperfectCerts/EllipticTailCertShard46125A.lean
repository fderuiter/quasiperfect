import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard A (`m₀ = 46125`, `[3, 32771)`)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [3, 32771)`
for `m₀ = 46125 = 3² * 5³ * 41` (`D = σ(46125²) = 4,071,881,473`, `√D ≈ 63,812`)
via `LeafPlugin.ellipticTail (.onePrimeRange ...)`.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert
open UALBF.Kernel

/-- FactorCert for `m₀ = 46125 = 3² * 5³ * 41`. -/
def factorCert46125 : FactorCert :=
  { n := 46125, factors := [(3, 2), (5, 3), (41, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 41] }

theorem ellipticTail_46125_chunk0_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 46125 4071881473 factorCert46125 3 12)) = true := by
  decide

theorem ellipticTail_46125_chunk1_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 46125 4071881473 factorCert46125 8195 12)) = true := by
  decide

theorem ellipticTail_46125_chunk2_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 46125 4071881473 factorCert46125 16387 12)) = true := by
  decide

theorem ellipticTail_46125_chunk3_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange 46125 4071881473 factorCert46125 24579 12)) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
