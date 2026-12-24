import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 1125`)

Zero-Mathlib pure-kernel `decide` certificate closing the entire one-prime infinite tail
`N = 1125² * p^(2a)` (`3^4 * 5^6 * p^(2a)`, `D = σ(1125²) = 2,363,251`, `√D ≈ 1,538`)
via `LeafPlugin.ellipticTail (.onePrimeFull ...)`.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert
open UALBF.Kernel

/-- FactorCert for `m₀ = 1125 = 3² * 5³`. -/
def factorCert1125 : FactorCert :=
  { n := 1125, factors := [(3, 2), (5, 3)],
    primeCerts := [.smallPrime 3, .smallPrime 5] }

/-- Full one-prime infinite-tail certificate for `m₀ = 1125` (`[3, 2051)`). -/
def certOnePrimeFull1125 : EllipticTailCert :=
  .onePrimeFull 1125 2363251 factorCert1125 10

theorem ellipticTail_1125_full_ok :
    checkStandaloneLeafPlugin (.ellipticTail certOnePrimeFull1125) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
