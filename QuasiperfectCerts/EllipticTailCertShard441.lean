import Quasiperfect.Kernel.EllipticTailCore

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 441`)

Zero-Mathlib pure-kernel `decide` certificates closing the entire one-prime and
two-prime infinite tails for `m₀ = 441 = 3² * 7²` (`D = σ(441²) = 338,921`).
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert

/-- FactorCert for `m₀ = 441 = 3² * 7²`. -/
def factorCert441 : FactorCert :=
  { n := 441, factors := [(3, 2), (7, 2)],
    primeCerts := [.smallPrime 3, .smallPrime 7] }

/-- Full one-prime infinite-tail certificate for `m₀ = 441` (`[3, 1027)`). -/
def certOnePrimeFull441 : EllipticTailCert :=
  .onePrimeFull 441 338921 factorCert441 9

theorem ellipticTail_441_onePrime_ok :
    checkEllipticTailCert certOnePrimeFull441 = true := by
  decide

/-- Full two-prime infinite-tail certificate for `m₀ = 441` (`p ∈ [3, 19)`, `qDepth = 4`). -/
def certTwoPrimeFull441 : EllipticTailCert :=
  .twoPrimeFull 441 338921 factorCert441 3 4

theorem ellipticTail_441_twoPrime_ok :
    checkEllipticTailCert certTwoPrimeFull441 = true := by
  decide

end UALBF.Certificate.EllipticTailCert
