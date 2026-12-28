import Quasiperfect.Kernel.EllipticTailCore

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 7497`)

Zero-Mathlib pure-kernel `decide` certificates closing the entire one-prime and
two-prime infinite tails for `m₀ = 7497 = 3² * 7² * 17` (`D = σ(7497²) = 104,048,747`).
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert

/-- FactorCert for `m₀ = 7497 = 3² * 7² * 17`. -/
def factorCert7497 : FactorCert :=
  { n := 7497, factors := [(3, 2), (7, 2), (17, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 7, .smallPrime 17] }

theorem ellipticTail_7497_chunk0_ok :
    checkEllipticTailCert (.onePrimeRange 7497 104048747 factorCert7497 3 12) = true := by
  decide

theorem ellipticTail_7497_chunk1_ok :
    checkEllipticTailCert (.onePrimeRange 7497 104048747 factorCert7497 8195 12) = true := by
  decide

/-- Full two-prime infinite-tail certificate for `m₀ = 7497` (`p ∈ [3, 35)`, `qDepth = 5`). -/
def certTwoPrimeFull7497 : EllipticTailCert :=
  .twoPrimeFull 7497 104048747 factorCert7497 4 5

theorem ellipticTail_7497_twoPrime_ok :
    checkEllipticTailCert certTwoPrimeFull7497 = true := by
  decide

end UALBF.Certificate.EllipticTailCert
