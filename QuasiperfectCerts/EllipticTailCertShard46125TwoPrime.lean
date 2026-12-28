import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard46125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Two-Prime Shard (`m₀ = 46125`)

Zero-Mathlib pure-kernel `decide` certificate closing the entire two-prime infinite tail
for `m₀ = 46125 = 3² * 5³ * 41` (`D = σ(46125²) = 4,071,881,473`).
-/

namespace UALBF.Certificate.EllipticTailCert

/-- Full two-prime infinite-tail certificate for `m₀ = 46125` (`p ∈ [3, 67)`, `qDepth = 6`). -/
def certTwoPrimeFull46125 : EllipticTailCert :=
  .twoPrimeFull 46125 4071881473 factorCert46125 5 6

theorem ellipticTail_46125_twoPrime_ok :
    checkEllipticTailCert certTwoPrimeFull46125 = true := by
  decide

end UALBF.Certificate.EllipticTailCert
