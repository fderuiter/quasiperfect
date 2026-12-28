import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard91125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Two-Prime Shard (`m₀ = 91125`)

Zero-Mathlib pure-kernel `decide` certificate closing the entire two-prime infinite tail
for `m₀ = 91125 = 3^6 * 5^3` (`D = σ(91125²) = 15,569,351,491`).
-/

namespace UALBF.Certificate.EllipticTailCert

/-- Full two-prime infinite-tail certificate for `m₀ = 91125` (`p ∈ [3, 35)`, `qDepth = 7`). -/
def certTwoPrimeFull91125 : EllipticTailCert :=
  .twoPrimeFull 91125 15569351491 factorCert91125 4 7

theorem ellipticTail_91125_twoPrime_ok :
    checkEllipticTailCert certTwoPrimeFull91125 = true := by
  decide

end UALBF.Certificate.EllipticTailCert
