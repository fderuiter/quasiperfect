import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard91125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 91125`, Part B)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [32771, 65539)`
for `m₀ = 91125 = 3^6 * 5^3` (`D = σ(91125²) = 15,569,351,491`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_91125_chunk4_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 32771 12) = true := by
  decide

theorem ellipticTail_91125_chunk5_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 40963 12) = true := by
  decide

theorem ellipticTail_91125_chunk6_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 49155 12) = true := by
  decide

theorem ellipticTail_91125_chunk7_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 57347 12) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
