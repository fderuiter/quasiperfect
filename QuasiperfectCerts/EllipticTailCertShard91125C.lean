import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard91125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 91125`, Part C)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [65539, 98307)`
for `m₀ = 91125 = 3^6 * 5^3` (`D = σ(91125²) = 15,569,351,491`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_91125_chunk8_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 65539 12) = true := by
  decide

theorem ellipticTail_91125_chunk9_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 73731 12) = true := by
  decide

theorem ellipticTail_91125_chunk10_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 81923 12) = true := by
  decide

theorem ellipticTail_91125_chunk11_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 90115 12) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
