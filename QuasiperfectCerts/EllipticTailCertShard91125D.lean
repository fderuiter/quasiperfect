import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard91125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard (`m₀ = 91125`, Part D)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [98307, 131075)`
for `m₀ = 91125 = 3^6 * 5^3` (`D = σ(91125²) = 15,569,351,491`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_91125_chunk12_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 98307 12) = true := by
  decide

theorem ellipticTail_91125_chunk13_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 106499 12) = true := by
  decide

theorem ellipticTail_91125_chunk14_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 114691 12) = true := by
  decide

theorem ellipticTail_91125_chunk15_ok :
    checkEllipticTailCert (.onePrimeRange 91125 15569351491 factorCert91125 122883 12) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
