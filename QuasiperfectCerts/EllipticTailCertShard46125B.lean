import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard46125A

/-!
# Layer 3 Pure-Kernel Elliptic Tail Certificate Shard B (`m₀ = 46125`, `[32771, 65539)`)

Zero-Mathlib sharded pure-kernel `decide` certificates covering odd `p ∈ [32771, 65539)`
for `m₀ = 46125 = 3² * 5³ * 41` (`D = σ(46125²) = 4,071,881,473`, `√D ≈ 63,812`)
via `EllipticTailCert.onePrimeRange`.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.PrimalityCert

theorem ellipticTail_46125_chunk4_ok :
    checkEllipticTailCert (.onePrimeRange 46125 4071881473 factorCert46125 32771 12) = true := by
  decide

theorem ellipticTail_46125_chunk5_ok :
    checkEllipticTailCert (.onePrimeRange 46125 4071881473 factorCert46125 40963 12) = true := by
  decide

theorem ellipticTail_46125_chunk6_ok :
    checkEllipticTailCert (.onePrimeRange 46125 4071881473 factorCert46125 49155 12) = true := by
  decide

theorem ellipticTail_46125_chunk7_ok :
    checkEllipticTailCert (.onePrimeRange 46125 4071881473 factorCert46125 57347 12) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
