import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard19125

/-!
# Layer 3 Pure-Kernel Elliptic Tail Two-Prime Shard (`m₀ = 19125`, Part C)

Zero-Mathlib sharded pure-kernel `decide` certificate covering odd `p ∈ [149, 181)`
for `m₀ = 19125 = 3² * 5³ * 17` (`D = σ(19125²) = 725,518,057`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_19125_tp_p149_181_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 149 4 8) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
