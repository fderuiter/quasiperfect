import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard19125

/-!
# Layer 3 Pure-Kernel Elliptic Tail Two-Prime Shard (`m₀ = 19125`, Part B)

Zero-Mathlib sharded pure-kernel `decide` certificates covering:
- `p = 131` (`q ∈ [133, 2181)` + Euler cutoff `q ≥ 2181`), and
- `p ∈ [133, 149)` (`p = 137, 139`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_19125_tp_p131_q0_ok :
    checkEllipticTailCert
      (.twoPrimeQRange 19125 725518057 131 factorCert19125 (.smallPrime 131) 133 9) = true := by
  decide

theorem ellipticTail_19125_tp_p131_q1_ok :
    checkEllipticTailCert
      (.twoPrimeQRange 19125 725518057 131 factorCert19125 (.smallPrime 131) 1157 9) = true := by
  decide

theorem ellipticTail_19125_tp_p131_ge_ok :
    checkEllipticTailCert
      (.twoPrimeSubcritical 19125 725518057 131 factorCert19125 (.smallPrime 131) 2181) = true := by
  decide

theorem ellipticTail_19125_tp_p133_149_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 133 3 9) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
