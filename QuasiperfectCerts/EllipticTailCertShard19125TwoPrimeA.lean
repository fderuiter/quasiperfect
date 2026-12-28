import Quasiperfect.Kernel.EllipticTailCore
import QuasiperfectCerts.EllipticTailCertShard19125

/-!
# Layer 3 Pure-Kernel Elliptic Tail Two-Prime Shard (`m₀ = 19125`, Part A)

Zero-Mathlib sharded pure-kernel `decide` certificates covering:
- all super-critical odd primes `p ∈ [3, 127)` for `m₀ = 19125`, and
- the sub-critical prime `p = 127` (`q ∈ [129, 3201)` + Euler cutoff `q ≥ 3201`).
-/

namespace UALBF.Certificate.EllipticTailCert

theorem ellipticTail_19125_tp_sup0_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 3 5 0) = true := by
  decide

theorem ellipticTail_19125_tp_sup1_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 67 4 0) = true := by
  decide

theorem ellipticTail_19125_tp_sup2_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 99 3 0) = true := by
  decide

theorem ellipticTail_19125_tp_sup3_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 115 2 0) = true := by
  decide

theorem ellipticTail_19125_tp_sup4_ok :
    checkEllipticTailCert (.twoPrimePRange 19125 725518057 factorCert19125 123 1 0) = true := by
  decide

theorem ellipticTail_19125_tp_p127_q0_ok :
    checkEllipticTailCert
      (.twoPrimeQRange 19125 725518057 127 factorCert19125 (.smallPrime 127) 129 9) = true := by
  decide

theorem ellipticTail_19125_tp_p127_q1_ok :
    checkEllipticTailCert
      (.twoPrimeQRange 19125 725518057 127 factorCert19125 (.smallPrime 127) 1153 9) = true := by
  decide

theorem ellipticTail_19125_tp_p127_q2_ok :
    checkEllipticTailCert
      (.twoPrimeQRange 19125 725518057 127 factorCert19125 (.smallPrime 127) 2177 9) = true := by
  decide

theorem ellipticTail_19125_tp_p127_ge_ok :
    checkEllipticTailCert
      (.twoPrimeSubcritical 19125 725518057 127 factorCert19125 (.smallPrime 127) 3201) = true := by
  decide

end UALBF.Certificate.EllipticTailCert
