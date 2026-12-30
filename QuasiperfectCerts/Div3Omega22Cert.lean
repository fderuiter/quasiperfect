import Quasiperfect.Kernel.Div3Omega22Verifier
import QuasiperfectCerts.Div3Omega22CertAssembly
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Pure-Kernel Refutation of `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22`

Instantiates `qpn_div3_not_div5_omega8_bigOmega22_refuted_of_cert` with the
zero-Mathlib pure-kernel certificate `div3Omega22_full_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div3Omega22

open UALBF

/-- Pure-kernel refutation of `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22`
    (`N = 3^4 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`). -/
@[ualbf_core_theorem]
theorem qpn_div3_not_div5_omega8_bigOmega22_refuted {N q1 q2 : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N))
    (hcard : N.primeFactors.card = 8) (hv3 : N.factorization 3 = 4)
    (hq1 : q1 ∈ N.primeFactors.erase 3) (hq2 : q2 ∈ N.primeFactors.erase 3) (hq12 : q1 ≠ q2)
    (hvq1 : N.factorization q1 = 4) (hvq2 : N.factorization q2 = 4)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase q1).erase q2, N.factorization p = 2) :
    False :=
  qpn_div3_not_div5_omega8_bigOmega22_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div3Omega22_full_ok
    h_qpn h3 h5 hcard hv3 hq1 hq2 hq12 hvq1 hvq2 hv_rest

end UALBF.QPN.Div3Omega22
