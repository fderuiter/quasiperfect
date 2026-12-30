import Quasiperfect.Kernel.Div15ConfigFVerifier
import QuasiperfectCerts.Div15ConfigFCertAssembly
import QuasiperfectCerts.ValuationOrderCert
/-!
# Pure-Kernel Refutation Certificate for `15 ∣ N` Config F (`(4, 6, 4, 4, 2^3)`)

Combines the zero-Mathlib pure-kernel `rfl` certificate `div15ConfigF_full_ok`
with the Mathlib soundness verifier `qpn_div15_config_f_refuted_of_cert`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigF

open UALBF

/-- No quasiperfect number `N` with `15 ∣ N` and `ω(N) = 7` can have prime factorization
    `3^4 * 5^6 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2` (`τ(N) = 23,625`). -/
@[ualbf_core_theorem]
theorem qpn_div15_config_f_refuted {N q1 q2 : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq1 : q1 ∈ (N.primeFactors.erase 3).erase 5)
    (hq2 : q2 ∈ (N.primeFactors.erase 3).erase 5)
    (hq12 : q1 ≠ q2)
    (hvq1 : N.factorization q1 = 4) (hvq2 : N.factorization q2 = 4)
    (hv_rest : ∀ p ∈ (((N.primeFactors.erase 3).erase 5).erase q1).erase q2,
      N.factorization p = 2) :
    False :=
  qpn_div15_config_f_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15ConfigF_full_ok h_qpn h3 h5 hcard hv3 hv5
    hq1 hq2 hq12 hvq1 hvq2 hv_rest

end UALBF.QPN.Div15ConfigF
