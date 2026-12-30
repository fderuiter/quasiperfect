import Quasiperfect.Kernel.Div15ConfigBVerifier
import QuasiperfectCerts.Div15ConfigBCertAssembly
import QuasiperfectCerts.ValuationOrderCert

/-!
# Certified `15 ∣ N`, `ω(N) = 7`, `Ω(N) = 20` Config B Refutation

Instantiates `qpn_div15_config_b_refuted_of_cert` with the zero-Mathlib pure-kernel
certificate `div15ConfigB_full_ok` assembled in `QuasiperfectCerts.Div15ConfigBCertAssembly`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open UALBF

/-- Main Config B refutation: no quasiperfect number `N` with `15 ∣ N`, `ω(N) = 7`,
    and `Ω(N) = 20` can have exponent multiset `{4, 6, 4, 2, 2, 2, 2}` with
    `v_3(N) = 4, v_5(N) = 6, v_q(N) = 4`. -/
@[ualbf_core_theorem]
theorem qpn_div15_config_b_refuted {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq : q ∈ (N.primeFactors.erase 3).erase 5)
    (hvq : N.factorization q = 4)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) :
    False :=
  qpn_div15_config_b_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15ConfigB_full_ok h_qpn h3 h5 hcard hv3 hv5 hq hvq hv_rest

end UALBF.QPN.Div15ConfigB
