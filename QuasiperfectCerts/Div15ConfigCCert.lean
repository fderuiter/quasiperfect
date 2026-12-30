import Quasiperfect.Kernel.Div15ConfigCVerifier
import QuasiperfectCerts.Div15ConfigCCertAssembly
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Pure-Kernel Refutation of `15 ∣ N` Config C (`(4, 6, 6, 2^4)`)

Instantiates `qpn_div15_config_c_refuted_of_cert` with the sharded pure-kernel
certificate `div15ConfigC_full_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigC

open UALBF

/-- Pure-kernel refutation of `15 ∣ N` Config C (`3^4 * 5^6 * q^6 * p_1^2 * ... * p_4^2`). -/
@[ualbf_core_theorem]
theorem qpn_div15_config_c_refuted {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq : q ∈ (N.primeFactors.erase 3).erase 5) (hvq : N.factorization q = 6)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) :
    False :=
  qpn_div15_config_c_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15ConfigC_full_ok h_qpn h3 h5 hcard hv3 hv5 hq hvq hv_rest

end UALBF.QPN.Div15ConfigC
