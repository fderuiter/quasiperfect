import Quasiperfect.Kernel.Div15ConfigDEVerifier
import QuasiperfectCerts.Div15ConfigDECertAssembly
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Pure-Kernel Refutations of `15 ∣ N` Configs D & E

Instantiates `qpn_div15_config_d_refuted_of_cert` and `qpn_div15_config_e_refuted_of_cert`
with the sharded pure-kernel certificates `div15ConfigD_ok` and `div15ConfigE_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigDE

open UALBF

/-- Pure-kernel refutation of `15 ∣ N` Config D (`3^4 * 5^16 * p_1^2 * ... * p_5^2`). -/
@[ualbf_core_theorem]
theorem qpn_div15_config_d_refuted {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 16)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False :=
  qpn_div15_config_d_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15ConfigD_ok h_qpn h3 h5 hcard hv3 hv5 hv_rest

/-- Pure-kernel refutation of `15 ∣ N` Config E (`3^12 * 5^6 * p_1^2 * ... * p_5^2`). -/
@[ualbf_core_theorem]
theorem qpn_div15_config_e_refuted {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 12) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False :=
  qpn_div15_config_e_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15ConfigE_ok h_qpn h3 h5 hcard hv3 hv5 hv_rest

end UALBF.QPN.Div15ConfigDE
