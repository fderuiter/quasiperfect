import Quasiperfect.Kernel.Div15Omega22Verifier
import QuasiperfectCerts.Div15Omega22CertAssembly
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Pure-Kernel Refutation of `15 ∣ N` 8-Prime Profile `(4, 6, 2^6)` (`Ω(N) = 22`)

Instantiates `qpn_div15_omega22_refuted_of_cert` with the sharded pure-kernel
certificate `div15Omega22_full_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega22

open UALBF

/-- Pure-kernel refutation of `15 ∣ N` 8-prime profile `(4, 6, 2^6)`:
    no quasiperfect number `N` with `15 ∣ N` and `ω(N) = 8` can have
    `v_3(N) = 4`, `v_5(N) = 6`, and `v_p(N) = 2` for all remaining 6 prime factors. -/
@[ualbf_core_theorem]
theorem qpn_div15_omega22_refuted {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 8)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False :=
  qpn_div15_omega22_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15Omega22_full_ok h_qpn h3 h5 hcard hv3 hv5 hv_rest

end UALBF.QPN.Div15Omega22
