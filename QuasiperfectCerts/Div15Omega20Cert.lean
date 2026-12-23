import Quasiperfect.Kernel.Div15Omega20Verifier
import QuasiperfectCerts.Div15Omega20CertAssembly
/-!
# Certified Pure-Kernel Refutation of `15 ∣ N, Ω(N) = 20`

Instantiates the parameterized soundness theorem `qpn_div15_omega20_refuted_of_cert`
in `Quasiperfect/Kernel/Div15Omega20Verifier/` with the sharded pure-kernel `decide`
certificate `div15Omega20_full_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open UALBF

/-- Pure-kernel refutation of the sole residual `15 ∣ N` configuration with `Ω(N) = 20`:
    no quasiperfect number has `3 ∣ N`, `5 ∣ N`, `ω(N) = 7`, `v_3(N) = 4`, `v_5(N) = 6`,
    and `v_p(N) = 2` for all five remaining prime factors. -/
@[ualbf_core_theorem]
theorem qpn_div15_omega20_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False :=
  qpn_div15_omega20_refuted_of_cert div15Omega20_full_ok h_qpn h3 h5 hcard hv3 hv5 hv_rest

end UALBF.QPN.Div15Omega20
