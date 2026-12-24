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

/-- Prefix-aware `omegaCeiling` certificate entries (`m = 1` unfixed prime `19^20` over fixed
    6-prime prefix `{3^4, 5^6, 7^4, 11^4, 13^6, 17^2}`): verified strictly by kernel `decide`. -/
def div15Omega20_omegaCeiling_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 19, e := 20, fixed := false }, { p := 17, e := 2, fixed := true },
   { p := 13, e := 6, fixed := true }, { p := 11, e := 4, fixed := true },
   { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
   { p := 3, e := 4, fixed := true }]

theorem div15Omega20_omegaCeiling_ok :
    checkDiv15Omega20 (.omegaCeiling div15Omega20_omegaCeiling_entries 0) = true := by
  decide

/-- Pure-kernel refutation of any 7-prime QPN matching `div15Omega20_omegaCeiling_entries`,
    exercising `Div15Omega20Check.omegaCeiling` via `checkDiv15Omega20_omegaCeiling_sound`. -/
theorem qpn_div15_omega20_prefix_omegaCeiling_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N div15Omega20_omegaCeiling_entries)
    (hrem : (N.primeFactors \ (div15Omega20_omegaCeiling_entries.map (·.p)).toFinset).card ≤ 0) :
    False :=
  checkDiv15Omega20_omegaCeiling_sound h_qpn hv hrem div15Omega20_omegaCeiling_ok

/-- Partial-prefix `cofactorPowDvd` certificate entries (`rem = 1`, `5^30 ‖ N`, `3^4 ‖ N`):
    verified strictly by kernel `decide`. -/
def div15Omega20_cofactorPowDvd_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 5, e := 30, fixed := true }, { p := 3, e := 4, fixed := true }]

theorem div15Omega20_cofactorPowDvd_ok :
    checkDiv15Omega20 (.cofactorPowDvd div15Omega20_cofactorPowDvd_entries 1 0) = true := by
  decide

/-- Pure-kernel refutation of any 3-prime QPN matching `div15Omega20_cofactorPowDvd_entries`,
    exercising `Div15Omega20Check.cofactorPowDvd` via `checkDiv15Omega20_cofactorPowDvd_sound`. -/
theorem qpn_div15_omega20_partial_cofactorPowDvd_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N div15Omega20_cofactorPowDvd_entries)
    (hrem : (N.primeFactors \ (div15Omega20_cofactorPowDvd_entries.map (·.p)).toFinset).card ≤ 1) :
    False :=
  checkDiv15Omega20_cofactorPowDvd_sound h_qpn hv hrem div15Omega20_cofactorPowDvd_ok

end UALBF.QPN.Div15Omega20
