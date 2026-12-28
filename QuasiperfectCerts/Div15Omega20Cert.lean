import Quasiperfect.Kernel.Div15Omega20Verifier
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.QuadFormNeg2CertVerifier
import QuasiperfectCerts.Div15Omega20CertAssembly
import QuasiperfectCerts.EllipticTailCert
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

/-- Gap-preserving `m = 2` `omegaCeiling` certificate over the frontier prefix `3^4 * 5^6`:
    `7^72 ∣ N` closes directly via `g = 2*A - σ(A) = 167999, C = 1` (44 orders of magnitude
    tighter than legacy `g = 1, C = 2`). -/
def div15Omega20_gapPreserving_m2_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 7, e := 72, fixed := false }, { p := 5, e := 6, fixed := true },
   { p := 3, e := 4, fixed := true }]

theorem div15Omega20_gapPreserving_m2_ok :
    checkDiv15Omega20 (.omegaCeiling div15Omega20_gapPreserving_m2_entries 1) = true := by
  decide

theorem qpn_div15_omega20_gapPreserving_m2_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N div15Omega20_gapPreserving_m2_entries)
    (hrem : (N.primeFactors \ (div15Omega20_gapPreserving_m2_entries.map (·.p)).toFinset).card ≤ 1) :
    False :=
  checkDiv15Omega20_omegaCeiling_sound h_qpn hv hrem div15Omega20_gapPreserving_m2_ok

/-- Gap-preserving partial-prefix `cofactorPowDvd` certificate (`rem = 1`, `5^22 ‖ N`, `3^4 ‖ N`),
    strictly tighter than the legacy `5^28` threshold. -/
def div15Omega20_gapPreserving_cofactor_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 5, e := 22, fixed := true }, { p := 3, e := 4, fixed := true }]

theorem div15Omega20_gapPreserving_cofactor_ok :
    checkDiv15Omega20 (.cofactorPowDvd div15Omega20_gapPreserving_cofactor_entries 1 0) = true := by
  decide

theorem qpn_div15_omega20_gapPreserving_cofactor_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N div15Omega20_gapPreserving_cofactor_entries)
    (hrem : (N.primeFactors \ (div15Omega20_gapPreserving_cofactor_entries.map (·.p)).toFinset).card ≤ 1) :
    False :=
  checkDiv15Omega20_cofactorPowDvd_sound h_qpn hv hrem div15Omega20_gapPreserving_cofactor_ok

/-- Pure-kernel refutation of `3^4 * 5^6 * 7^2 ‖ N` via `QuadFormNeg2Cert`. -/
theorem qpn_div15_omega20_quadFormNeg2_7875_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 7875 ^ 2 ∣ N) (h_cop : Nat.Coprime 7875 (N / 7875 ^ 2)) :
    False := by
  have hvalid :
      UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert
        UALBF.Certificate.QuadFormNeg2BottleneckCerts.certPrefix7875 = true :=
    UALBF.Certificate.QuadFormNeg2BottleneckCerts.certPrefix7875_valid
  unfold UALBF.Certificate.QuadFormNeg2BottleneckCerts.certPrefix7875 at hvalid
  exact UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_coprime_obstruction_sound
    hvalid N h_qpn h_dvd h_cop

/-- Pure-kernel one-prime tail refutation of `3^4 * 5^6 * 17^2 * p^(2a)` inside the
    `Div15Omega20` certificate suite, backed by `EllipticTailCert`. -/
theorem qpn_div15_omega20_ellipticTail_19125_refuted :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 19125 p →
      ¬ IsQuasiperfect (19125 ^ 2 * p ^ (2 * a)) :=
  UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_19125

end UALBF.QPN.Div15Omega20
