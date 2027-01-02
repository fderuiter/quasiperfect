import Quasiperfect.Kernel.Div15Omega20Verifier
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.QuadFormNeg2CertVerifier
import QuasiperfectCerts.Div15Omega20CertAssembly
import QuasiperfectCerts.EllipticTailCert
import QuasiperfectCerts.QuadFormNeg2BottleneckCertAssembly
import QuasiperfectCerts.ValuationOrderCert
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
  qpn_div15_omega20_refuted_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    div15Omega20_full_ok h_qpn h3 h5 hcard hv3 hv5 hv_rest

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

/-- Direct `m = 2` `omegaCeiling` certificate over the frontier prefix `3^4 * 5^6`:
    `7^42 ∣ N` closes directly via `O(A^8 / g^2)` (`≤ 2.39 × 10^41`, 20 orders of magnitude
    tighter than the recursive `m = 2` bound which required `7^72`). Backed by
    `div15Omega20_frontier_pruning_ok` from `Div15Omega20CertShard0` / `Div15Omega20CertAssembly`. -/
def div15Omega20_gapPreserving_m2_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  frontier_m2_omegaCeiling_entries

theorem div15Omega20_gapPreserving_m2_ok :
    checkDiv15Omega20 (.omegaCeiling div15Omega20_gapPreserving_m2_entries 1) = true :=
  div15Omega20_frontier_pruning_ok.1

theorem qpn_div15_omega20_gapPreserving_m2_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N div15Omega20_gapPreserving_m2_entries)
    (hrem : (N.primeFactors \ (div15Omega20_gapPreserving_m2_entries.map (·.p)).toFinset).card ≤ 1) :
    False :=
  checkDiv15Omega20_omegaCeiling_sound h_qpn hv hrem div15Omega20_gapPreserving_m2_ok

/-- Direct `m = 2` partial-prefix `cofactorPowDvd` certificate (`rem = 1`, `5^12 ‖ N`, `3^4 ‖ N`),
    strictly tighter than the recursive `5^18` threshold. Backed by
    `div15Omega20_frontier_pruning_ok` from `Div15Omega20CertShard0` / `Div15Omega20CertAssembly`. -/
def div15Omega20_gapPreserving_cofactor_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  frontier_cofactorPowDvd_entries

theorem div15Omega20_gapPreserving_cofactor_ok :
    checkDiv15Omega20 (.cofactorPowDvd div15Omega20_gapPreserving_cofactor_entries 1 0) = true :=
  div15Omega20_frontier_pruning_ok.2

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

/-- Pure-kernel refutation of all zero-, one-, and two-prime tails above `3^4 * 5^6 * 17^2 ‖ N`
    (`m₀ = 19125`) inside the `Div15Omega20` certificate suite: every quasiperfect number with
    exact prefix `19125^2 ‖ N` must have at least 3 additional prime factors in its cofactor
    `N / 19125^2`, backed by `qpn_one_prime_tail_closed_19125` and `qpn_two_prime_tail_closed_19125`. -/
@[ualbf_core_theorem]
theorem qpn_div15_omega20_exact_19125_not_le_two_prime_tail {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 19125 ^ 2 ∣ N) (h_cop : Nat.Coprime 19125 (N / 19125 ^ 2)) :
    3 ≤ (N / 19125 ^ 2).primeFactors.card := by
  set K := N / 19125 ^ 2
  have hN_eq : N = 19125 ^ 2 * K := (Nat.mul_div_cancel' h_dvd).symm
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hK_ne : K ≠ 0 := fun h0 => hN_ne (by rw [hN_eq, h0, mul_zero])
  have hK_info : ∀ p ∈ K.primeFactors,
      p.Prime ∧ Nat.Coprime 19125 p ∧ ∃ a : ℕ, 1 ≤ a ∧ K.factorization p = 2 * a := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_K := (Nat.mem_primeFactors.mp hp).2.1
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_K (by rw [hN_eq]; exact dvd_mul_left K (19125 ^ 2))
    have hp_N : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN_ne⟩
    have hcop_p : Nat.Coprime 19125 p := h_cop.coprime_dvd_right hp_dvd_K
    have hp_ndvd : ¬ p ∣ 19125 := fun hd => by
      have h1 : p ∣ Nat.gcd 19125 p := Nat.dvd_gcd hd dvd_rfl
      rw [hcop_p.gcd_eq_one] at h1; exact hp_prime.not_dvd_one h1
    have hfac_m0 : (19125 ^ 2).factorization p = 0 := by
      rw [Nat.factorization_pow]; simp [Nat.factorization_eq_zero_of_not_dvd hp_ndvd]
    have hfac_eq : K.factorization p = N.factorization p := by
      have hmul : N.factorization p = (19125 ^ 2).factorization p + K.factorization p := by
        rw [hN_eq, Nat.factorization_mul (by decide) hK_ne]; rfl
      omega
    obtain ⟨a, ha⟩ := UALBF.QPN.BasicProperties.qpn_factorization_even h_qpn p
    have hge2 := UALBF.QPN.BasicProperties.qpn_factorization_ge_two h_qpn hp_N
    exact ⟨hp_prime, hcop_p, a, by omega, by omega⟩
  by_contra hlt
  have hlt' : K.primeFactors.card < 3 := Nat.lt_of_not_le hlt
  have hK_prod : ∏ p ∈ K.primeFactors, p ^ K.factorization p = K :=
    Nat.prod_factorization_pow_eq_self hK_ne
  interval_cases hcard : K.primeFactors.card
  · have h_empty : K.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    rw [h_empty, Finset.prod_empty] at hK_prod
    have hN_19125 : N = 19125 ^ 2 := by rw [hN_eq, ← hK_prod, mul_one]
    have hsig := h_qpn.2
    rw [hN_19125] at hsig
    -- σ(19125^2) = σ(3^4) * σ(5^6) * σ(17^2) = 121 * 19531 * 307 ≠ 2 * 19125^2 + 1
    have h19125 : (19125 ^ 2 : ℕ) = 3 ^ 4 * (5 ^ 6 * 17 ^ 2) := by decide
    have hval : sigma (19125 ^ 2) = 121 * (19531 * 307) := by
      have hsig_eq : sigma (19125 ^ 2) = ArithmeticFunction.sigma 1 (19125 ^ 2) := by
        simp [sigma, ArithmeticFunction.sigma_apply]
      rw [hsig_eq, h19125,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6 * 17 ^ 2)),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (by decide : Nat.Coprime (5 ^ 6) (17 ^ 2)),
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
      decide
    omega
  · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_info p (by rw [hp_set]; simp)
    rw [hp_set, Finset.prod_singleton, hfac_p] at hK_prod
    exact UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_19125 p a hp_prime ha1 hcop_p
      ((by rw [hN_eq, ← hK_prod] : N = 19125 ^ 2 * p ^ (2 * a)) ▸ h_qpn)
  · obtain ⟨p, q, hne, hpq_set⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_info p (by rw [hpq_set]; simp)
    obtain ⟨hq_prime, hcop_q, b, hb1, hfac_q⟩ := hK_info q (by rw [hpq_set]; simp)
    rw [hpq_set, Finset.prod_pair hne, hfac_p, hfac_q] at hK_prod
    exact UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_19125 p a q b
      hp_prime hq_prime hne ha1 hb1 hcop_p hcop_q
      ((by rw [hN_eq, ← hK_prod, mul_assoc] : N = 19125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) ▸ h_qpn)

end UALBF.QPN.Div15Omega20
