import Quasiperfect.SmallestPrimeBound
import Quasiperfect.AbundancyBound
import QuasiperfectCerts.Coprime105Omega28Cert
import QuasiperfectCerts.Coprime1155Omega42Cert
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.PrasadSunithaCert

/-!
# Certified Sharp `ω(N)` Smallest Prime Factor & Prefix Bounds

Composes the pure-kernel certificates (`PrasadSunithaCert`, `Coprime105Omega28Cert`,
`Coprime1155Omega42Cert`, `Div3Omega8Cert`) with `SmallestPrimeBound` and
`AbundancyBound.qpn_totient_bound_div_3` to instantiate all unconditional
smallest-prime and `ω(N) = 7, 8, 9` prefix bounds in `UALBF.QPN.SmallestPrimeBound`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmallestPrimeBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.AbundancyBound
open UALBF.QPN.Div3Omega8
open UALBF.QPN.Div3Omega8.Div3Omega8Cert
open UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem qpn_omega_eq_7_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 :=
  qpn_omega_eq_7_minPrime_eq_3_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_eq_9_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 9) :
    minPrime h_qpn = 3 :=
  qpn_omega_eq_9_minPrime_eq_3_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_le_15_minPrime_le_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 15) :
    minPrime h_qpn ≤ 5 :=
  qpn_omega_le_15_minPrime_le_5_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_le_14_minPrime_le_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 14) :
    minPrime h_qpn ≤ 5 :=
  qpn_omega_le_14_minPrime_le_5_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_le_27_minPrime_le_7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 27) :
    minPrime h_qpn ≤ 7 :=
  qpn_omega_le_27_minPrime_le_7_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 hq hc) h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_le_26_minPrime_le_7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 26) :
    minPrime h_qpn ≤ 7 :=
  qpn_omega_le_26_minPrime_le_7_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 hq hc) h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_le_41_minPrime_le_11 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 41) :
    minPrime h_qpn ≤ 11 :=
  qpn_omega_le_41_minPrime_le_11_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 hq hc) h_qpn h_omega

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_omega_eq_7_secondPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    secondPrime h_qpn ≤ 13 :=
  qpn_omega_eq_7_secondPrime_le_13_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_eq_7_bounds {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  qpn_omega_eq_7_bounds_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_omega_eq_7_thirdPrime_le_67 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    thirdPrime h_qpn ≤ 67 :=
  qpn_omega_eq_7_thirdPrime_le_67_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_eq_8_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 :=
  qpn_omega_eq_8_minPrime_eq_3_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_eq_8_secondPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    secondPrime h_qpn ≤ 13 :=
  qpn_omega_eq_8_secondPrime_le_13_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega_eq_8_bounds {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  qpn_omega_eq_8_bounds_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_le_11_dvd_35 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card ≤ 11) :
    35 ∣ N :=
  qpn_coprime_3_omega_le_11_dvd_35_of_cert omegaBoundsHyp h_qpn h_coprime h_omega

/-- If `N` is quasiperfect with `ω(N) = 7`, then `15 ∣ N`.
    Follows from `qpn_omega_eq_7_minPrime_eq_3` (`3 ∣ N`) composed with
    `qpn_div_3_omega_ge_8_outside_fermat_high_exp` and `FermatStemHighExp` (`5 ∈ N.primeFactors`). -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_dvd_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    15 ∣ N := by
  have hp1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega
  have h3_mem : 3 ∈ N.primeFactors := hp1 ▸ Finset.min'_mem _ _
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors h3_mem
  have hfermat : FermatStemHighExp N := by
    by_contra hnot
    have h8 := qpn_div_3_omega_ge_8_outside_fermat_high_exp h_qpn h3_dvd hnot
    omega
  have h5_mem : 5 ∈ N.primeFactors := hfermat.2.2.1
  have h5_dvd : 5 ∣ N := Nat.dvd_of_mem_primeFactors h5_mem
  exact (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd h5_dvd

/-- If `N` is quasiperfect with `ω(N) = 7`, then its second smallest prime factor
    is `p₂(N) = 5`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_secondPrime_eq_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    secondPrime h_qpn = 5 := by
  have hp1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega
  have h15 : 15 ∣ N := qpn_omega_eq_7_dvd_15 h_qpn h_omega
  have h5_dvd : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5_dvd, h_qpn.1.ne'⟩
  have h5_erase : 5 ∈ N.primeFactors.erase (minPrime h_qpn) :=
    Finset.mem_erase.mpr ⟨by omega, h5_mem⟩
  have hle : secondPrime h_qpn ≤ 5 := Finset.min'_le _ 5 h5_erase
  have hmem : secondPrime h_qpn ∈ N.primeFactors.erase (minPrime h_qpn) := Finset.min'_mem _ _
  have hne3 : secondPrime h_qpn ≠ 3 := by
    have := (Finset.mem_erase.mp hmem).1
    omega
  have hmemN : secondPrime h_qpn ∈ N.primeFactors := (Finset.mem_erase.mp hmem).2
  have hge3 : 3 ≤ secondPrime h_qpn := qpn_prime_ge_3 h_qpn hmemN
  have hprime : (secondPrime h_qpn).Prime := Nat.prime_of_mem_primeFactors hmemN
  have hne4 : secondPrime h_qpn ≠ 4 := by
    intro h4; rw [h4] at hprime; revert hprime; decide
  omega

/-- Helper: `(N : ℚ) / (N.totient : ℚ) = ∏ p ∈ N.primeFactors, p / (p - 1)` for `N > 1`. -/
private lemma div_totient_eq_prod_primeFactors {N : ℕ} (hN : N > 1) :
    (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hT_ne : (N.totient : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
  have h_id := Nat.totient_mul_prod_primeFactors N
  have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge : 1 ≤ p := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    rw [Nat.cast_sub hp_ge, Nat.cast_one]
  have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
    have h_cast_id : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast_id
    exact h_cast_id
  have h_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_pred_ne]
  linarith

/-- If `N` is quasiperfect with `ω(N) = 7`, then its third smallest prime factor
    satisfies `17 ≤ p₃(N)`. Composes `qpn_omega_eq_7_dvd_15` (`15 ∣ N`) with
    `AbundancyBound.qpn_totient_bound_div_3` (`N / φ(N) < EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN`),
    excluding `p₃ ∈ {7, 11, 13}` since `(3/2)*(5/4)*(p₃/(p₃-1)) ≥ 65/32 > 20092/10000`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_thirdPrime_ge_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    17 ≤ thirdPrime h_qpn := by
  by_contra h_lt
  have hp1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega
  have hp2 : secondPrime h_qpn = 5 := qpn_omega_eq_7_secondPrime_eq_5 h_qpn h_omega
  set p3 := thirdPrime h_qpn
  set S1 := N.primeFactors.erase (minPrime h_qpn)
  set S2 := S1.erase (secondPrime h_qpn)
  have hp1_mem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have hp2_mem1 : secondPrime h_qpn ∈ S1 := Finset.min'_mem _ _
  have hp3_mem2 : p3 ∈ S2 := Finset.min'_mem _ _
  have hp3_ne5 : p3 ≠ 5 := by
    have := (Finset.mem_erase.mp hp3_mem2).1
    omega
  have hp3_mem1 : p3 ∈ S1 := (Finset.mem_erase.mp hp3_mem2).2
  have hp3_ne3 : p3 ≠ 3 := by
    have := (Finset.mem_erase.mp hp3_mem1).1
    omega
  have hp3_memN : p3 ∈ N.primeFactors := (Finset.mem_erase.mp hp3_mem1).2
  have hp3_prime : p3.Prime := Nat.prime_of_mem_primeFactors hp3_memN
  have hp3_ge5 : 5 ≤ p3 := by
    have hle : secondPrime h_qpn ≤ p3 := Finset.min'_le S1 p3 hp3_mem1
    omega
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hp1 ▸ hp1_mem)
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3_dvd
    omega
  have h_ceil := qpn_totient_bound_div_3 h_qpn h3_dvd
  rw [div_totient_eq_prod_primeFactors hN_gt1] at h_ceil
  have h_prod_decomp :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((minPrime h_qpn : ℚ) / ((minPrime h_qpn : ℚ) - 1)) *
        (((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
        (((p3 : ℚ) / ((p3 : ℚ) - 1)) *
          ∏ p ∈ S2.erase p3, ((p : ℚ) / ((p : ℚ) - 1)))) := by
    rw [Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp3_mem2,
        Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp2_mem1]
    exact (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp1_mem).symm
  have h_tail_ge1 : (1 : ℚ) ≤ ∏ p ∈ S2.erase p3, ((p : ℚ) / ((p : ℚ) - 1)) := by
    calc (1 : ℚ) = ∏ _p ∈ S2.erase p3, (1 : ℚ) := by simp
      _ ≤ ∏ p ∈ S2.erase p3, ((p : ℚ) / ((p : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; norm_num
          · intro p hp
            have hpN := Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            have hp2_q : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hpN).two_le
            rw [le_div_iff₀ (by linarith)]
            linarith
  have hp3_ratio_pos : (0 : ℚ) < (p3 : ℚ) / ((p3 : ℚ) - 1) := by
    have : (5 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_ge5
    exact div_pos (by linarith) (by linarith)
  have h_lower :
      (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ((p3 : ℚ) / ((p3 : ℚ) - 1))) ≤
        ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_prod_decomp, hp1, hp2]
    have h_inner : (p3 : ℚ) / ((p3 : ℚ) - 1) ≤
        ((p3 : ℚ) / ((p3 : ℚ) - 1)) * ∏ p ∈ S2.erase p3, ((p : ℚ) / ((p : ℚ) - 1)) := by
      simpa using mul_le_mul_of_nonneg_left h_tail_ge1 (le_of_lt hp3_ratio_pos)
    have h32 : (3 : ℚ) / (3 - 1) = 3 / 2 := by norm_num
    have h54 : (5 : ℚ) / (5 - 1) = 5 / 4 := by norm_num
    push_cast
    rw [h32, h54]
    nlinarith
  have h_strict : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ((p3 : ℚ) / ((p3 : ℚ) - 1))) <
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) :=
    lt_of_le_of_lt h_lower h_ceil
  have hp3_cases : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 := by
    have hlt17 : p3 < 17 := by omega
    interval_cases p3 <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | omega | (exfalso; exact absurd hp3_prime (by decide))
  have h_den_pos : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) :=
    Nat.cast_pos.mpr (by decide)
  rcases hp3_cases with h7 | h11 | h13
  · rw [h7] at h_strict
    have h_ge : ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤ (35 : ℚ) / 16 := by
      rw [div_le_div_iff₀ h_den_pos (by norm_num : (0 : ℚ) < 16)]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_DIV_3_NUM * 16 ≤ 35 * UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
    norm_num at h_strict
    linarith
  · rw [h11] at h_strict
    have h_ge : ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤ (33 : ℚ) / 16 := by
      rw [div_le_div_iff₀ h_den_pos (by norm_num : (0 : ℚ) < 16)]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_DIV_3_NUM * 16 ≤ 33 * UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
    norm_num at h_strict
    linarith
  · rw [h13] at h_strict
    have h_ge : ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤ (65 : ℚ) / 32 := by
      rw [div_le_div_iff₀ h_den_pos (by norm_num : (0 : ℚ) < 32)]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_DIV_3_NUM * 32 ≤ 65 * UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
    norm_num at h_strict
    linarith

end UALBF.QPN.SmallestPrimeBound
