import Quasiperfect.AbundancyBound
import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries
/-!
# Canonical Euler-Ceiling Soundness

Provides the single canonical soundness proof `isEulerCeilingExceeded_sound` for
`ReflectiveCertCore.isEulerCeilingExceeded`, backed by `qpn_totient_bound_div_3`
(`3 ∣ N`) and `qpn_totient_bound_coprime_3` (`3 ∤ N`).

Kept in its own submodule (separate from `ReflectiveCertSoundness/Entries.lean`)
so `HagisCohenVerifier` (which is imported by `AbundancyBound`) does not incur a
circular dependency.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.AbundancyBound
open NumberTheory.ReflectivePrimitives

/-- Soundness of `isEulerCeilingExceeded`: if `eNum / eDen ≤ N / φ(N)` and
    `isEulerCeilingExceeded has3 eNum eDen = true`, where `has3 = true → 3 ∣ N`
    and `has3 = false → ¬ (3 ∣ N)`, then `N` cannot be quasiperfect. -/
lemma isEulerCeilingExceeded_sound {N eNum eDen : ℕ} {has3 : Bool}
    (h_qpn : IsQuasiperfect N)
    (h_has3 : if has3 then 3 ∣ N else ¬ 3 ∣ N)
    (hDen_pos : 0 < eDen)
    (h_le : (eNum : ℚ) / (eDen : ℚ) ≤ (N : ℚ) / (N.totient : ℚ))
    (h_chk : isEulerCeilingExceeded has3 eNum eDen = true) :
    False := by
  cases has3 with
  | true =>
    simp only [↓reduceIte] at h_has3
    unfold isEulerCeilingExceeded at h_chk
    simp only [Bool.cond_true, nat_mul_eq, Nat.ble_eq] at h_chk
    have h_bound := qpn_totient_bound_div_3 h_qpn h_has3
    have h_ce : ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤ (eNum : ℚ) / (eDen : ℚ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr hDen_pos)]
      have h_nat : UALBF.Manifest.EULER_CEILING_DIV_3_NUM * eDen ≤
          eNum * UALBF.Manifest.EULER_CEILING_DIV_3_DEN := by
        rw [Nat.mul_comm eNum]; exact h_chk
      exact_mod_cast h_nat
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h_has3
    unfold isEulerCeilingExceeded at h_chk
    simp only [Bool.cond_false, nat_mul_eq, Nat.ble_eq] at h_chk
    have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h_has3).symm
    have h_bound := qpn_totient_bound_coprime_3 h_qpn h_cop3
    have h_ce : ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) ≤ (eNum : ℚ) / (eDen : ℚ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr hDen_pos)]
      have h_nat : UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM * eDen ≤
          eNum * UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN := by
        rw [Nat.mul_comm eNum]; exact h_chk
      exact_mod_cast h_nat
    linarith

end UALBF.QPN.ReflectiveCertSoundness
