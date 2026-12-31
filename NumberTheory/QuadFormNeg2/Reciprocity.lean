import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import NumberTheory.Attributes

/-!
# Mod-8 Quadratic Reciprocity for `2r² + 1`

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `Quasiperfect.*`:

- `exists_dvd_two_mul_sq_add_one_iff_mod_eight`: for every odd prime `q`,
  `(∃ r : ℕ, q ∣ 2 * r ^ 2 + 1) ↔ q % 8 = 1 ∨ q % 8 = 3`.
- `mod_eight_of_dvd_two_mul_sq_add_one`: one-direction extraction `q ∣ 2r² + 1 → q % 8 = 1 ∨ 3`.
-/

namespace NumberTheory.QuadFormNeg2

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h_zero
  have h_q_dvd_2 : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h_zero
  have _h_q_le_2 : q ≤ 2 := Nat.le_of_dvd (by decide) h_q_dvd_2
  have _h_q_ge_2 : q ≥ 2 := hq.two_le
  exact hq_odd (by omega)

private lemma neg_two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    ((-2 : ℤ) : ZMod q) ≠ 0 := by
  have h_int_cast : ((-2 : ℤ) : ZMod q) = -2 := by push_cast; rfl
  rw [h_int_cast]
  intro h_zero
  have h_2_zero : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = -(-2 : ZMod q) := by ring
      _ = -0 := by rw [h_zero]
      _ = 0 := neg_zero
  exact two_ne_zero_zmod hq hq_odd h_2_zero

/-- Pure Layer 1 mod-8 quadratic reciprocity for `2r² + 1`:
    for any odd prime `q`, `q ∣ 2r² + 1` has a solution `r : ℕ` if and only if
    `q ≡ 1` or `3 (mod 8)`. -/
@[ualbf_core_theorem]
theorem exists_dvd_two_mul_sq_add_one_iff_mod_eight {q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) :
    (∃ r : ℕ, q ∣ 2 * r ^ 2 + 1) ↔ q % 8 = 1 ∨ q % 8 = 3 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq_odd
  have hn2_ne : ((-2 : ℤ) : ZMod q) ≠ 0 := neg_two_ne_zero_zmod hq hq_odd
  have h_int_cast : ((-2 : ℤ) : ZMod q) = -2 := by push_cast; rfl
  constructor
  · rintro ⟨r, h_q_div⟩
    have h_mod_0 : ((2 * r ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * r ^ 2 + 1) q).mpr h_q_div
    have h_eq_2 : (2 : ZMod q) * (r : ZMod q) ^ 2 + 1 = 0 := by
      calc (2 : ZMod q) * (r : ZMod q) ^ 2 + 1
          = ((2 * r ^ 2 + 1 : ℕ) : ZMod q) := by push_cast; rfl
        _ = 0 := h_mod_0
    have h_sq_neg2 : ((2 * r : ℕ) : ZMod q) ^ 2 = -2 := by
      calc ((2 * r : ℕ) : ZMod q) ^ 2
          = 2 * ((2 : ZMod q) * (r : ZMod q) ^ 2 + 1) - 2 := by push_cast; ring
        _ = 2 * 0 - 2 := by rw [h_eq_2]
        _ = -2 := by ring
    have h_is_sq : IsSquare ((-2 : ℤ) : ZMod q) := by
      refine ⟨((2 * r : ℕ) : ZMod q), ?_⟩
      rw [h_int_cast, ← h_sq_neg2, sq]
    have h_leg_eq_1 : legendreSym q (-2 : ℤ) = 1 :=
      (legendreSym.eq_one_iff q hn2_ne).mpr h_is_sq
    have h_chi_1 : ZMod.χ₈' (q : ZMod 8) = 1 := by
      rw [← legendreSym.at_neg_two hq_odd]
      exact h_leg_eq_1
    have h_decide : ∀ (x : ZMod 8), ZMod.χ₈' x = 1 → x = 1 ∨ x = 3 := by decide
    rcases h_decide (q : ZMod 8) h_chi_1 with h1 | h3
    · left
      have h_val : (q : ZMod 8).val = (1 : ZMod 8).val := by rw [h1]
      rw [ZMod.val_natCast] at h_val
      exact h_val
    · right
      have h_val : (q : ZMod 8).val = (3 : ZMod 8).val := by rw [h3]
      rw [ZMod.val_natCast] at h_val
      exact h_val
  · intro hmod
    have h_zmod8 : (q : ZMod 8) = 1 ∨ (q : ZMod 8) = 3 := by
      rcases hmod with h1 | h3
      · left
        rw [← ZMod.natCast_mod q 8, h1]
        rfl
      · right
        rw [← ZMod.natCast_mod q 8, h3]
        rfl
    have h_decide : ∀ (x : ZMod 8), x = 1 ∨ x = 3 → ZMod.χ₈' x = 1 := by decide
    have h_chi_1 : ZMod.χ₈' (q : ZMod 8) = 1 := h_decide (q : ZMod 8) h_zmod8
    have h_leg_eq_1 : legendreSym q (-2 : ℤ) = 1 := by
      rw [legendreSym.at_neg_two hq_odd]
      exact h_chi_1
    have h_is_sq : IsSquare ((-2 : ℤ) : ZMod q) :=
      (legendreSym.eq_one_iff q hn2_ne).mp h_leg_eq_1
    obtain ⟨s, hs⟩ := h_is_sq
    rw [h_int_cast] at hs
    let u : ZMod q := (2 : ZMod q)⁻¹ * s
    refine ⟨u.val, ?_⟩
    have hu_cast : (u.val : ZMod q) = u := ZMod.natCast_zmod_val u
    have h_zero : ((2 * u.val ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [hu_cast]
      have h_mul : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
      calc (2 : ZMod q) * ((2 : ZMod q)⁻¹ * s) ^ 2 + 1
          = ((2 : ZMod q) * (2 : ZMod q)⁻¹) * (2 : ZMod q)⁻¹ * (s * s) + 1 := by ring
        _ = 1 * (2 : ZMod q)⁻¹ * (-2 : ZMod q) + 1 := by rw [h_mul, ← hs]
        _ = -((2 : ZMod q) * (2 : ZMod q)⁻¹) + 1 := by ring
        _ = -1 + 1 := by rw [h_mul]
        _ = 0 := by ring
    exact (ZMod.natCast_eq_zero_iff (2 * u.val ^ 2 + 1) q).mp h_zero

/-- One-direction mod-8 obstruction: if an odd prime `q` divides `2r² + 1`,
    then `q ≡ 1` or `3 (mod 8)`. -/
@[ualbf_core_theorem]
theorem mod_eight_of_dvd_two_mul_sq_add_one {q r : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hdvd : q ∣ 2 * r ^ 2 + 1) :
    q % 8 = 1 ∨ q % 8 = 3 :=
  (exists_dvd_two_mul_sq_add_one_iff_mod_eight hq hq_odd).mp ⟨r, hdvd⟩

end NumberTheory.QuadFormNeg2
