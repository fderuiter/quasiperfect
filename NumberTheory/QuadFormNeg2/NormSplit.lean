import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.DiophantinePower

/-!
# `ℤ[√(-2)]` Factorization and Norm-Split Theorems

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `Quasiperfect.*`:

- `norm_one_add_mul_sqrtd`: `(1 + m√(-2)).norm = 2m² + 1`.
- `one_add_mul_sqrtd_mul_conj`: `(1 + m√(-2)) * (1 - m√(-2)) = 2m² + 1` in `Zsqrtd (-2)`.
- `coprime_one_add_sub_mul_sqrtd`: `IsRelPrime (1 + m√(-2)) (1 - m√(-2))` in `Zsqrtd (-2)`.
- `exists_zsqrtd_norm_split_of_dvd`: any divisor `D ∣ 2m² + 1` splits globally in `ℤ[√(-2)]`
  as `D = z.norm` with `z ∣ 1 + m√(-2)`, `star z ∣ 1 - m√(-2)`, and `IsRelPrime z (star z)`.
-/

namespace NumberTheory.QuadFormNeg2

open NumberTheory.DiophantinePower

/-- The norm of `1 + m√(-2)` in `Zsqrtd (-2)` is `2m² + 1`. -/
lemma norm_one_add_mul_sqrtd (m : ℕ) :
    (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)).norm = 2 * (m : ℤ) ^ 2 + 1 := by
  rw [norm_zsqrtd_neg_two]
  ring

/-- Algebraic norm-split factorization `2m² + 1 = (1 + m√(-2))(1 - m√(-2))` in `Zsqrtd (-2)`. -/
@[ualbf_core_theorem]
theorem one_add_mul_sqrtd_mul_conj (m : ℕ) :
    (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) * ⟨1, -(m : ℤ)⟩ = ((2 * m ^ 2 + 1 : ℕ) : Zsqrtd (-2)) := by
  ext
  · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast]
    push_cast
    ring
  · simp only [Zsqrtd.im_mul, Zsqrtd.im_natCast]
    ring

/-- Coprimality of `1 + m√(-2)` and `1 - m√(-2)` in the UFD `Zsqrtd (-2)`. -/
@[ualbf_core_theorem]
theorem coprime_one_add_sub_mul_sqrtd (m : ℕ) :
    IsRelPrime (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) (⟨1, -(m : ℤ)⟩ : Zsqrtd (-2)) :=
  isRelPrime_one_add_mul_sqrtd_conj m

private lemma isCoprime_of_isRelPrime_z2 {x y : Zsqrtd (-2)} (h : IsRelPrime x y) :
    IsCoprime x y := by
  have hu : IsUnit (EuclideanDomain.gcd x y) :=
    h (EuclideanDomain.gcd_dvd_left x y) (EuclideanDomain.gcd_dvd_right x y)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨EuclideanDomain.gcdA x y * v, EuclideanDomain.gcdB x y * v, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab x y
  calc
    EuclideanDomain.gcdA x y * v * x + EuclideanDomain.gcdB x y * v * y
      = (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) * v := by ring
    _ = EuclideanDomain.gcd x y * v := by rw [← hbez]
    _ = 1 := hv

private lemma star_dvd_star_z2 {x y : Zsqrtd (-2)} (h : x ∣ y) : star x ∣ star y := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨star c, ?_⟩
  rw [star_mul, mul_comm]

private lemma star_natCast_z2 (D : ℕ) : star ((D : ℕ) : Zsqrtd (-2)) = (D : Zsqrtd (-2)) := by
  ext <;> simp

private lemma norm_natCast_z2 (D : ℕ) : ((D : ℕ) : Zsqrtd (-2)).norm = (D : ℤ) ^ 2 := by
  rw [norm_zsqrtd_neg_two]
  simp

/-- Global `ℤ[√(-2)]` norm-split factorization: every divisor `D ∣ 2m² + 1` arises as the norm
    of an element `z ∈ ℤ[√(-2)]` dividing `1 + m√(-2)` whose conjugate `star z` divides
    `1 - m√(-2)`, with `z` and `star z` relatively prime. -/
@[ualbf_core_theorem]
theorem exists_zsqrtd_norm_split_of_dvd {D m : ℕ} (hdvd : D ∣ 2 * m ^ 2 + 1) :
    ∃ z : Zsqrtd (-2),
      z.norm = (D : ℤ) ∧
      z ∣ (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) ∧
      star z ∣ (⟨1, -(m : ℤ)⟩ : Zsqrtd (-2)) ∧
      IsRelPrime z (star z) := by
  set α : Zsqrtd (-2) := ⟨1, (m : ℤ)⟩
  set αbar : Zsqrtd (-2) := ⟨1, -(m : ℤ)⟩
  set d : Zsqrtd (-2) := (D : Zsqrtd (-2))
  have hstar_α : star α = αbar := by ext <;> simp [α, αbar]
  have hstar_αbar : star αbar = α := by ext <;> simp [α, αbar]
  have hd_dvd_prod : d ∣ α * αbar := by
    rw [one_add_mul_sqrtd_mul_conj m]
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : Zsqrtd (-2)), ?_⟩
    dsimp only [d]
    exact_mod_cast hk
  set z : Zsqrtd (-2) := EuclideanDomain.gcd d α
  set w : Zsqrtd (-2) := EuclideanDomain.gcd d αbar
  have hz_dvd_d : z ∣ d := EuclideanDomain.gcd_dvd_left d α
  have hz_dvd_α : z ∣ α := EuclideanDomain.gcd_dvd_right d α
  have hw_dvd_d : w ∣ d := EuclideanDomain.gcd_dvd_left d αbar
  have hw_dvd_αbar : w ∣ αbar := EuclideanDomain.gcd_dvd_right d αbar
  have hrel_α : IsRelPrime α αbar := coprime_one_add_sub_mul_sqrtd m
  have hrel_zw : IsRelPrime z w := fun u huz huw =>
    hrel_α (dvd_trans huz hz_dvd_α) (dvd_trans huw hw_dvd_αbar)
  have hzw_dvd_d : z * w ∣ d :=
    (isCoprime_of_isRelPrime_z2 hrel_zw).mul_dvd hz_dvd_d hw_dvd_d
  have hd_dvd_zw : d ∣ z * w := by
    have hz_bez := EuclideanDomain.gcd_eq_gcd_ab d α
    have hw_bez := EuclideanDomain.gcd_eq_gcd_ab d αbar
    have hexpand : z * w =
        d * (d * EuclideanDomain.gcdA d α * EuclideanDomain.gcdA d αbar +
             αbar * EuclideanDomain.gcdA d α * EuclideanDomain.gcdB d αbar +
             α * EuclideanDomain.gcdB d α * EuclideanDomain.gcdA d αbar) +
        (α * αbar) * (EuclideanDomain.gcdB d α * EuclideanDomain.gcdB d αbar) := by
      dsimp only [z, w]
      rw [hz_bez, hw_bez]
      ring
    rw [hexpand]
    exact dvd_add (dvd_mul_right d _) (dvd_mul_of_dvd_left hd_dvd_prod _)
  have hstar_d : star d = d := star_natCast_z2 D
  have hstar_z_dvd_w : star z ∣ w := by
    apply EuclideanDomain.dvd_gcd
    · rw [← hstar_d]
      exact star_dvd_star_z2 hz_dvd_d
    · rw [← hstar_α]
      exact star_dvd_star_z2 hz_dvd_α
  have hstar_w_dvd_z : star w ∣ z := by
    apply EuclideanDomain.dvd_gcd
    · rw [← hstar_d]
      exact star_dvd_star_z2 hw_dvd_d
    · rw [← hstar_αbar]
      exact star_dvd_star_z2 hw_dvd_αbar
  have hnorm_zw_dvd : (z * w).norm ∣ d.norm := by
    obtain ⟨c, hc⟩ := hzw_dvd_d
    exact ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have hnorm_d_dvd : d.norm ∣ (z * w).norm := by
    obtain ⟨c, hc⟩ := hd_dvd_zw
    exact ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have hnorm_prod : z.norm * w.norm = (D : ℤ) ^ 2 := by
    have h1 : (z * w).norm = d.norm :=
      Int.dvd_antisymm (norm_nonneg_z2 (z * w)) (norm_nonneg_z2 d) hnorm_zw_dvd hnorm_d_dvd
    rw [Zsqrtd.norm_mul, norm_natCast_z2] at h1
    exact h1
  have hnorm_eq : z.norm = w.norm := by
    have h1 : z.norm ∣ w.norm := by
      obtain ⟨c, hc⟩ := hstar_z_dvd_w
      refine ⟨c.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h
      exact h
    have h2 : w.norm ∣ z.norm := by
      obtain ⟨c, hc⟩ := hstar_w_dvd_z
      refine ⟨c.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h
      exact h
    exact Int.dvd_antisymm (norm_nonneg_z2 z) (norm_nonneg_z2 w) h1 h2
  have hz_norm : z.norm = (D : ℤ) := by
    rw [← hnorm_eq] at hnorm_prod
    have hzn : 0 ≤ z.norm := norm_nonneg_z2 z
    have hDn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
    nlinarith
  have hstar_z_dvd_αbar : star z ∣ αbar := by
    rw [← hstar_α]
    exact star_dvd_star_z2 hz_dvd_α
  have hrel_z_star : IsRelPrime z (star z) := fun u huz hus =>
    hrel_α (dvd_trans huz hz_dvd_α) (dvd_trans hus hstar_z_dvd_αbar)
  exact ⟨z, hz_norm, hz_dvd_α, hstar_z_dvd_αbar, hrel_z_star⟩

end NumberTheory.QuadFormNeg2
