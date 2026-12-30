import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.DiophantinePower

/-!
# Quadratic Form `2m² + 1` and `ℤ[√(-2)]` Norm-Split Congruence Pinning

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `Quasiperfect.*`:

- `one_add_mul_sqrtd_mul_conj`: `((1 + m√(-2)) * (1 - m√(-2))) = 2m² + 1` in `Zsqrtd (-2)`.
- `coprime_one_add_sub_mul_sqrtd`: `IsRelPrime (1 + m√(-2)) (1 - m√(-2))` in `Zsqrtd (-2)`.
- `exists_zsqrtd_norm_split_of_dvd`: any divisor `D ∣ 2m² + 1` splits globally in `ℤ[√(-2)]`
  as `D = z.norm` with `z ∣ 1 + m√(-2)`, `star z ∣ 1 - m√(-2)`, and `IsRelPrime z (star z)`.
- `card_quadFormNeg2Residues_prime_pow_le_two`: for any odd prime `q` and `e ≥ 1`,
  `2r² + 1 ≡ 0 (mod q^e)` has at most `2` solutions modulo `q^e`.
- `card_quadFormNeg2Residues_le_two_pow_omega`: for any odd `D`, the pinned residue set
  `quadFormNeg2Residues D = {r < D | D ∣ 2r² + 1}` has cardinality at most `2 ^ ω(D)`.
- `card_quadFormNeg2MultiplierResidues_le_two_pow_omega`: for any odd `D` coprime to `m₀`,
  the multiplier residue set `quadFormNeg2MultiplierResidues m₀ D = {r < D | D ∣ 2(m₀ r)² + 1}`
  has cardinality at most `2 ^ ω(D)`.
-/

namespace NumberTheory.QuadFormNeg2

open NumberTheory.DiophantinePower

/-! ### Part 1: Factorization and Coprimality in `Zsqrtd (-2)` -/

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

/-! ### Part 2: Residue Pinning Modulo `D` (`≤ 2 ^ ω(D)` Classes) -/

/-- The finite set of residues `r < D` satisfying `D ∣ 2r² + 1`. -/
def quadFormNeg2Residues (D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun r => D ∣ 2 * r ^ 2 + 1)

/-- The finite set of multiplier residues `r < D` satisfying `D ∣ 2(m₀ r)² + 1`. -/
def quadFormNeg2MultiplierResidues (m₀ D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun r => D ∣ 2 * (m₀ * r) ^ 2 + 1)

private lemma dvd_two_mul_sq_add_one_iff_mod {D m : ℕ} :
    D ∣ 2 * m ^ 2 + 1 ↔ D ∣ 2 * (m % D) ^ 2 + 1 := by
  have hmod : (2 * m ^ 2 + 1) % D = (2 * (m % D) ^ 2 + 1) % D := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    simp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

/-- If `D > 0` and `D ∣ 2m² + 1`, then `m % D ∈ quadFormNeg2Residues D`. -/
@[ualbf_core_theorem]
theorem mem_quadFormNeg2Residues_of_dvd {D m : ℕ} (hD : 0 < D) (hdvd : D ∣ 2 * m ^ 2 + 1) :
    m % D ∈ quadFormNeg2Residues D := by
  rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.mod_lt m hD, dvd_two_mul_sq_add_one_iff_mod.mp hdvd⟩

/-- If `D > 0` and `D ∣ 2(m₀ m₁)² + 1`, then `m₁ % D ∈ quadFormNeg2MultiplierResidues m₀ D`. -/
@[ualbf_core_theorem]
theorem mem_quadFormNeg2MultiplierResidues_of_dvd {D m₀ m₁ : ℕ} (hD : 0 < D)
    (hdvd : D ∣ 2 * (m₀ * m₁) ^ 2 + 1) :
    m₁ % D ∈ quadFormNeg2MultiplierResidues m₀ D := by
  rw [quadFormNeg2MultiplierResidues, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt m₁ hD, ?_⟩
  have hmod : (2 * (m₀ * m₁) ^ 2 + 1) % D = (2 * (m₀ * (m₁ % D)) ^ 2 + 1) % D := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mul_mod m₀ m₁]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mul_mod m₀ (m₁ % D)]
    simp
  rw [Nat.dvd_iff_mod_eq_zero, ← hmod, ← Nat.dvd_iff_mod_eq_zero]
  exact hdvd

private lemma not_dvd_of_dvd_two_mul_sq_add_one {q r : ℕ} (hq : q.Prime)
    (hdvd : q ∣ 2 * r ^ 2 + 1) : ¬ (q ∣ r) := by
  intro hqr
  have h1 : q ∣ 2 * r ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqr (by decide : 2 ≠ 0)) 2
  have h2 : q ∣ (2 * r ^ 2 + 1) - 2 * r ^ 2 := Nat.dvd_sub hdvd h1
  rw [Nat.add_sub_cancel_left] at h2
  exact hq.not_dvd_one h2

private lemma int_coprime_prime_pow_of_not_dvd {q e : ℕ} {x : ℤ}
    (hq : q.Prime) (hndvd : ¬ ((q : ℤ) ∣ x)) :
    IsCoprime ((q ^ e : ℕ) : ℤ) x := by
  have hq_nat : ¬ (q ∣ x.natAbs) := fun h => hndvd (Int.ofNat_dvd_left.mpr h)
  have hcop_nat : Nat.Coprime (q ^ e) x.natAbs :=
    (hq.coprime_iff_not_dvd.mpr hq_nat).pow_left e
  have hcop_int : IsCoprime ((q ^ e : ℕ) : ℤ) (x.natAbs : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_nat
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]
    exact hcop_int
  · rw [hx]
    exact hcop_int.neg_right

/-- Prime-power pinning bound: for any odd prime `q` and `e ≥ 1`, there are at most `2`
    residues modulo `q^e` solving `2r² + 1 ≡ 0 (mod q^e)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_prime_pow_le_two {q e : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e) :
    (quadFormNeg2Residues (q ^ e)).card ≤ 2 := by
  by_cases hne : (quadFormNeg2Residues (q ^ e)).Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    have hr₀_lt : r₀ < q ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr₀).1
    have hr₀_dvd : q ^ e ∣ 2 * r₀ ^ 2 + 1 := (Finset.mem_filter.mp hr₀).2
    have hq_dvd_qe : q ∣ q ^ e := dvd_pow_self q (by omega)
    have hq_ndvd_r₀ : ¬ (q ∣ r₀) :=
      not_dvd_of_dvd_two_mul_sq_add_one hq (dvd_trans hq_dvd_qe hr₀_dvd)
    have hsub : quadFormNeg2Residues (q ^ e) ⊆ ({r₀, q ^ e - r₀} : Finset ℕ) := by
      intro r hr
      have hr_lt : r < q ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_dvd : q ^ e ∣ 2 * r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
      have hq_ndvd_r : ¬ (q ∣ r) :=
        not_dvd_of_dvd_two_mul_sq_add_one hq (dvd_trans hq_dvd_qe hr_dvd)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => hq_ndvd_r (h0 ▸ dvd_zero q))
      have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero (fun h0 => hq_ndvd_r₀ (h0 ▸ dvd_zero q))
      have hdiff_z : ((q ^ e : ℕ) : ℤ) ∣ 2 * (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by
        have h1 : ((q ^ e : ℕ) : ℤ) ∣ 2 * (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr_dvd
        have h2 : ((q ^ e : ℕ) : ℤ) ∣ 2 * (r₀ : ℤ) ^ 2 + 1 := by exact_mod_cast hr₀_dvd
        have h3 := dvd_sub h1 h2
        have hring : (2 * (r : ℤ) ^ 2 + 1) - (2 * (r₀ : ℤ) ^ 2 + 1) =
            2 * (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by ring
        rwa [hring] at h3
      have hcop2 : IsCoprime ((q ^ e : ℕ) : ℤ) (2 : ℤ) := by
        have hq2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).mpr (fun h => by
          have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h
          have hge := hq.two_le
          omega)
        exact Nat.isCoprime_iff_coprime.mpr (hq2.pow_left e)
      have hprod_z : ((q ^ e : ℕ) : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) :=
        hcop2.dvd_of_dvd_mul_left hdiff_z
      have hnot_both : ¬ ((q : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) ∧ (q : ℤ) ∣ (r : ℤ) + (r₀ : ℤ)) := by
        rintro ⟨hsub_q, hadd_q⟩
        have h2r : (q : ℤ) ∣ 2 * (r : ℤ) := by
          have h := dvd_add hsub_q hadd_q
          have hring : ((r : ℤ) - (r₀ : ℤ)) + ((r : ℤ) + (r₀ : ℤ)) = 2 * (r : ℤ) := by ring
          rwa [hring] at h
        have hcop_q2 : IsCoprime (q : ℤ) (2 : ℤ) := by
          have hq2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).mpr (fun h => by
            have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h
            have hge := hq.two_le
            omega)
          exact Nat.isCoprime_iff_coprime.mpr hq2
        have hqr_z : (q : ℤ) ∣ (r : ℤ) := hcop_q2.dvd_of_dvd_mul_left h2r
        exact hq_ndvd_r (Int.ofNat_dvd.mp hqr_z)
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hr_lt_z : (r : ℤ) < ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hr_lt
      have hr₀_lt_z : (r₀ : ℤ) < ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hr₀_lt
      have hr_pos_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
      have hr₀_pos_z : (0 : ℤ) < (r₀ : ℤ) := by exact_mod_cast hr₀_pos
      by_cases h1 : (q : ℤ) ∣ (r : ℤ) - (r₀ : ℤ)
      · have hnd2 : ¬ ((q : ℤ) ∣ (r : ℤ) + (r₀ : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
        have hdvd_sub : ((q ^ e : ℕ) : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) :=
          (int_coprime_prime_pow_of_not_dvd hq hnd2).dvd_of_dvd_mul_right hprod_z
        obtain ⟨k, hk⟩ := hdvd_sub
        left
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      · have hdvd_add : ((q ^ e : ℕ) : ℤ) ∣ (r : ℤ) + (r₀ : ℤ) :=
          (int_coprime_prime_pow_of_not_dvd hq h1).dvd_of_dvd_mul_left hprod_z
        obtain ⟨k, hk⟩ := hdvd_add
        right
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
    calc
      (quadFormNeg2Residues (q ^ e)).card ≤ ({r₀, q ^ e - r₀} : Finset ℕ).card :=
        Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Chinese Remainder Theorem multiplicativity for `quadFormNeg2Residues`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (quadFormNeg2Residues (a * b)).card =
      (quadFormNeg2Residues a).card * (quadFormNeg2Residues b).card := by
  have hbij : (quadFormNeg2Residues (a * b)).card =
      (quadFormNeg2Residues a ×ˢ quadFormNeg2Residues b).card := by
    refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
    · intro r hr
      have hdvd : a * b ∣ 2 * r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_product.mpr
        ⟨mem_quadFormNeg2Residues_of_dvd ha (dvd_trans (dvd_mul_right a b) hdvd),
         mem_quadFormNeg2Residues_of_dvd hb (dvd_trans (dvd_mul_left b a) hdvd)⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have hr₁_lt : r₁ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr₂_lt : r₂ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmod_a : r₁ ≡ r₂ [MOD a] := congrArg Prod.fst h
      have hmod_b : r₁ ≡ r₂ [MOD b] := congrArg Prod.snd h
      have hmod_ab : r₁ ≡ r₂ [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_a, hmod_b⟩
      change r₁ % (a * b) = r₂ % (a * b) at hmod_ab
      rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmod_ab
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hp1_lt : p.1 < a := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
      have hp2_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      have hp1_dvd : a ∣ 2 * p.1 ^ 2 + 1 := (Finset.mem_filter.mp hp1).2
      have hp2_dvd : b ∣ 2 * p.2 ^ 2 + 1 := (Finset.mem_filter.mp hp2).2
      let crt := Nat.chineseRemainder hcop p.1 p.2
      set x := crt.val % (a * b)
      have hx_a : x % a = p.1 := by
        rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_right a b)]
        exact Eq.trans crt.property.1 (Nat.mod_eq_of_lt hp1_lt)
      have hx_b : x % b = p.2 := by
        rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_left b a)]
        exact Eq.trans crt.property.2 (Nat.mod_eq_of_lt hp2_lt)
      refine ⟨x, ?_, ?_⟩
      · rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos ha hb), ?_⟩
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact dvd_two_mul_sq_add_one_iff_mod.mpr (hx_a ▸ hp1_dvd)
        · exact dvd_two_mul_sq_add_one_iff_mod.mpr (hx_b ▸ hp2_dvd)
      · exact Prod.ext hx_a hx_b
  rw [hbij, Finset.card_product]

/-- Global norm-split residue pinning bound: for every odd `D : ℕ`, the set of residues
    `r < D` satisfying `D ∣ 2r² + 1` has cardinality at most `2 ^ ω(D)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_le_two_pow_omega :
    ∀ D : ℕ, Odd D → (quadFormNeg2Residues D).card ≤ 2 ^ D.primeFactors.card := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hodd
    have hD_pos : 0 < D := by rcases hodd with ⟨k, rfl⟩; omega
    by_cases hD1 : D = 1
    · subst hD1
      have h1 : quadFormNeg2Residues 1 = {0} := by decide
      rw [h1]
      simp
    · set p := D.minFac
      have hp : p.Prime := Nat.minFac_prime hD1
      have hp_dvd : p ∣ D := Nat.minFac_dvd D
      have hp_odd : p ≠ 2 := by
        intro hp2
        rw [hp2] at hp_dvd
        rcases hodd with ⟨k, hk⟩
        rcases hp_dvd with ⟨c, hc⟩
        omega
      set e := D.factorization p
      have he_pos : 1 ≤ e := by
        have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hD_pos.ne'⟩
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
      set D' := D / p ^ e
      have hpe_dvd : p ^ e ∣ D := Nat.ordProj_dvd D p
      have hD_eq : D = p ^ e * D' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hD'_pos : 0 < D' := Nat.div_pos (Nat.le_of_dvd hD_pos hpe_dvd) (Nat.pow_pos hp.pos)
      have hndvd_p : ¬ (p ∣ D') := by
        intro hpd'
        have hpow1 : p ^ (e + 1) ∣ D := by
          rw [hD_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpd'
        have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hD_pos.ne').mp hpow1
        omega
      have hcop : Nat.Coprime (p ^ e) D' := (hp.coprime_iff_not_dvd.mpr hndvd_p).pow_left e
      have hodd' : Odd D' := by
        rcases Nat.even_or_odd D' with ⟨c, hc⟩ | hodd'
        · exfalso
          have h2 : 2 ∣ D' := ⟨c, by omega⟩
          have h2D : 2 ∣ D := dvd_trans h2 ⟨p ^ e, by rw [hD_eq, mul_comm]⟩
          rcases hodd with ⟨k, hk⟩
          rcases h2D with ⟨t, ht⟩
          omega
        · exact hodd'
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hD'_lt : D' < D := by
        calc D' = 1 * D' := (one_mul D').symm
          _ < p ^ e * D' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hD'_pos
          _ = D := hD_eq.symm
      have hcard_pf : D.primeFactors.card = D'.primeFactors.card + 1 := by
        have hpf_eq : D.primeFactors = (p ^ e).primeFactors ∪ D'.primeFactors := by
          rw [hD_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hD'_pos.ne']
        have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
        have hp_not_mem : p ∉ D'.primeFactors := fun hmem =>
          hndvd_p (Nat.mem_primeFactors.mp hmem).2.1
        rw [hpf_eq, hpf_pe, Finset.singleton_union, Finset.card_insert_of_notMem hp_not_mem]
      calc
        (quadFormNeg2Residues D).card
          = (quadFormNeg2Residues (p ^ e * D')).card := by rw [← hD_eq]
        _ = (quadFormNeg2Residues (p ^ e)).card * (quadFormNeg2Residues D').card :=
            card_quadFormNeg2Residues_mul (Nat.pow_pos hp.pos) hD'_pos hcop
        _ ≤ 2 * 2 ^ D'.primeFactors.card :=
            Nat.mul_le_mul (card_quadFormNeg2Residues_prime_pow_le_two hp hp_odd he_pos)
              (ih D' hD'_lt hodd')
        _ = 2 ^ (D'.primeFactors.card + 1) := by rw [pow_succ']
        _ = 2 ^ D.primeFactors.card := by rw [hcard_pf]

/-- When `Nat.Coprime m₀ D` and `D > 0`, multiplying by `m₀` mod `D` bijects
    `quadFormNeg2MultiplierResidues m₀ D` onto `quadFormNeg2Residues D`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2MultiplierResidues_eq {m₀ D : ℕ} (hD : 0 < D) (hcop : Nat.Coprime m₀ D) :
    (quadFormNeg2MultiplierResidues m₀ D).card = (quadFormNeg2Residues D).card := by
  haveI : NeZero D := ⟨hD.ne'⟩
  refine Finset.card_bij (fun r _ => (m₀ * r) % D) ?_ ?_ ?_
  · intro r hr
    exact mem_quadFormNeg2Residues_of_dvd hD (Finset.mem_filter.mp hr).2
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁_lt : r₁ < D := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < D := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod : m₀ * r₁ ≡ m₀ * r₂ [MOD D] := h
    have hcancel : r₁ ≡ r₂ [MOD D] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    change r₁ % D = r₂ % D at hcancel
    rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hcancel
  · intro s hs
    have hs_lt : s < D := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_dvd : D ∣ 2 * s ^ 2 + 1 := (Finset.mem_filter.mp hs).2
    let inv : ZMod D := (m₀ : ZMod D)⁻¹
    let r := (inv * (s : ZMod D)).val
    have hr_lt : r < D := ZMod.val_lt _
    have hu : IsUnit (m₀ : ZMod D) := (ZMod.isUnit_iff_coprime m₀ D).mpr hcop
    have hmr_zmod : ((m₀ * r : ℕ) : ZMod D) = (s : ZMod D) := by
      push_cast
      rw [show (r : ZMod D) = inv * (s : ZMod D) from ZMod.natCast_zmod_val _]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
    have hmr_mod : (m₀ * r) % D = s := by
      have hval := congr_arg ZMod.val hmr_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt] at hval
      exact hval
    refine ⟨r, ?_, hmr_mod⟩
    rw [quadFormNeg2MultiplierResidues, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr_lt, dvd_two_mul_sq_add_one_iff_mod.mpr (hmr_mod ▸ hs_dvd)⟩

/-- Norm-split multiplier pinning bound: for any odd `D` coprime to `m₀`, the set of
    multiplier residues `r < D` solving `D ∣ 2(m₀ r)² + 1` has cardinality at most `2 ^ ω(D)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2MultiplierResidues_le_two_pow_omega {m₀ D : ℕ}
    (hodd : Odd D) (hcop : Nat.Coprime m₀ D) :
    (quadFormNeg2MultiplierResidues m₀ D).card ≤ 2 ^ D.primeFactors.card := by
  have hD : 0 < D := by rcases hodd with ⟨k, rfl⟩; omega
  rw [card_quadFormNeg2MultiplierResidues_eq hD hcop]
  exact card_quadFormNeg2Residues_le_two_pow_omega D hodd

/-- Pure lower-bound extraction from pinned multiplier residues: if `D > 0`, `D ∣ 2(m₀ m₁)² + 1`,
    and every residue in `quadFormNeg2MultiplierResidues m₀ D` is at least `rMin`, then
    `rMin ≤ m₁` and `m₀ ^ 2 * rMin ^ 2 ≤ m₀ ^ 2 * m₁ ^ 2`. -/
@[ualbf_core_theorem]
theorem sq_mul_le_of_min_multiplier_residue {D m₀ m₁ rMin : ℕ}
    (hD : 0 < D) (hdvd : D ∣ 2 * (m₀ * m₁) ^ 2 + 1)
    (hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m₀ D, rMin ≤ r) :
    rMin ≤ m₁ ∧ m₀ ^ 2 * rMin ^ 2 ≤ m₀ ^ 2 * m₁ ^ 2 := by
  have hmem := mem_quadFormNeg2MultiplierResidues_of_dvd hD hdvd
  have hle_mod : rMin ≤ m₁ % D := hmin (m₁ % D) hmem
  have hle : rMin ≤ m₁ := le_trans hle_mod (Nat.mod_le m₁ D)
  exact ⟨hle, Nat.mul_le_mul_left (m₀ ^ 2) (Nat.pow_le_pow_left hle 2)⟩

end NumberTheory.QuadFormNeg2
