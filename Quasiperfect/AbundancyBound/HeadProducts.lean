import Quasiperfect.AbundancyBound.Core

/-!
# Chunked Head Product Bounds (`T = 61` and `T = 251`)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Chunked Head Product Bounds for Sub-Partition Ceilings (`T = 61` and `T = 251`) -/

lemma head_product_bound_coprime3_ge11_61 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)),
      headFactor false p < 100035017 / 100000000 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)) =
      {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_7_61_tight :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)),
      headFactor true p < 10003762 / (10 : ℚ) ^ 7 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)) =
      {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_62_131 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131),
      headFactor true p < 10000050 / (10 : ℚ) ^ 7 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131) =
      {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma prime_Icc_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid < hi) :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo hi) =
      Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo mid) ∪
      Finset.filter (fun p => Nat.Prime p) (Finset.Icc (mid + 1) hi) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    by_cases hm : p ≤ mid
    · exact Or.inl ⟨⟨hlo, hm⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
  · rintro (⟨⟨hlo, hm⟩, hp⟩ | ⟨⟨hm, hhi⟩, hp⟩)
    · exact ⟨⟨hlo, by omega⟩, hp⟩
    · exact ⟨⟨by omega, hhi⟩, hp⟩

lemma prime_Icc_disjoint (lo mid hi : ℕ) :
    Disjoint
      (Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo mid))
      (Finset.filter (fun p => Nat.Prime p) (Finset.Icc (mid + 1) hi)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
  omega

lemma head_prod_pos (div3 : Bool) (lo hi : ℕ) :
    (0 : ℚ) < ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo hi), headFactor div3 p := by
  apply Finset.prod_pos
  intro p hp
  exact headFactor_pos div3 (Finset.mem_filter.mp hp).2

lemma prime_ge17_not_dvd_small {p : ℕ} (hp : Nat.Prime p) (h17 : p ≥ 17) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hmod
    have hdvd : _ ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

lemma headFactor_ge_one_of_ge2 (div3 : Bool) {p : ℕ} (hp : p ≥ 2) :
    (1 : ℚ) ≤ headFactor div3 p := by
  unfold headFactor
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := hp_gt1
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_le_pow_right₀ (le_of_lt hp_gt1) (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma head_prod_le_of_subset (div3 : Bool) {S T : Finset ℕ}
    (hsub : S ⊆ T) (hT : ∀ p ∈ T, p ≥ 2) :
    ∏ p ∈ S, headFactor div3 p ≤ ∏ p ∈ T, headFactor div3 p := by
  have h_eq : ∏ p ∈ T, headFactor div3 p =
      (∏ p ∈ T \ S, headFactor div3 p) * (∏ p ∈ S, headFactor div3 p) :=
    (Finset.prod_sdiff hsub).symm
  have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ T \ S, headFactor div3 p := by
    have h1 : (1 : ℚ) = ∏ _p ∈ T \ S, (1 : ℚ) := (Finset.prod_const_one).symm
    rw [h1]
    exact Finset.prod_le_prod (fun _ _ => by norm_num)
      (fun p hp => headFactor_ge_one_of_ge2 div3 (hT p (Finset.mem_sdiff.mp hp).1))
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, headFactor div3 p :=
    Finset.prod_pos (fun p hp => lt_of_lt_of_le (by norm_num)
      (headFactor_ge_one_of_ge2 div3 (hT p (hsub hp))))
  calc ∏ p ∈ S, headFactor div3 p
      = 1 * ∏ p ∈ S, headFactor div3 p := by ring
    _ ≤ (∏ p ∈ T \ S, headFactor div3 p) * (∏ p ∈ S, headFactor div3 p) :=
      mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)
    _ = ∏ p ∈ T, headFactor div3 p := h_eq.symm

lemma primes_132_167_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167) ⊆
      {137, 139, 149, 151, 157, 163, 167} := by
  have hdec : ∀ p ∈ Finset.Icc 132 167,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

lemma primes_168_199_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199) ⊆
      {173, 179, 181, 191, 193, 197, 199} := by
  have hdec : ∀ p ∈ Finset.Icc 168 199,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

lemma primes_200_229_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229) ⊆
      {211, 223, 227, 229} := by
  have hdec : ∀ p ∈ Finset.Icc 200 229,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({211, 223, 227, 229} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

lemma primes_230_251_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251) ⊆
      {233, 239, 241, 251} := by
  have hdec : ∀ p ∈ Finset.Icc 230 251,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({233, 239, 241, 251} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

lemma head_product_bound_div3_132_167 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167),
      headFactor true p < 100000061 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_132_167_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_168_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199),
      headFactor true p < 100000015 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_168_199_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_132_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199),
      headFactor true p < 100000077 / 100000000 := by
  rw [prime_Icc_split 132 167 199 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 167 199)]
  have h := mul_lt_mul head_product_bound_div3_132_167
    (le_of_lt head_product_bound_div3_168_199) (head_prod_pos true 168 199) (by norm_num)
  exact lt_trans h (by norm_num)

lemma head_product_bound_div3_200_229 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229),
      headFactor true p < 100000001 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_200_229_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_230_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251),
      headFactor true p < 100000016 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_230_251_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3_200_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251),
      headFactor true p < 100000018 / 100000000 := by
  rw [prime_Icc_split 200 229 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 200 229 251)]
  have h := mul_lt_mul head_product_bound_div3_200_229
    (le_of_lt head_product_bound_div3_230_251) (head_prod_pos true 230 251) (by norm_num)
  exact lt_trans h (by norm_num)

lemma head_product_bound_coprime3_62_131 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131),
      headFactor false p < 100001201 / 100000000 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131) =
      {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_coprime3_132_167 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167),
      headFactor false p < 100000090 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_132_167_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_coprime3_168_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199),
      headFactor false p < 100000041 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_168_199_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_coprime3_132_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199),
      headFactor false p < 100000132 / 100000000 := by
  rw [prime_Icc_split 132 167 199 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 167 199)]
  have h := mul_lt_mul head_product_bound_coprime3_132_167
    (le_of_lt head_product_bound_coprime3_168_199) (head_prod_pos false 168 199) (by norm_num)
  exact lt_trans h (by norm_num)

lemma head_product_bound_coprime3_200_229 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229),
      headFactor false p < 100000010 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_200_229_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_coprime3_230_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251),
      headFactor false p < 100000023 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_230_251_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_coprime3_200_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251),
      headFactor false p < 100000034 / 100000000 := by
  rw [prime_Icc_split 200 229 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 200 229 251)]
  have h := mul_lt_mul head_product_bound_coprime3_200_229
    (le_of_lt head_product_bound_coprime3_230_251) (head_prod_pos false 230 251) (by norm_num)
  exact lt_trans h (by norm_num)

lemma head_product_bound_div3_7_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251),
      headFactor true p < 10003824 / (10 : ℚ) ^ 7 := by
  rw [prime_Icc_split 7 (60 + 1) 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 7 (60 + 1) 251),
    prime_Icc_split 62 131 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 62 131 251),
    prime_Icc_split 132 199 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 199 251)]
  have h1 := head_product_bound_div3_7_61_tight
  have h2 := head_product_bound_div3_62_131
  have h3 := head_product_bound_div3_132_199
  have h4 := head_product_bound_div3_200_251
  have hp2 := head_prod_pos true 62 131
  have hp3 := head_prod_pos true 132 199
  have hp4 := head_prod_pos true 200 251
  have h34 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p) <
      (100000077 / 100000000 : ℚ) * (100000018 / 100000000) :=
    mul_lt_mul h3 (le_of_lt h4) hp4 (by norm_num)
  have h234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p)) <
      (10000050 / (10 : ℚ) ^ 7) * ((100000077 / 100000000) * (100000018 / 100000000)) :=
    mul_lt_mul h2 (le_of_lt h34) (mul_pos hp3 hp4) (by norm_num)
  have h1234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p))) <
      (10003762 / (10 : ℚ) ^ 7) *
      ((10000050 / (10 : ℚ) ^ 7) * ((100000077 / 100000000) * (100000018 / 100000000))) :=
    mul_lt_mul h1 (le_of_lt h234) (mul_pos hp2 (mul_pos hp3 hp4)) (by norm_num)
  exact lt_trans h1234 (by norm_num)

lemma head_product_bound_coprime3_11_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 251),
      headFactor false p < 100036385 / 100000000 := by
  rw [prime_Icc_split 11 (60 + 1) 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 11 (60 + 1) 251),
    prime_Icc_split 62 131 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 62 131 251),
    prime_Icc_split 132 199 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 199 251)]
  have h1 := head_product_bound_coprime3_ge11_61
  have h2 := head_product_bound_coprime3_62_131
  have h3 := head_product_bound_coprime3_132_199
  have h4 := head_product_bound_coprime3_200_251
  have hp2 := head_prod_pos false 62 131
  have hp3 := head_prod_pos false 132 199
  have hp4 := head_prod_pos false 200 251
  have h34 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p) <
      (100000132 / 100000000 : ℚ) * (100000034 / 100000000) :=
    mul_lt_mul h3 (le_of_lt h4) hp4 (by norm_num)
  have h234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p)) <
      (100001201 / 100000000 : ℚ) * ((100000132 / 100000000) * (100000034 / 100000000)) :=
    mul_lt_mul h2 (le_of_lt h34) (mul_pos hp3 hp4) (by norm_num)
  have h1234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p))) <
      (100035017 / 100000000 : ℚ) *
      ((100001201 / 100000000) * ((100000132 / 100000000) * (100000034 / 100000000))) :=
    mul_lt_mul h1 (le_of_lt h234) (mul_pos hp2 (mul_pos hp3 hp4)) (by norm_num)
  exact lt_trans h1234 (by norm_num)

/-- Helper: every quasiperfect number satisfies `N > 1`. -/
lemma abundancy_qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : N > 1 := by
  by_contra hle; push Not at hle
  have hp_cases : N = 0 ∨ N = 1 := by omega
  rcases hp_cases with rfl | rfl
  · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2
    revert h_eq; decide
  · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2
    revert h_eq; decide

/-- Helper: the full correction-factor product over `N.primeFactors` is strictly positive. -/
lemma full_correction_factor_pos {N : ℕ} :
    0 < ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
  apply Finset.prod_pos
  intro p hp
  exact correction_factor_pos (Nat.mem_primeFactors.mp hp).1


end UALBF.QPN.AbundancyBound
