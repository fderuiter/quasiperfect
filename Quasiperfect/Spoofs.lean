import NumberTheory.Attributes
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasiperfect Spoof Factorizations and Litmus Barrier Theorems

Pure-kernel Lean 4 litmus barrier separating purely multiplicative divisor-sum
arguments from primality-dependent quasiperfect exclusions:
1. Core definitions: `GeneralizedFactorization`, `spoofVal`, `spoofFactorSigma`,
   `spoofSigma`, and `IsQuasiperfectSpoof` (`|b| ≥ 2`, `e ≥ 1`).
2. Even family & Cattaneo barrier: `spoof_even_family` (`[(2, k), (2^(k+1) - 2, 1)]`)
   and `spoof_cattaneo_multiplicativity_barrier` (`N = 4` via `[(2, 1), (2, 1)]`).
3. Odd parity conservation: `spoof_odd_all_even_exp`, `spoof_odd_is_square`,
   and `spoof_odd_sigma_mod_16` (positive and negative odd bases).
4. Unconditional low-factor odd-square exclusions: `spoof_no_two_factor_odd`
   (`|b_i| ≥ 3`) and `spoof_no_three_factor_pos_odd` (`3 ≤ b₁ ≤ b₂ ≤ b₃`).
Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.Spoofs

/-- A generalized (spoof) factorization is a list of `(base, exponent)` pairs
    over `ℤ × ℕ`, allowing composite, repeated, or negative bases. -/
abbrev GeneralizedFactorization := List (ℤ × ℕ)

/-- Value represented by a generalized factorization: `∏ (b, e) ∈ F, b ^ e`. -/
def spoofVal : GeneralizedFactorization → ℤ
  | [] => 1
  | (b, e) :: rest => b ^ e * spoofVal rest

/-- Geometric divisor-sum factor `∑_{j=0}^{e} b^j` for a single base-exponent pair. -/
def spoofFactorSigma (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => spoofFactorSigma b e + b ^ (e + 1)

/-- Formal multiplicative divisor sum `∏ (b, e) ∈ F, ∑_{j=0}^{e} b^j`. -/
def spoofSigma : GeneralizedFactorization → ℤ
  | [] => 1
  | (b, e) :: rest => spoofFactorSigma b e * spoofSigma rest

/-- A generalized factorization is a quasiperfect spoof if every factor has
    `|b| ≥ 2` and `e ≥ 1` (excluding unit artifacts `b = ±1`), its value is
    strictly positive, and `spoofSigma F = 2 * spoofVal F + 1`. -/
def IsQuasiperfectSpoof (F : GeneralizedFactorization) : Prop :=
  (∀ p ∈ F, 2 ≤ p.1.natAbs ∧ 1 ≤ p.2) ∧ 0 < spoofVal F ∧ spoofSigma F = 2 * spoofVal F + 1

/-! ## Algebraic and Parity Helpers -/

private lemma geom_identity (b : ℤ) : ∀ e : ℕ,
    (b - 1) * spoofFactorSigma b e = b ^ (e + 1) - 1
  | 0 => by simp [spoofFactorSigma]
  | e + 1 => by
    simp only [spoofFactorSigma]
    have ih := geom_identity b e
    rw [mul_add, ih]; ring

private lemma spoofFactorSigma_two (k : ℕ) : spoofFactorSigma 2 k = 2 ^ (k + 1) - 1 := by
  have h := geom_identity 2 k; linarith

private lemma odd_iff_emod_two (x : ℤ) : Odd x ↔ x % 2 = 1 :=
  ⟨fun ⟨k, hk⟩ => by omega, fun h => ⟨x / 2, by omega⟩⟩

private lemma odd_pow_int {b : ℤ} (hb : Odd b) : ∀ e : ℕ, Odd (b ^ e)
  | 0 => ⟨0, by norm_num⟩
  | e + 1 => by rw [pow_succ]; exact (odd_pow_int hb e).mul hb

private lemma spoofFactorSigma_mod_two {b : ℤ} (hb : Odd b) :
    ∀ e : ℕ, spoofFactorSigma b e % 2 = ((e + 1 : ℕ) : ℤ) % 2
  | 0 => by simp [spoofFactorSigma]
  | e + 1 => by
    simp only [spoofFactorSigma]
    have ih := spoofFactorSigma_mod_two hb e
    have hp : (b ^ (e + 1)) % 2 = 1 := (odd_iff_emod_two _).mp (odd_pow_int hb (e + 1))
    omega

private lemma odd_mul_iff_int {a b : ℤ} : Odd (a * b) ↔ Odd a ∧ Odd b := by
  rw [odd_iff_emod_two, odd_iff_emod_two, odd_iff_emod_two]
  have h : (a * b) % 2 = (a % 2 * (b % 2)) % 2 := Int.mul_emod a b 2
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp [h, ha, hb]

private lemma odd_spoofSigma_imp_all_even_exp :
    ∀ (F : GeneralizedFactorization),
      (∀ p ∈ F, Odd p.1) → Odd (spoofSigma F) → ∀ p ∈ F, Even p.2
  | [], _, _, _, hp => nomatch hp
  | (b, e) :: rest, hodd, hsig, p, hp => by
    simp only [spoofSigma] at hsig
    have ⟨hs_head, hs_rest⟩ := odd_mul_iff_int.mp hsig
    have hb_odd : Odd b := hodd (b, e) (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hmod := spoofFactorSigma_mod_two hb_odd e
      have hs1 : spoofFactorSigma b e % 2 = 1 := (odd_iff_emod_two _).mp hs_head
      exact ⟨e / 2, by omega⟩
    · exact odd_spoofSigma_imp_all_even_exp rest
        (fun q hq => hodd q (List.mem_cons_of_mem _ hq)) hs_rest p hmem

private lemma spoofVal_odd_of_odd_bases :
    ∀ (F : GeneralizedFactorization), (∀ p ∈ F, Odd p.1) → Odd (spoofVal F)
  | [], _ => ⟨0, by simp [spoofVal]⟩
  | (b, e) :: rest, hodd => by
    simp only [spoofVal]
    exact (odd_pow_int (hodd (b, e) (List.mem_cons_self ..)) e).mul
      (spoofVal_odd_of_odd_bases rest (fun q hq => hodd q (List.mem_cons_of_mem _ hq)))

private lemma spoofVal_is_square_of_even_exp :
    ∀ (F : GeneralizedFactorization), (∀ p ∈ F, Even p.2) → ∃ m : ℤ, spoofVal F = m ^ 2
  | [], _ => ⟨1, by simp [spoofVal]⟩
  | (b, e) :: rest, heven => by
    have ⟨k, hk⟩ := heven (b, e) (List.mem_cons_self ..)
    dsimp only at hk
    have ⟨r, hr⟩ :=
      spoofVal_is_square_of_even_exp rest (fun q hq => heven q (List.mem_cons_of_mem _ hq))
    refine ⟨b ^ k * r, ?_⟩
    simp only [spoofVal, hr, hk]
    rw [pow_add]; ring

/-! ## Infinite Even Spoof Family and Cattaneo Multiplicativity Barrier -/

/-- Infinite family of even quasiperfect spoofs: for every `k ≥ 1`,
    `F_k = [(2, k), (2^(k+1) - 2, 1)]` satisfies `IsQuasiperfectSpoof`. -/
@[ualbf_core_theorem]
theorem spoof_even_family (k : ℕ) (hk : 1 ≤ k) :
    IsQuasiperfectSpoof [(2, k), ((2 : ℤ) ^ (k + 1) - 2, 1)] := by
  have hpow_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (k + 1) :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 2 ≤ k + 1))
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, hk⟩
    · exact ⟨by omega, le_rfl⟩
  · simp only [spoofVal, mul_one, pow_one]; nlinarith
  · simp only [spoofSigma, spoofVal, mul_one, spoofFactorSigma_two, spoofFactorSigma,
      Nat.zero_add, pow_one]
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
    nlinarith

/-- Cattaneo multiplicativity barrier: relaxing primality and coprimality to
    generalized factorizations admits the even perfect square `N = 4` via
    `[(2, 1), (2, 1)]`. -/
@[ualbf_core_theorem]
theorem spoof_cattaneo_multiplicativity_barrier :
    IsQuasiperfectSpoof [(2, 1), (2, 1)] ∧
    spoofVal [(2, 1), (2, 1)] = 4 ∧
    Even (spoofVal [(2, 1), (2, 1)]) ∧
    ∃ m : ℤ, spoofVal [(2, 1), (2, 1)] = m ^ 2 := by
  have hfam := spoof_even_family 1 le_rfl
  norm_num at hfam
  exact ⟨hfam, by decide, ⟨2, by decide⟩, ⟨2, by decide⟩⟩

/-! ## Odd-Spoof Parity Conservation Theorems -/

/-- Every factor in an all-odd-base quasiperfect spoof (positive or negative
    bases) has an even exponent. -/
@[ualbf_core_theorem]
theorem spoof_odd_all_even_exp {F : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof F) (h_odd : ∀ p ∈ F, Odd p.1) :
    ∀ p ∈ F, Even p.2 :=
  odd_spoofSigma_imp_all_even_exp F h_odd ⟨spoofVal F, h_spoof.2.2⟩

/-- Any all-odd-base quasiperfect spoof has an odd perfect-square value. -/
@[ualbf_core_theorem]
theorem spoof_odd_is_square {F : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof F) (h_odd : ∀ p ∈ F, Odd p.1) :
    Odd (spoofVal F) ∧ ∃ m : ℤ, spoofVal F = m ^ 2 :=
  ⟨spoofVal_odd_of_odd_bases F h_odd,
   spoofVal_is_square_of_even_exp F (spoof_odd_all_even_exp h_spoof h_odd)⟩

/-- Any all-odd-base quasiperfect spoof satisfies `spoofSigma F ≡ 3 (mod 16)`,
    matching `qpn_sigma_mod_16`. -/
@[ualbf_core_theorem]
theorem spoof_odd_sigma_mod_16 {F : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof F) (h_odd : ∀ p ∈ F, Odd p.1) :
    spoofSigma F % 16 = 3 := by
  obtain ⟨hval_odd, m, hm⟩ := spoof_odd_is_square h_spoof h_odd
  have hm_odd : m % 2 = 1 := by
    have h1 : (m ^ 2) % 2 = 1 := by rw [← hm]; exact (odd_iff_emod_two _).mp hval_odd
    rcases Int.emod_two_eq_zero_or_one m with h2 | h2
    · exfalso; have : (m ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, h2]; norm_num
      omega
    · exact h2
  have hmod8 : spoofVal F % 8 = 1 := by
    rw [hm]; set k := m / 2
    have hsq : m ^ 2 = 4 * (k * (k + 1)) + 1 := by
      have : m = 2 * k + 1 := by omega
      rw [this]; ring
    have hev : (k * (k + 1)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
        simp [Int.mul_emod, Int.add_emod, hk2]
    rw [hsq]; omega
  have hsig := h_spoof.2.2; omega

/-! ## Cross-Multiplied Abundancy Bounds for Spoof Factors -/

private lemma pos_pow_pos {b : ℤ} (hb : 1 ≤ b) (e : ℕ) : 0 < b ^ e := pow_pos (by omega) e

private lemma factor_sigma_pos_of_pos {b : ℤ} (hb : 2 ≤ b) (e : ℕ) :
    0 < spoofFactorSigma b e := by
  have hg := geom_identity b e
  have hp : 2 ≤ b ^ (e + 1) :=
    le_trans hb (by simpa [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ b) (by omega : 1 ≤ e + 1))
  nlinarith

private lemma factor_upper_bound {b b0 : ℤ} (hb0 : 2 ≤ b0) (hb : b0 ≤ b) (e : ℕ) :
    (b0 - 1) * spoofFactorSigma b e < b0 * b ^ e := by
  have hg := geom_identity b e
  have hbp : 0 < b ^ e := pos_pow_pos (by omega) e
  rw [pow_succ'] at hg
  have h1 : (b0 - 1) * (b - 1) * spoofFactorSigma b e = (b0 - 1) * (b * b ^ e - 1) := by
    rw [mul_assoc, hg]
  have h2 : (b0 - 1) * b ≤ b0 * (b - 1) := by nlinarith
  nlinarith

private lemma factor_lower_bound {b : ℤ} (hb : 2 ≤ b) {k e : ℕ} (hke : k ≤ e) :
    spoofFactorSigma b k * b ^ e ≤ b ^ k * spoofFactorSigma b e := by
  have hgk := geom_identity b k
  have hge := geom_identity b e
  have hpow_le : b ^ k ≤ b ^ e := pow_le_pow_right₀ (by omega) hke
  have h3 : b ^ (k + 1) * b ^ e = b ^ k * b ^ (e + 1) := by rw [pow_succ, pow_succ]; ring
  have h1 : (b - 1) * (b ^ k * spoofFactorSigma b e) = b ^ k * (b ^ (e + 1) - 1) := by
    rw [← hge]; ring
  have h2 : (b - 1) * (spoofFactorSigma b k * b ^ e) = (b ^ (k + 1) - 1) * b ^ e := by
    rw [← hgk]; ring
  nlinarith

private lemma factor_neg_bounds {b : ℤ} (hb : b ≤ -3) {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    0 < spoofFactorSigma b e ∧ spoofFactorSigma b e < b ^ e ∧ 0 < b ^ e := by
  obtain ⟨k, hk⟩ := he_even
  have hbe_pos : 1 < b ^ e := by
    have hsq : 9 ≤ b ^ 2 := by nlinarith
    have hpow : b ^ e = (b ^ 2) ^ k := by rw [hk, ← two_mul, pow_mul]
    rw [hpow]
    exact lt_of_lt_of_le (by norm_num : (1 : ℤ) < 9)
      (le_trans (by simpa using hsq) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ k)))
  have hg := geom_identity b e; rw [pow_succ'] at hg
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

private lemma odd_abs_ge_three {b : ℤ} (h : Odd b) (ha : 2 ≤ b.natAbs) : b ≤ -3 ∨ 3 ≤ b := by
  have := (odd_iff_emod_two b).mp h; omega

private lemma even_ge_two {e : ℕ} (he : Even e) (h1 : 1 ≤ e) : 2 ≤ e := by rcases he with ⟨k, rfl⟩; omega
private lemma even_cases_two {e : ℕ} (he : Even e) (h2 : 2 ≤ e) : e = 2 ∨ 4 ≤ e := by rcases he with ⟨k, rfl⟩; omega
private lemma even_cases_four {e : ℕ} (he : Even e) (h4 : 4 ≤ e) : e = 4 ∨ 6 ≤ e := by rcases he with ⟨k, rfl⟩; omega

/-! ## Unconditional 2-Factor Odd-Square Spoof Non-Existence -/

private lemma two_factor_pos_ordered_contra {b₁ b₂ : ℤ} {e₁ e₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hb_ord : b₁ ≤ b₂) (he₁ : 2 ≤ e₁) (he₂ : 2 ≤ e₂)
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ = 2 * (b₁ ^ e₁ * b₂ ^ e₂) + 1) :
    False := by
  have hv₁ := pos_pow_pos (b := b₁) (by omega) e₁; have hv₂ := pos_pow_pos (b := b₂) (by omega) e₂
  have hs₁ := factor_sigma_pos_of_pos (b := b₁) (by omega) e₁
  have hs₂ := factor_sigma_pos_of_pos (b := b₂) (by omega) e₂
  by_cases h4 : 4 ≤ b₂
  · have hu₁ := factor_upper_bound (b0 := 3) (by norm_num) hb₁ e₁
    have hu₂ := factor_upper_bound (b0 := 4) (by norm_num) h4 e₂
    have hprod := mul_lt_mul'' (by linarith : 2 * spoofFactorSigma b₁ e₁ < 3 * b₁ ^ e₁)
      (by linarith : 3 * spoofFactorSigma b₂ e₂ < 4 * b₂ ^ e₂) (by positivity) (by positivity)
    nlinarith
  · have h31 : b₁ = 3 := by omega
    have h32 : b₂ = 3 := by omega
    subst h31; subst h32
    have hl₁ := factor_lower_bound (b := 3) (by norm_num) he₁
    have hl₂ := factor_lower_bound (b := 3) (by norm_num) he₂
    have hs32 : spoofFactorSigma 3 2 = 13 := by decide
    rw [hs32] at hl₁ hl₂
    have h1 : (9 : ℤ) ≤ 3 ^ e₁ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₁)
    have h2 : (9 : ℤ) ≤ 3 ^ e₂ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₂)
    have hprod := mul_le_mul hl₁ hl₂ (by positivity) (by positivity); nlinarith

/-- Unconditional non-existence of 2-factor odd-base quasiperfect spoofs
    (covering positive `(3, 3)`, positive `b₂ ≥ 5`, and signed bases with
    `|b_i| ≥ 3`). -/
@[ualbf_core_theorem]
theorem spoof_no_two_factor_odd (b₁ b₂ : ℤ) (e₁ e₂ : ℕ)
    (hodd₁ : Odd b₁) (hodd₂ : Odd b₂)
    (h_spoof : IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂)]) : False := by
  have hall_odd : ∀ p ∈ ([(b₁, e₁), (b₂, e₂)] : GeneralizedFactorization), Odd p.1 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have hall_even := spoof_odd_all_even_exp h_spoof hall_odd
  have hev₁ := hall_even (b₁, e₁) (by simp); have hev₂ := hall_even (b₂, e₂) (by simp)
  have h1 := (h_spoof.1 (b₁, e₁) (by simp)); have h2 := (h_spoof.1 (b₂, e₂) (by simp))
  have he₁ := even_ge_two hev₁ h1.2; have he₂ := even_ge_two hev₂ h2.2
  have hb₁ := odd_abs_ge_three hodd₁ h1.1; have hb₂ := odd_abs_ge_three hodd₂ h2.1
  have hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ = 2 * (b₁ ^ e₁ * b₂ ^ e₂) + 1 := by
    have h := h_spoof.2.2; simp only [spoofSigma, spoofVal, mul_one] at h; exact h
  rcases hb₁ with hb₁_neg | hb₁_pos
  · have ⟨hs₁_pos, hs₁_lt, hv₁_pos⟩ := factor_neg_bounds hb₁_neg hev₁ he₁
    have h2 : 2 * spoofFactorSigma b₂ e₂ < 3 * b₂ ^ e₂ ∧ 0 < spoofFactorSigma b₂ e₂ ∧ 0 < b₂ ^ e₂ := by
      rcases hb₂ with hb₂_neg | hb₂_pos
      · have ⟨a, b, c⟩ := factor_neg_bounds hb₂_neg hev₂ he₂; exact ⟨by linarith, a, c⟩
      · exact ⟨by simpa using factor_upper_bound (b0 := 3) (by norm_num) hb₂_pos e₂,
               factor_sigma_pos_of_pos (by omega) e₂, pos_pow_pos (by omega) e₂⟩
    have hprod := mul_lt_mul'' hs₁_lt h2.1 (by positivity) (by linarith [h2.2.1])
    nlinarith [mul_pos hv₁_pos h2.2.2]
  · rcases hb₂ with hb₂_neg | hb₂_pos
    · have ⟨hs₂_pos, hs₂_lt, hv₂_pos⟩ := factor_neg_bounds hb₂_neg hev₂ he₂
      have hu₁ := factor_upper_bound (b0 := 3) (by norm_num) hb₁_pos e₁
      have hs₁_pos := factor_sigma_pos_of_pos (b := b₁) (by omega) e₁
      have hv₁_pos := pos_pow_pos (b := b₁) (by omega) e₁
      have hprod := mul_lt_mul'' (by linarith : 2 * spoofFactorSigma b₁ e₁ < 3 * b₁ ^ e₁)
        hs₂_lt (by linarith) (by linarith)
      nlinarith [mul_pos hv₁_pos hv₂_pos]
    · by_cases hord : b₁ ≤ b₂
      · exact two_factor_pos_ordered_contra hb₁_pos hb₂_pos hord he₁ he₂ hsig
      · exact two_factor_pos_ordered_contra hb₂_pos hb₁_pos (by omega) he₂ he₁ (by linarith)

/-! ## Unconditional 3-Factor Positive Odd-Square Spoof Non-Existence -/

private lemma three_factor_upper_contra {S₁ S₂ S₃ v₁ v₂ v₃ n₁ n₂ n₃ d₁ d₂ d₃ : ℤ}
    (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hS₃ : 0 < S₃)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (h1 : d₁ * S₁ ≤ n₁ * v₁) (h2 : d₂ * S₂ ≤ n₂ * v₂) (h3 : d₃ * S₃ ≤ n₃ * v₃)
    (hnum : n₁ * n₂ * n₃ ≤ 2 * (d₁ * d₂ * d₃))
    (hsig : S₁ * S₂ * S₃ = 2 * (v₁ * v₂ * v₃) + 1) : False := by
  have h12 := mul_le_mul h1 h2 (by positivity) (by linarith [mul_pos hd₁ hS₁])
  have h123 := mul_le_mul h12 h3 (by positivity) (by nlinarith [mul_pos hd₁ hS₁, mul_pos hd₂ hS₂])
  have hposN : 0 < v₁ * v₂ * v₃ := by positivity
  have hposD : 0 < d₁ * d₂ * d₃ := by positivity
  have hrew1 : ((d₁ * S₁) * (d₂ * S₂)) * (d₃ * S₃) = (d₁ * d₂ * d₃) * (S₁ * S₂ * S₃) := by ring
  have hrew2 : ((n₁ * v₁) * (n₂ * v₂)) * (n₃ * v₃) = (n₁ * n₂ * n₃) * (v₁ * v₂ * v₃) := by ring
  rw [hrew1, hrew2, hsig] at h123; nlinarith

private lemma three_factor_lower_contra {S₁ S₂ S₃ v₁ v₂ v₃ n₁ n₂ n₃ d₁ d₂ d₃ Nmin : ℤ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hd : 0 < d₁ * d₂ * d₃) (hNpos : 0 < Nmin)
    (h1 : n₁ * v₁ ≤ d₁ * S₁) (h2 : n₂ * v₂ ≤ d₂ * S₂) (h3 : n₃ * v₃ ≤ d₃ * S₃)
    (hN : Nmin ≤ v₁ * v₂ * v₃)
    (hnum : (2 * Nmin + 1) * (d₁ * d₂ * d₃) < n₁ * n₂ * n₃ * Nmin)
    (hsig : S₁ * S₂ * S₃ = 2 * (v₁ * v₂ * v₃) + 1) : False := by
  have h12 := mul_le_mul h1 h2 (by positivity) (by linarith [mul_pos hn₁ hv₁])
  have h123 := mul_le_mul h12 h3 (by positivity) (by nlinarith [mul_pos hn₁ hv₁, mul_pos hn₂ hv₂])
  have hrew1 : ((d₁ * S₁) * (d₂ * S₂)) * (d₃ * S₃) = (d₁ * d₂ * d₃) * (S₁ * S₂ * S₃) := by ring
  have hrew2 : ((n₁ * v₁) * (n₂ * v₂)) * (n₃ * v₃) = (n₁ * n₂ * n₃) * (v₁ * v₂ * v₃) := by ring
  rw [hrew1, hrew2, hsig] at h123
  have hdiff : 0 < n₁ * n₂ * n₃ - 2 * (d₁ * d₂ * d₃) := by nlinarith
  nlinarith

private lemma close_outer_upper (c₁ c₂ c₃ : ℤ) {b₁ b₂ b₃ : ℤ} {e₁ e₂ e₃ : ℕ}
    (hc₁ : 2 ≤ c₁) (hc₂ : 2 ≤ c₂) (hc₃ : 2 ≤ c₃)
    (h₁ : c₁ ≤ b₁) (h₂ : c₂ ≤ b₂) (h₃ : c₃ ≤ b₃)
    (hnum : c₁ * c₂ * c₃ ≤ 2 * ((c₁ - 1) * (c₂ - 1) * (c₃ - 1)))
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1) : False :=
  three_factor_upper_contra
    (factor_sigma_pos_of_pos (by omega) e₁) (factor_sigma_pos_of_pos (by omega) e₂)
    (factor_sigma_pos_of_pos (by omega) e₃)
    (pos_pow_pos (by omega) e₁) (pos_pow_pos (by omega) e₂) (pos_pow_pos (by omega) e₃)
    (by omega) (by omega) (by omega)
    (le_of_lt (factor_upper_bound hc₁ h₁ e₁)) (le_of_lt (factor_upper_bound hc₂ h₂ e₂))
    (le_of_lt (factor_upper_bound hc₃ h₃ e₃)) hnum hsig

private lemma close_triple_lower {b₁ b₂ b₃ : ℤ} {e₁ e₂ e₃ k₁ k₂ k₃ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) (hb₃ : 2 ≤ b₃)
    (he₁ : k₁ ≤ e₁) (he₂ : k₂ ≤ e₂) (he₃ : k₃ ≤ e₃)
    (hnum : (2 * (b₁ ^ k₁ * b₂ ^ k₂ * b₃ ^ k₃) + 1) * (b₁ ^ k₁ * b₂ ^ k₂ * b₃ ^ k₃) <
      spoofFactorSigma b₁ k₁ * spoofFactorSigma b₂ k₂ * spoofFactorSigma b₃ k₃ *
        (b₁ ^ k₁ * b₂ ^ k₂ * b₃ ^ k₃))
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1) : False := by
  have hv₁ := pow_le_pow_right₀ (by omega : 1 ≤ b₁) he₁
  have hv₂ := pow_le_pow_right₀ (by omega : 1 ≤ b₂) he₂
  have hv₃ := pow_le_pow_right₀ (by omega : 1 ≤ b₃) he₃
  have hkp₁ := pos_pow_pos (b := b₁) (by omega) k₁; have hkp₂ := pos_pow_pos (b := b₂) (by omega) k₂
  have hkp₃ := pos_pow_pos (b := b₃) (by omega) k₃
  have hN : b₁ ^ k₁ * b₂ ^ k₂ * b₃ ^ k₃ ≤ b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ :=
    mul_le_mul (mul_le_mul hv₁ hv₂ (by positivity) (by linarith)) hv₃ (by positivity) (by positivity)
  exact three_factor_lower_contra
    (pos_pow_pos (by omega) e₁) (pos_pow_pos (by omega) e₂) (pos_pow_pos (by omega) e₃)
    (factor_sigma_pos_of_pos hb₁ k₁) (factor_sigma_pos_of_pos hb₂ k₂)
    (factor_sigma_pos_of_pos hb₃ k₃) (by positivity) (by positivity)
    (factor_lower_bound hb₁ he₁) (factor_lower_bound hb₂ he₂) (factor_lower_bound hb₃ he₃)
    hN hnum hsig

private lemma close_triple_e1_fixed_upper {b₁ b₂ b₃ : ℤ} {e₂ e₃ k₁ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) (hb₃ : 2 ≤ b₃)
    (hnum : spoofFactorSigma b₁ k₁ * b₂ * b₃ ≤ 2 * (b₁ ^ k₁ * (b₂ - 1) * (b₃ - 1)))
    (hsig : spoofFactorSigma b₁ k₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ k₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1) : False :=
  three_factor_upper_contra
    (factor_sigma_pos_of_pos hb₁ k₁) (factor_sigma_pos_of_pos hb₂ e₂)
    (factor_sigma_pos_of_pos hb₃ e₃)
    (pos_pow_pos (by omega) k₁) (pos_pow_pos (by omega) e₂) (pos_pow_pos (by omega) e₃)
    (pos_pow_pos (by omega) k₁) (by omega) (by omega)
    (by ring_nf; exact le_rfl)
    (le_of_lt (factor_upper_bound hb₂ le_rfl e₂)) (le_of_lt (factor_upper_bound hb₃ le_rfl e₃))
    hnum hsig

private lemma close_3_5_15 {e₁ e₂ e₃ : ℕ}
    (hev₁ : Even e₁) (hev₂ : Even e₂) (hev₃ : Even e₃)
    (he₁ : 2 ≤ e₁) (he₂ : 2 ≤ e₂) (he₃ : 2 ≤ e₃)
    (hsig : spoofFactorSigma 3 e₁ * spoofFactorSigma 5 e₂ * spoofFactorSigma 15 e₃ =
      2 * ((3 : ℤ) ^ e₁ * 5 ^ e₂ * 15 ^ e₃) + 1) : False := by
  rcases even_cases_two hev₁ he₁ with rfl | he₁4
  · exact close_triple_e1_fixed_upper (by norm_num) (by norm_num) (by norm_num) (by decide) hsig
  · rcases even_cases_two hev₂ he₂ with rfl | he₂4
    · exact three_factor_upper_contra
        (d₁ := 2) (n₁ := 3) (d₂ := (5 : ℤ) ^ 2) (n₂ := spoofFactorSigma 5 2) (d₃ := 14) (n₃ := 15)
        (factor_sigma_pos_of_pos (by norm_num) e₁) (factor_sigma_pos_of_pos (by norm_num) 2)
        (factor_sigma_pos_of_pos (by norm_num) e₃) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
        (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) le_rfl e₁))
        (by ring_nf; exact le_rfl)
        (le_of_lt (factor_upper_bound (b0 := 15) (by norm_num) le_rfl e₃)) (by decide) hsig
    · rcases even_cases_four hev₁ he₁4 with rfl | he₁6
      · rcases even_cases_two hev₃ he₃ with rfl | he₃4
        · rcases even_cases_four hev₂ he₂4 with rfl | he₂6
          · exact (by decide : spoofFactorSigma 3 4 * spoofFactorSigma 5 4 * spoofFactorSigma 15 2 ≠
              2 * ((3 : ℤ) ^ 4 * 5 ^ 4 * 15 ^ 2) + 1) hsig
          · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num)
              le_rfl he₂6 le_rfl (by decide) hsig
        · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num)
            le_rfl he₂4 he₃4 (by decide) hsig
      · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num)
          he₁6 he₂4 he₃ (by decide) hsig

/-- Unconditional non-existence of 3-factor positive odd-base quasiperfect
    spoofs for all odd bases `3 ≤ b₁ ≤ b₂ ≤ b₃`. -/
@[ualbf_core_theorem]
theorem spoof_no_three_factor_pos_odd (b₁ b₂ b₃ : ℤ) (e₁ e₂ e₃ : ℕ)
    (hodd₁ : Odd b₁) (hodd₂ : Odd b₂) (hodd₃ : Odd b₃)
    (hb₁ : 3 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃)
    (h_spoof : IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃)]) : False := by
  have hall_odd : ∀ p ∈ ([(b₁, e₁), (b₂, e₂), (b₃, e₃)] : GeneralizedFactorization), Odd p.1 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hall_even := spoof_odd_all_even_exp h_spoof hall_odd
  have hev₁ := hall_even (b₁, e₁) (by simp); have hev₂ := hall_even (b₂, e₂) (by simp)
  have hev₃ := hall_even (b₃, e₃) (by simp)
  have he₁ := even_ge_two hev₁ (h_spoof.1 (b₁, e₁) (by simp)).2
  have he₂ := even_ge_two hev₂ (h_spoof.1 (b₂, e₂) (by simp)).2
  have he₃ := even_ge_two hev₃ (h_spoof.1 (b₃, e₃) (by simp)).2
  have hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1 := by
    have h := h_spoof.2.2; simp only [spoofSigma, spoofVal, mul_one] at h; linarith
  by_cases hb1_5 : 5 ≤ b₁
  · exact close_outer_upper 5 5 5 (by norm_num) (by norm_num) (by norm_num)
      hb1_5 (by omega) (by omega) (by norm_num) hsig
  have hb1_eq : b₁ = 3 := by have := (odd_iff_emod_two b₁).mp hodd₁; omega
  subst hb1_eq
  by_cases hb2_3 : b₂ = 3
  · subst hb2_3
    have hl₃ : 1 * b₃ ^ e₃ ≤ 1 * spoofFactorSigma b₃ e₃ := by
      simpa [spoofFactorSigma] using factor_lower_bound (b := b₃) (by omega) (k := 0) (by omega)
    have hv₁ : (9 : ℤ) ≤ 3 ^ e₁ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₁)
    have hv₂ : (9 : ℤ) ≤ 3 ^ e₂ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₂)
    have hv₃ : (9 : ℤ) ≤ b₃ ^ e₃ :=
      le_trans (by nlinarith : (9 : ℤ) ≤ b₃ ^ 2) (pow_le_pow_right₀ (by omega) he₃)
    have hN : (729 : ℤ) ≤ 3 ^ e₁ * 3 ^ e₂ * b₃ ^ e₃ :=
      le_trans (by norm_num)
        (mul_le_mul (mul_le_mul hv₁ hv₂ (by norm_num) (by positivity)) hv₃ (by norm_num) (by positivity))
    exact three_factor_lower_contra (by positivity) (by positivity) (pos_pow_pos (by omega) e₃)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (factor_lower_bound (b := 3) (by norm_num) he₁)
      (factor_lower_bound (b := 3) (by norm_num) he₂) hl₃ hN (by decide) hsig
  by_cases hb2_9 : 9 ≤ b₂
  · exact close_outer_upper 3 9 9 (by norm_num) (by norm_num) (by norm_num)
      le_rfl hb2_9 (by omega) (by norm_num) hsig
  have hb2_57 : b₂ = 5 ∨ b₂ = 7 := by have := (odd_iff_emod_two b₂).mp hodd₂; omega
  rcases hb2_57 with rfl | rfl
  · by_cases hb3_17 : 17 ≤ b₃
    · exact close_outer_upper 3 5 17 (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl hb3_17 (by norm_num) hsig
    have hb3_cases : b₃ = 5 ∨ b₃ = 7 ∨ b₃ = 9 ∨ b₃ = 11 ∨ b₃ = 13 ∨ b₃ = 15 := by
      have := (odd_iff_emod_two b₃).mp hodd₃; omega
    rcases hb3_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁ he₂ he₃ (by decide) hsig
    · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁ he₂ he₃ (by decide) hsig
    · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁ he₂ he₃ (by decide) hsig
    · rcases even_cases_two hev₁ he₁ with rfl | he₁4
      · exact close_triple_e1_fixed_upper (by norm_num) (by norm_num) (by norm_num) (by decide) hsig
      · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁4 he₂ he₃ (by decide) hsig
    · rcases even_cases_two hev₁ he₁ with rfl | he₁4
      · exact close_triple_e1_fixed_upper (by norm_num) (by norm_num) (by norm_num) (by decide) hsig
      · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁4 he₂ he₃ (by decide) hsig
    · exact close_3_5_15 hev₁ hev₂ hev₃ he₁ he₂ he₃ hsig
  · by_cases hb3_9 : 9 ≤ b₃
    · exact close_outer_upper 3 7 9 (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl hb3_9 (by norm_num) hsig
    have hb3_eq : b₃ = 7 := by have := (odd_iff_emod_two b₃).mp hodd₃; omega
    subst hb3_eq
    rcases even_cases_two hev₁ he₁ with rfl | he₁4
    · exact close_triple_e1_fixed_upper (by norm_num) (by norm_num) (by norm_num) (by decide) hsig
    · exact close_triple_lower (by norm_num) (by norm_num) (by norm_num) he₁4 he₂ he₃ (by decide) hsig

end UALBF.QPN.Spoofs
