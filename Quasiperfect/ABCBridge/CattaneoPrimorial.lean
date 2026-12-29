import Quasiperfect.Basic
import NumberTheory.ABCConjecture
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.LargestPrimeFactor

/-!
# Cattaneo Mod-8 Primorial Radical Bounds (Layer 2)

Defines the computable Cattaneo mod-8 primorial `cattaneoPrimorial B` (and its
prime-excluding variant `cattaneoPrimorialExcluding B excl`), together with a
pure-kernel `Bool` evaluator `cattaneoPrimorialBool B`, and proves the
unconditional Layer 2 bounds on `radical (2 * N + 1)` using
`legendre_cattaneo_obstruction` and `qpn_coprime_sigma`.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open NumberTheory.ABCConjecture
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.LargestPrimeFactor

/-! ### Part 1: Cattaneo Mod-8 Primorial Definitions & Kernel Evaluator -/

/-- The Cattaneo mod-8 primorial: product of all primes `q ≤ B` satisfying
    `q ≡ 1 (mod 8)` or `q ≡ 3 (mod 8)`. -/
def cattaneoPrimorial (B : ℕ) : ℕ :=
  ((Finset.range (B + 1)).filter (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3))).prod id

/-- The Cattaneo mod-8 primorial excluding a finite set `excl` of known prime factors
    (for example, primes dividing `N`, which cannot divide `σ(N) = 2N + 1` by
    `qpn_coprime_sigma`). -/
def cattaneoPrimorialExcluding (B : ℕ) (excl : Finset ℕ) : ℕ :=
  ((Finset.range (B + 1)).filter
    (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ q ∉ excl)).prod id

/-- Structural trial-division helper for pure-kernel primality testing. -/
def hasDivisorFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

/-- Pure-kernel computable primality test by trial division up to `√n`. -/
def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

private lemma hasDivisorFrom_eq_false {n d fuel : ℕ}
    (hinv : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)) :
    hasDivisorFrom n d fuel = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    unfold hasDivisorFrom
    by_cases hgt : d * d > n
    · simp [hgt]
    · have hnd : ¬ (d ∣ n) := hinv d le_rfl (by omega)
      have hmod : (n % d == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0
        exact hnd (Nat.dvd_of_mod_eq_zero h0)
      simp only [hgt, ↓reduceIte, hmod, Bool.false_eq_true]
      exact ih (fun k hk hsq => hinv k (by omega) hsq)

private lemma isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) : isPrimeBool q = true := by
  unfold isPrimeBool
  have h2 : ¬ (q < 2) := by
    have := hq.two_le
    omega
  simp only [h2, ↓reduceIte, Bool.not_eq_true']
  apply hasDivisorFrom_eq_false
  intro k hk hsq hdvd
  have hk_lt : k < q := by nlinarith
  rcases hq.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega

private lemma two_le_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : 2 ≤ q := by
  unfold isPrimeBool at h
  by_cases hlt : q < 2
  · simp [hlt] at h
  · omega

/-- Single mod-8 block step checking `8 * k + 1` and `8 * k + 3` against `B` and `isPrimeBool`. -/
def cattaneoStep8 (B k acc : ℕ) : ℕ :=
  let q1 := 8 * k + 1
  let acc1 := if q1 ≤ B && isPrimeBool q1 then acc * q1 else acc
  let q3 := 8 * k + 3
  if q3 ≤ B && isPrimeBool q3 then acc1 * q3 else acc1

/-- Tail-recursive pure-kernel evaluator for the Cattaneo mod-8 primorial over `k` mod-8 blocks. -/
def cattaneoPrimorialBoolGo (B : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => cattaneoPrimorialBoolGo B k (cattaneoStep8 B k acc)

/-- Pure-kernel computable Cattaneo mod-8 primorial up to `B`, fast to reduce via `decide`. -/
def cattaneoPrimorialBool (B : ℕ) : ℕ :=
  cattaneoPrimorialBoolGo B (B / 8 + 1) 1

private lemma filter_range_step8 (B k : ℕ) :
    ((Finset.range (8 * (k + 1))).filter
        (fun q => q ≤ B ∧ isPrimeBool q = true ∧ (q % 8 = 1 ∨ q % 8 = 3))).prod id =
      (if 8 * k + 1 ≤ B ∧ isPrimeBool (8 * k + 1) = true then 8 * k + 1 else 1) *
      (if 8 * k + 3 ≤ B ∧ isPrimeBool (8 * k + 3) = true then 8 * k + 3 else 1) *
      ((Finset.range (8 * k)).filter
        (fun q => q ≤ B ∧ isPrimeBool q = true ∧ (q % 8 = 1 ∨ q % 8 = 3))).prod id := by
  let P : ℕ → Prop := fun q => q ≤ B ∧ isPrimeBool q = true ∧ (q % 8 = 1 ∨ q % 8 = 3)
  let S0 := (Finset.range (8 * k)).filter P
  let S1 := if 8 * k + 1 ≤ B ∧ isPrimeBool (8 * k + 1) = true then insert (8 * k + 1) S0 else S0
  let S2 := if 8 * k + 3 ≤ B ∧ isPrimeBool (8 * k + 3) = true then insert (8 * k + 3) S1 else S1
  have hset : (Finset.range (8 * (k + 1))).filter P = S2 := by
    ext q
    simp only [S2, S1, S0, P, Finset.mem_filter, Finset.mem_range]
    split_ifs with h3 h1 h1 <;> simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    · constructor
      · rintro ⟨hq_lt, hqB, hqp, hqm⟩
        by_cases hq8 : q < 8 * k
        · exact Or.inr (Or.inr ⟨hq8, hqB, hqp, hqm⟩)
        · have : q = 8 * k + 1 ∨ q = 8 * k + 3 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      · rintro (rfl | rfl | ⟨hq8, hqB, hqp, hqm⟩)
        · exact ⟨by omega, h3.1, h3.2, by omega⟩
        · exact ⟨by omega, h1.1, h1.2, by omega⟩
        · exact ⟨by omega, hqB, hqp, hqm⟩
    · constructor
      · rintro ⟨hq_lt, hqB, hqp, hqm⟩
        by_cases hq8 : q < 8 * k
        · exact Or.inr ⟨hq8, hqB, hqp, hqm⟩
        · have : q = 8 * k + 1 ∨ q = 8 * k + 3 := by omega
          rcases this with rfl | rfl
          · exact absurd ⟨hqB, hqp⟩ h1
          · exact Or.inl rfl
      · rintro (rfl | ⟨hq8, hqB, hqp, hqm⟩)
        · exact ⟨by omega, h3.1, h3.2, by omega⟩
        · exact ⟨by omega, hqB, hqp, hqm⟩
    · constructor
      · rintro ⟨hq_lt, hqB, hqp, hqm⟩
        by_cases hq8 : q < 8 * k
        · exact Or.inr ⟨hq8, hqB, hqp, hqm⟩
        · have : q = 8 * k + 1 ∨ q = 8 * k + 3 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact absurd ⟨hqB, hqp⟩ h3
      · rintro (rfl | ⟨hq8, hqB, hqp, hqm⟩)
        · exact ⟨by omega, h1.1, h1.2, by omega⟩
        · exact ⟨by omega, hqB, hqp, hqm⟩
    · constructor
      · rintro ⟨hq_lt, hqB, hqp, hqm⟩
        by_cases hq8 : q < 8 * k
        · exact ⟨hq8, hqB, hqp, hqm⟩
        · have : q = 8 * k + 1 ∨ q = 8 * k + 3 := by omega
          rcases this with rfl | rfl
          · exact absurd ⟨hqB, hqp⟩ h1
          · exact absurd ⟨hqB, hqp⟩ h3
      · rintro ⟨hq8, hqB, hqp, hqm⟩
        exact ⟨by omega, hqB, hqp, hqm⟩
  have hnot1 : 8 * k + 1 ∉ S0 := by
    intro hm
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    omega
  have hnot3 : 8 * k + 3 ∉ S1 := by
    intro hm
    dsimp only [S1] at hm
    split_ifs at hm
    · rcases Finset.mem_insert.mp hm with heq | hm0
      · omega
      · have := Finset.mem_range.mp (Finset.mem_filter.mp hm0).1
        omega
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
  rw [hset]
  by_cases h1 : 8 * k + 1 ≤ B ∧ isPrimeBool (8 * k + 1) = true <;>
    by_cases h3 : 8 * k + 3 ≤ B ∧ isPrimeBool (8 * k + 3) = true
  · have hS2 : S2 = insert (8 * k + 3) S1 := if_pos h3
    have hS1 : S1 = insert (8 * k + 1) S0 := if_pos h1
    rw [hS2, Finset.prod_insert hnot3, hS1, Finset.prod_insert hnot1, if_pos h1, if_pos h3]
    simp only [id_eq, S0, P]
    ring
  · have hS2 : S2 = S1 := if_neg h3
    have hS1 : S1 = insert (8 * k + 1) S0 := if_pos h1
    rw [hS2, hS1, Finset.prod_insert hnot1, if_pos h1, if_neg h3]
    simp only [id_eq, S0, P]
    ring
  · have hS2 : S2 = insert (8 * k + 3) S1 := if_pos h3
    have hS1 : S1 = S0 := if_neg h1
    rw [hS2, Finset.prod_insert hnot3, hS1, if_neg h1, if_pos h3]
    simp only [id_eq, S0, P]
    ring
  · have hS2 : S2 = S1 := if_neg h3
    have hS1 : S1 = S0 := if_neg h1
    rw [hS2, hS1, if_neg h1, if_neg h3]
    simp only [S0, P]
    ring

private lemma cattaneoPrimorialBoolGo_eq (B k acc : ℕ) :
    cattaneoPrimorialBoolGo B k acc =
      acc * ((Finset.range (8 * k)).filter
        (fun q => q ≤ B ∧ isPrimeBool q = true ∧ (q % 8 = 1 ∨ q % 8 = 3))).prod id := by
  induction k generalizing acc with
  | zero => simp [cattaneoPrimorialBoolGo]
  | succ k ih =>
    unfold cattaneoPrimorialBoolGo
    rw [ih, filter_range_step8]
    unfold cattaneoStep8
    dsimp only
    by_cases h1 : 8 * k + 1 ≤ B ∧ isPrimeBool (8 * k + 1) = true <;>
      by_cases h3 : 8 * k + 3 ≤ B ∧ isPrimeBool (8 * k + 3) = true
    · have hb1 : (decide (8 * k + 1 ≤ B) && isPrimeBool (8 * k + 1)) = true := by
        simp [h1.1, h1.2]
      have hb3 : (decide (8 * k + 3 ≤ B) && isPrimeBool (8 * k + 3)) = true := by
        simp [h3.1, h3.2]
      rw [if_pos hb1, if_pos hb3, if_pos h1, if_pos h3]
      ring
    · have hb1 : (decide (8 * k + 1 ≤ B) && isPrimeBool (8 * k + 1)) = true := by
        simp [h1.1, h1.2]
      have hb3 : (decide (8 * k + 3 ≤ B) && isPrimeBool (8 * k + 3)) ≠ true := by
        intro h
        exact h3 ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
      rw [if_pos hb1, if_neg hb3, if_pos h1, if_neg h3]
      ring
    · have hb1 : (decide (8 * k + 1 ≤ B) && isPrimeBool (8 * k + 1)) ≠ true := by
        intro h
        exact h1 ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
      have hb3 : (decide (8 * k + 3 ≤ B) && isPrimeBool (8 * k + 3)) = true := by
        simp [h3.1, h3.2]
      rw [if_neg hb1, if_pos hb3, if_neg h1, if_pos h3]
      ring
    · have hb1 : (decide (8 * k + 1 ≤ B) && isPrimeBool (8 * k + 1)) ≠ true := by
        intro h
        exact h1 ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
      have hb3 : (decide (8 * k + 3 ≤ B) && isPrimeBool (8 * k + 3)) ≠ true := by
        intro h
        exact h3 ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
      rw [if_neg hb1, if_neg hb3, if_neg h1, if_neg h3]
      ring

/-- Soundness of the pure-kernel evaluator: `cattaneoPrimorial B ≤ cattaneoPrimorialBool B`. -/
@[ualbf_core_theorem]
theorem cattaneoPrimorial_le_bool (B : ℕ) :
    cattaneoPrimorial B ≤ cattaneoPrimorialBool B := by
  unfold cattaneoPrimorial cattaneoPrimorialBool
  rw [cattaneoPrimorialBoolGo_eq, one_mul]
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hr, hp, hmod⟩
    have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hq_le, isPrimeBool_of_prime hp, hmod⟩
  · intro q hq _
    have h2 : 2 ≤ q := two_le_of_isPrimeBool (Finset.mem_filter.mp hq).2.2.1
    simp only [id_eq]
    omega

/-! ### Part 2: Unconditional Layer 2 Cattaneo Primorial Radical Bounds (`status: "proven"`) -/

/-- Unconditional Layer 2 Cattaneo primorial bound: for every quasiperfect number `N`
    with `largestPrimeFactor (2 * N + 1) ≤ B`, `radical (2 * N + 1) ≤ cattaneoPrimorial B`,
    proved from `legendre_cattaneo_obstruction` and `radical_le_filtered_primorial`. -/
@[ualbf_core_theorem]
theorem qpn_radical_sigma_le_cattaneoPrimorial {N B : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hB : largestPrimeFactor (2 * N + 1) ≤ B) :
    radical (2 * N + 1) ≤ cattaneoPrimorial B := by
  unfold cattaneoPrimorial
  apply radical_le_filtered_primorial (fun q => q % 8 = 1 ∨ q % 8 = 3)
  · intro q hq
    exact le_trans (largestPrimeFactor_ge_of_mem hq) hB
  · intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 2 * N + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      subst h2
      omega
    have hq_sig : q ∣ sigma N := by
      rw [h_qpn.2]
      exact hq_dvd
    exact legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 hq_sig

/-- Unconditional Layer 2 filtered Cattaneo primorial bound with prime exclusion:
    any finite set `excl` of divisors of `N` is excluded from `radical (2 * N + 1)`
    via `qpn_coprime_sigma`. -/
@[ualbf_core_theorem]
theorem qpn_radical_sigma_le_cattaneoPrimorialExcluding {N B : ℕ} {excl : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hB : largestPrimeFactor (2 * N + 1) ≤ B)
    (hexcl : ∀ q ∈ excl, q ∣ N) :
    radical (2 * N + 1) ≤ cattaneoPrimorialExcluding B excl := by
  unfold cattaneoPrimorialExcluding
  apply radical_le_filtered_primorial (fun q => (q % 8 = 1 ∨ q % 8 = 3) ∧ q ∉ excl)
  · intro q hq
    exact le_trans (largestPrimeFactor_ge_of_mem hq) hB
  · intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 2 * N + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      subst h2
      omega
    have hq_sig : q ∣ sigma N := by
      rw [h_qpn.2]
      exact hq_dvd
    refine ⟨legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 hq_sig, ?_⟩
    intro hmem
    exact qpn_dvd_sigma_not_dvd h_qpn hq_prime hq_sig (hexcl q hmem)

/-- Unconditional Layer 2 bound in terms of the fast pure-kernel evaluator
    `cattaneoPrimorialBool B`. -/
@[ualbf_core_theorem]
theorem qpn_radical_sigma_le_cattaneoPrimorialBool {N B : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hB : largestPrimeFactor (2 * N + 1) ≤ B) :
    radical (2 * N + 1) ≤ cattaneoPrimorialBool B :=
  le_trans (qpn_radical_sigma_le_cattaneoPrimorial h_qpn hB) (cattaneoPrimorial_le_bool B)

end UALBF.QPN.ABCBridge
