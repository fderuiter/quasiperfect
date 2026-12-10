import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Radical Function and Parameterized ABC Conjecture Statement

Layer 1 (Pure Mathematics): defines the radical of a natural number via exact
prime factorization, states the parameterized ABC conjecture over `ℚ`, and
proves unconditional arithmetic properties of `radical` without any
quasiperfect-number hypotheses.
-/

namespace UALBF.Pure.ABCConjecture

open Finset
open Nat

/-- radical of a natural number computed strictly using exact prime factorization. -/
def radical (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod id

/-- Parameterized ABC Conjecture Statement for given epsilon (ε > 0) and constant K_ε (K_ε > 0). -/
def ABCConjectureStatement (ε : ℚ) (K : ℚ) : Prop :=
  ∀ (a b c : ℕ), a > 0 → b > 0 → Nat.Coprime a b → a + b = c →
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (c : ℚ) ^ den ≤ K ^ den * (radical (a * b * c) : ℚ) ^ num

/-- `radical 1 = 1`. -/
lemma radical_one : radical 1 = 1 := by
  simp [radical]

/-- The radical of a prime `p` is `p`. -/
lemma radical_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  unfold radical
  rw [if_neg hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  rfl

/-- The radical of any positive natural number is strictly positive. -/
theorem radical_pos {n : ℕ} (hn : 0 < n) : 0 < radical n := by
  unfold radical
  rw [if_neg hn.ne']
  exact Finset.prod_induction id (fun x => 0 < x) (fun _ _ ha hb => Nat.mul_pos ha hb)
    Nat.one_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- Every natural number is bounded below by its radical: `radical n ≤ n`. -/
theorem radical_le_self (n : ℕ) : radical n ≤ n := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · unfold radical
    rw [if_neg hn]
    have h_dvd : n.primeFactors.prod id ∣ n := by
      have h_pow_dvd :
          n.primeFactors.prod id ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        refine Finset.prod_dvd_prod_of_dvd id (fun p => p ^ (n.factorization p)) ?_
        intro p hp
        have h_pos : 1 ≤ n.factorization p :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
        exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp h_pos)
      have h_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
      rwa [h_eq] at h_pow_dvd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h_dvd

/-- `radical` is multiplicative on coprime natural numbers. -/
theorem radical_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    radical (a * b) = radical a * radical b := by
  by_cases ha : a = 0
  · subst ha
    simp [radical]
  · by_cases hb : b = 0
    · subst hb
      simp [radical]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      unfold radical
      rw [if_neg hab, if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb]
      have h_disj : Disjoint a.primeFactors b.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpa
        have h_dvd_gcd : p ∣ Nat.gcd a b :=
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
        rw [h.gcd_eq_one] at h_dvd_gcd
        exact hp_prime.not_dvd_one h_dvd_gcd
      exact Finset.prod_union h_disj

/-- Squaring does not change the radical: `radical (n ^ 2) = radical n`. -/
theorem radical_pow_two (n : ℕ) : radical (n ^ 2) = radical n := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    unfold radical
    rw [if_neg hn2, if_neg hn, Nat.primeFactors_pow n (by decide : 2 ≠ 0)]

/-- Any prime dividing a nonzero `n` divides `radical n`. -/
theorem prime_dvd_radical_of_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hdvd : p ∣ n) :
    p ∣ radical n := by
  unfold radical
  rw [if_neg hn]
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
  exact Finset.dvd_prod_of_mem id hmem

end UALBF.Pure.ABCConjecture
