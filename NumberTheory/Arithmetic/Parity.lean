import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import NumberTheory.Basic

/-!
# Parity, Factorization & Mod-4 Arithmetic Lemmas
-/

namespace NumberTheory.Arithmetic

open Finset
open Nat

/-- Helper: sigma is odd iff the number of its odd divisors is odd. -/
lemma odd_sigma_iff_odd_card_odd_divisors (n : ℕ) :
  Odd (sigma n) ↔ Odd (n.divisors.filter Odd).card := by
  unfold sigma
  rw [odd_sum_iff_odd_card_odd]

/-- Helper: σ(n) is odd iff its factorization implies all odd primes have even multiplicity -/
lemma odd_prod_iff {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} :
  Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [prod_insert ha, Nat.odd_mul, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · exact h1
      · exact h2 x hx
    · intro h
      exact ⟨h a (mem_insert_self a s'), fun x hx => h x (mem_insert_of_mem hx)⟩

lemma odd_sum_pow_of_odd {p v : ℕ} (h_odd : Odd p) :
  Odd (∑ k ∈ .range (v + 1), p ^ k) ↔ Even v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, Nat.odd_add]
    have hpk : Odd (p ^ (v + 1)) := Odd.pow h_odd
    have h_not_even : ¬ Even (p ^ (v + 1)) := fun h => by
      rcases h with ⟨k, hk⟩
      rcases hpk with ⟨m, hm⟩
      omega
    have h1 : (Even (p ^ (v + 1)) ↔ False) := iff_false_intro h_not_even
    rw [h1, iff_false]
    have h2 : Even v ↔ ¬ Even (v + 1) := by
      constructor
      · intro hv hv1; rcases hv with ⟨a, rfl⟩; rcases hv1 with ⟨b, hb⟩; omega
      · intro _hnv1; cases Nat.even_or_odd v with
        | inl he => exact he
        | inr ho => rcases ho with ⟨a, rfl⟩; have : Even (2 * a + 1 + 1) := ⟨a + 1, by omega⟩; contradiction
    rw [ih, h2]
    exact not_not

lemma even_sum_pow_of_even {p v : ℕ} (h_even : Even p) :
  Odd (∑ k ∈ .range (v + 1), p ^ k) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, Nat.odd_add]
    have hpk : Even (p ^ (v + 1)) := Even.pow_of_ne_zero h_even (Nat.succ_ne_zero v)
    simp [ih, hpk]

lemma prime_even_eq_two {p : ℕ} (hp : p.Prime) (he : Even p) : p = 2 := by
  have h_dvd : 2 ∣ p := even_iff_two_dvd.mp he
  rcases h_dvd with ⟨a, ha⟩
  have h_or := hp.eq_two_or_odd
  cases h_or with
  | inl h2 => exact h2
  | inr ho => omega

lemma odd_sigma_iff_factorization (n : ℕ) (hn : n ≠ 0) :
  Odd (sigma n) ↔ ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) := by
  unfold sigma
  rw [Nat.sum_divisors hn]
  rw [odd_prod_iff]
  constructor
  · intro h p hp hp2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h_odd_sum := h p hp
    have hp_odd : Odd p := by
      cases Nat.even_or_odd p with
      | inl he =>
        have _h_eq_2 := prime_even_eq_two hp_prime he
        contradiction
      | inr ho => exact ho
    have h_eval := (@odd_sum_pow_of_odd p (n.factorization p) hp_odd).mp h_odd_sum
    exact h_eval
  · intro h p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    cases Nat.even_or_odd p with
    | inl he =>
      have h_even_sum := @even_sum_pow_of_even p (n.factorization p) he
      exact h_even_sum
    | inr ho =>
      have hp2 : p ≠ 2 := by
        intro heq
        rw [heq] at ho
        contradiction
      have heven_fac := h p hp hp2
      have h_odd_sum := (@odd_sum_pow_of_odd p (n.factorization p) ho).mpr heven_fac
      exact h_odd_sum

lemma extract_odd_factor (m : ℕ) (h_pos : m > 0) : ∃ e u : ℕ, m = 2 ^ e * u ∧ ¬ 2 ∣ u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases Nat.even_or_odd m with
    | inr h_odd =>
      use 0, m
      have h_not_dvd : ¬ 2 ∣ m := by
        intro h_dvd
        rcases h_dvd with ⟨c, hc⟩
        rcases h_odd with ⟨d, hd⟩
        omega
      exact ⟨by ring, h_not_dvd⟩
    | inl h_even =>
      have h_m_eq : m = 2 * (m / 2) := by
        rcases h_even with ⟨c, hc⟩
        omega
      have hm2 : m / 2 < m := Nat.div_lt_self h_pos (by decide)
      have hm2_pos : m / 2 > 0 := by
        rcases h_even with ⟨c, hc⟩
        omega
      rcases ih (m / 2) hm2 hm2_pos with ⟨e, u, h_eq, h_u⟩
      use e + 1, u
      constructor
      · calc m = 2 * (m / 2) := h_m_eq
             _ = 2 * (2 ^ e * u) := by rw [h_eq]
             _ = 2 ^ (e + 1) * u := by ring
      · exact h_u

lemma odd_even_factorization_is_square (m : ℕ) (h_pos : m > 0)
  (h_even : ∀ p ∈ m.primeFactors, Even (m.factorization p)) :
  ∃ k, m = k ^ 2 := by
  have h_all : ∀ p, Even (m.factorization p) := by
    intro p
    by_cases hp : p ∈ m.primeFactors
    · exact h_even p hp
    · have hp_not_supp : p ∉ m.factorization.support := hp
      have h_zero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not_supp
      rw [h_zero]
      exact Even.zero
  obtain ⟨b, a, hb_pos, ha_pos, hab, hb_sqfree⟩ := Nat.sq_mul_squarefree_of_pos h_pos
  have hb_one : b = 1 := by
    by_cases hb_one' : b = 1
    · exact hb_one'
    · have h_exists : ∃ p, p.Prime ∧ p ∣ b := Nat.exists_prime_and_dvd hb_one'
      rcases h_exists with ⟨p, hp_prime, hp_dvd⟩
      have h_m_fac : Even (m.factorization p) := h_all p
      have hab_symm : m = a ^ 2 * b := hab.symm
      have _h_m_fac_eq : m.factorization p = 2 * a.factorization p + b.factorization p := by
        rw [hab_symm]
        have ha2_pos_ne_zero : a ^ 2 ≠ 0 := by
          intro h
          have _h_a_zero : a = 0 := by
            rcases a with _ | _
            · rfl
            · contradiction
          omega
        have hb_pos_ne_zero : b ≠ 0 := by omega
        rw [Nat.factorization_mul ha2_pos_ne_zero hb_pos_ne_zero]
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h_2a_even : Even (2 * a.factorization p) := even_two_mul _
      have h_b_even : Even (b.factorization p) := by
        rcases h_m_fac with ⟨k_m, hk_m⟩
        rcases h_2a_even with ⟨k_a, hk_a⟩
        have hk_b : b.factorization p = (k_m - k_a) + (k_m - k_a) := by omega
        exact ⟨k_m - k_a, hk_b⟩
      have _hb_le_one : b.factorization p ≤ 1 := hb_sqfree.natFactorization_le_one p
      have _hb_zero : b.factorization p = 0 := by
        rcases h_b_even with ⟨k_b, hk_b⟩
        omega
      have _hb_fac_ge_one : b.factorization p ≥ 1 := by
        rwa [Nat.Prime.dvd_iff_one_le_factorization hp_prime hb_pos.ne.symm] at hp_dvd
      omega
  use a
  calc m = a ^ 2 * b := hab.symm
       _ = a ^ 2 * 1 := by rw [hb_one]
       _ = a ^ 2 := by ring

/-- Helper: factorization of odd primes being even is equivalent to n being a square or double square -/
lemma factorization_even_iff_square_or_double_square (n : ℕ) (hn : n ≠ 0) :
  (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) ↔
  (∃ m : ℕ, n = m ^ 2) ∨ (∃ m : ℕ, n = 2 * m ^ 2) := by
  have hn_pos : n > 0 := Nat.pos_iff_ne_zero.mpr hn
  constructor
  · intro h
    rcases extract_odd_factor n hn_pos with ⟨e, u, hn_eq, h_not_dvd⟩
    have hu_pos : u > 0 := by
      have _h2e : 2 ^ e > 0 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      exact Nat.pos_of_ne_zero (fun hu_zero => by rw [hu_zero, mul_zero] at hn_eq; omega)
    have h_u_even : ∀ p ∈ u.primeFactors, Even (u.factorization p) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h2 : p ≠ 2 := by
        intro hp2
        subst hp2
        have hdvd_u : 2 ∣ u := Nat.dvd_of_mem_primeFactors hp
        exact h_not_dvd hdvd_u
      have hdvd_n : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
      have hp_n_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd_n, hn⟩
      have _hn_even := h p hp_n_mem h2
      have hn_eq_fac : n.factorization p = u.factorization p := by
        have h2_ne_zero : 2 ≠ 0 := by decide
        have h_pow_ne_zero : 2 ^ e ≠ 0 := pow_ne_zero e h2_ne_zero
        have hu_ne_zero : u ≠ 0 := by omega
        rw [hn_eq]
        rw [Nat.factorization_mul h_pow_ne_zero hu_ne_zero]
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have h2_fac : (Nat.factorization 2) p = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two]
          exact Finsupp.single_eq_of_ne h2
        rw [h2_fac, mul_zero, zero_add]
      rwa [←hn_eq_fac]
    rcases odd_even_factorization_is_square u hu_pos h_u_even with ⟨w, hw⟩
    cases Nat.even_or_odd e with
    | inl he_even =>
      rcases he_even with ⟨c, hc⟩
      left
      use 2 ^ c * w
      have hcc : c + c = c * 2 := by omega
      calc n = 2 ^ e * u := hn_eq
           _ = 2 ^ (c + c) * w ^ 2 := by rw [hc, hw]
           _ = 2 ^ (c * 2) * w ^ 2 := by rw [hcc]
           _ = (2 ^ c) ^ 2 * w ^ 2 := by rw [←pow_mul]
           _ = (2 ^ c * w) ^ 2 := by ring
    | inr he_odd =>
      rcases he_odd with ⟨c, hc⟩
      right
      use 2 ^ c * w
      calc n = 2 ^ e * u := hn_eq
           _ = 2 ^ (2 * c + 1) * w ^ 2 := by rw [hc, hw]
           _ = 2 * (2 ^ (c * 2)) * w ^ 2 := by ring_nf
           _ = 2 * (2 ^ c) ^ 2 * w ^ 2 := by rw [←pow_mul]
           _ = 2 * (2 ^ c * w) ^ 2 := by ring
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · intro p hp hp2
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      rw [Nat.factorization_pow]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact even_two_mul (m.factorization p)
    · intro p hp hp2
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      have h2 : 2 ≠ 0 := by decide
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [Nat.factorization_mul h2 (pow_ne_zero 2 hm)]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h2_fac : (Nat.factorization 2) p = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two]
        exact Finsupp.single_eq_of_ne hp2
      rw [h2_fac, zero_add]
      exact even_two_mul _

/-- A known theorem in number theory: σ(n) is odd iff n is a perfect square or twice a perfect square. -/
lemma odd_sigma_iff_square_or_double_square (n : ℕ) (hn : n > 0) :
  Odd (sigma n) ↔ (∃ m : ℕ, n = m ^ 2) ∨ (∃ m : ℕ, n = 2 * m ^ 2) := by
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  rw [odd_sigma_iff_factorization n hn_ne]
  exact factorization_even_iff_square_or_double_square n hn_ne

lemma mod_four_cases (x : ℕ) : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
  have _h_lt : x % 4 < 4 := Nat.mod_lt x (by decide)
  match h_eq : x % 4 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | k + 4 =>
    have h_contra : False := by omega
    exact False.elim h_contra

lemma mod_four_eq_three_has_prime_factor (n : ℕ) (h_pos : n > 0) (h_mod : n % 4 = 3) :
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  revert h_pos h_mod
  induction n using Nat.strong_induction_on with
  | h m ih =>
    intro h_pos h_mod
    by_cases hm : m.Prime
    · exact ⟨m, hm, dvd_rfl, h_mod⟩
    · have hm2 : m ≥ 2 := by omega
      obtain ⟨a, h_dvd, ha1, ham⟩ := Nat.exists_dvd_of_not_prime2 hm2 hm
      obtain ⟨b, hb_eq⟩ := h_dvd
      have _hb1 : 1 < b := by
        by_contra h_contra
        have _h_le : b ≤ 1 := by omega
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos2
        · rw [mul_zero] at hb_eq; omega
        · have h_b_one : b = 1 := by omega
          rw [h_b_one, mul_one] at hb_eq
          omega
      have hbm : b < m := by
        have h_mul_ge : a * b ≥ 2 * b := Nat.mul_le_mul_right b ha1
        have _h_2b : m ≥ 2 * b := by rw [hb_eq]; exact h_mul_ge
        have _h_b_pos : b > 0 := by omega
        omega
      have ha_pos : a > 0 := by omega
      have hb_pos : b > 0 := by omega

      have h_mod_ab : (a * b) % 4 = 3 := by rw [←hb_eq]; exact h_mod

      have ha_mod : a % 4 = 1 ∨ a % 4 = 3 := by
        have ha_rem := mod_four_cases a
        rcases ha_rem with h0 | h1 | h2 | h3
        · have h_zero : (a * b) % 4 = 0 := by
            calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                 _ = (0 * (b % 4)) % 4 := by rw [h0]
                 _ = 0 := by simp
          rw [h_zero] at h_mod_ab
          contradiction
        · left; exact h1
        · have h_zero_two : (a * b) % 4 = 0 ∨ (a * b) % 4 = 2 := by
            have hb_rem := mod_four_cases b
            rcases hb_rem with hr0 | hr1 | hr2 | hr3
            · left
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (2 * 0) % 4 := by rw [h2, hr0]
                   _ = 0 := by decide
            · right
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (2 * 1) % 4 := by rw [h2, hr1]
                   _ = 2 := by decide
            · left
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (2 * 2) % 4 := by rw [h2, hr2]
                   _ = 0 := by decide
            · right
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (2 * 3) % 4 := by rw [h2, hr3]
                   _ = 2 := by decide
          rcases h_zero_two with hz0 | hz2
          · rw [hz0] at h_mod_ab; contradiction
          · rw [hz2] at h_mod_ab; contradiction
        · right; exact h3

      have hb_mod : b % 4 = 1 ∨ b % 4 = 3 := by
        have hb_rem := mod_four_cases b
        rcases hb_rem with h0 | h1 | h2 | h3
        · have h_zero : (a * b) % 4 = 0 := by
            calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                 _ = ((a % 4) * 0) % 4 := by rw [h0]
                 _ = 0 := by simp
          rw [h_zero] at h_mod_ab
          contradiction
        · left; exact h1
        · have h_zero_two : (a * b) % 4 = 0 ∨ (a * b) % 4 = 2 := by
            have ha_rem := mod_four_cases a
            rcases ha_rem with hr0 | hr1 | hr2 | hr3
            · left
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (0 * 2) % 4 := by rw [hr0, h2]
                   _ = 0 := by decide
            · right
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (1 * 2) % 4 := by rw [hr1, h2]
                   _ = 2 := by decide
            · left
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (2 * 2) % 4 := by rw [hr2, h2]
                   _ = 0 := by decide
            · right
              calc (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
                   _ = (3 * 2) % 4 := by rw [hr3, h2]
                   _ = 2 := by decide
          rcases h_zero_two with hz0 | hz2
          · rw [hz0] at h_mod_ab; contradiction
          · rw [hz2] at h_mod_ab; contradiction
        · right; exact h3

      rcases ha_mod with ha1_mod | ha3_mod
      · rcases hb_mod with hb1_mod | hb3_mod
        · have h_contra : (a * b) % 4 = 1 := by
            calc (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
                 _ = (1 * 1) % 4 := by rw [ha1_mod, hb1_mod]
                 _ = 1 := by decide
          rw [h_contra] at h_mod_ab
          contradiction
        · rcases ih b hbm hb_pos hb3_mod with ⟨q, hq_prime, hq_dvd, hq_mod⟩
          exact ⟨q, hq_prime, dvd_trans hq_dvd ⟨a, by rw [hb_eq, mul_comm]⟩, hq_mod⟩
      · rcases ih a ham ha_pos ha3_mod with ⟨q, hq_prime, hq_dvd, hq_mod⟩
        exact ⟨q, hq_prime, dvd_trans hq_dvd ⟨b, hb_eq⟩, hq_mod⟩

/-- For any odd prime `p` and odd exponent `e`, `σ(p^e) ≡ 0 (mod 2)`. -/
theorem sigma_p_mod_2 (p e : ℕ) (hp : p.Prime) (hp1 : p % 2 = 1) (he : e % 2 = 1) :
    (sigma (p ^ e) : ZMod 2) = 0 := by
  have h_sum : sigma (p ^ e) = ∑ x ∈ Finset.range (e + 1), p ^ x := by
    exact Nat.sum_divisors_prime_pow hp
  rw [h_sum]
  push_cast
  have h_p_zmod : (p : ZMod 2) = 1 := by
    have h1 : ((p % 2 : ℕ) : ZMod 2) = (1 : ZMod 2) := by rw [hp1]; rfl
    have h2 : ((p % 2 : ℕ) : ZMod 2) = (p : ZMod 2) := ZMod.natCast_mod p 2
    rw [← h2]
    exact h1
  have h_pow : ∀ x, (p : ZMod 2) ^ x = 1 := by
    intro x
    rw [h_p_zmod, one_pow]
  have h_sum_zmod :
      ∑ x ∈ Finset.range (e + 1), (p : ZMod 2) ^ x =
        ∑ x ∈ Finset.range (e + 1), (1 : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro x _
    exact h_pow x
  rw [h_sum_zmod, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h_e_zmod : (e : ZMod 2) = 1 := by
    have ha : ((e % 2 : ℕ) : ZMod 2) = (1 : ZMod 2) := by rw [he]; rfl
    have hb : ((e % 2 : ℕ) : ZMod 2) = (e : ZMod 2) := ZMod.natCast_mod e 2
    rw [← hb]
    exact ha
  push_cast
  rw [h_e_zmod]
  rfl

/-- For any odd prime `p` and odd exponent `e`, `σ(p^e) % 2 = 0`. -/
@[ualbf_core_theorem]
theorem touchard_bridge (p e : ℕ) (hp : p.Prime)
    (h_p : p % 2 = 1) (h_e : e % 2 = 1) :
    sigma (p ^ e) % 2 = 0 := by
  have h1 := sigma_p_mod_2 p e hp h_p h_e
  have h3 : ((sigma (p ^ e)) : ZMod 2).val = (0 : ZMod 2).val := by rw [h1]
  rw [ZMod.val_natCast, ZMod.val_zero] at h3
  exact h3

end NumberTheory.Arithmetic
