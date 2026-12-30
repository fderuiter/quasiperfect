import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import NumberTheory.Arithmetic
import NumberTheory.Attributes
import NumberTheory.PrimalityCert
import NumberTheory.ReflectivePrimitivesSoundness
/-!
# Soundness of Layer 1 Primality & Compositeness Certificates

Proves general per-factor multi-witness Pocklington and Brillhart–Lehmer–Selfridge (BLS)
theorems and soundness of the zero-Mathlib checkers in `NumberTheory.PrimalityCert`.
Strictly Layer 1: zero `IsQuasiperfect` hypotheses, zero `Quasiperfect.*` imports,
zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace NumberTheory.PrimalityCert

open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

/-! ### Part 1: Integer Square Root and 2-Adic Stripping Soundness -/

theorem sqrtUpperAux_spec (n fuel hi steps : Nat) (hhi : 2 ≤ hi) (hsteps : hi ≤ 2 ^ steps) :
    n < (sqrtUpperAux n fuel hi steps).1 * (sqrtUpperAux n fuel hi steps).1 ∧
    (sqrtUpperAux n fuel hi steps).1 ≤ 1 + 2 ^ (sqrtUpperAux n fuel hi steps).2 := by
  induction fuel generalizing hi steps with
  | zero =>
    simp only [sqrtUpperAux, nat_add_eq]
    exact ⟨by nlinarith, by have := Nat.lt_two_pow_self (n := n); omega⟩
  | succ fuel' ih =>
    unfold sqrtUpperAux; rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
    split
    · rename_i hlt; simp only [decide_eq_true_eq] at hlt; exact ⟨hlt, by dsimp; omega⟩
    · exact ih (hi * 2) (steps + 1) (by omega)
        (by rw [pow_succ]; exact Nat.mul_le_mul_right 2 hsteps)

theorem natSqrtStep_spec (n lo hi fuel : Nat)
    (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hspan : hi - lo ≤ 2 ^ fuel) :
    natSqrtStep n lo hi fuel * natSqrtStep n lo hi fuel ≤ n ∧
    n < (natSqrtStep n lo hi fuel + 1) * (natSqrtStep n lo hi fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [natSqrtStep]
    have hhi_le : hi ≤ lo + 1 := by simp at hspan; omega
    have hsq := Nat.mul_le_mul hhi_le hhi_le; exact ⟨hlo, by omega⟩
  | succ fuel' ih =>
    unfold natSqrtStep; rw [cond_eq_ite, nat_ble_eq_decide, nat_add_eq]
    split
    · rename_i hle; simp only [decide_eq_true_eq] at hle
      have hsq := Nat.mul_le_mul hle hle; exact ⟨hlo, by omega⟩
    · rename_i hgt; simp only [decide_eq_true_eq, not_le] at hgt
      set mid := (lo + hi) / 2; have hpow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
      rw [cond_eq_ite, nat_ble_eq_decide, nat_mul_eq]
      split
      · rename_i hle; simp only [decide_eq_true_eq] at hle; exact ih mid hi hle hhi (by omega)
      · rename_i hlt; simp only [decide_eq_true_eq, not_le] at hlt; exact ih lo mid hlo hlt (by omega)

theorem natSqrt_spec (n : Nat) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) := by
  unfold natSqrt; rw [cond_eq_ite, nat_ble_eq_decide]
  split
  · rename_i hle; simp only [decide_eq_true_eq] at hle; interval_cases n <;> simp
  · rename_i hgt; simp only [decide_eq_true_eq, not_le] at hgt
    have ⟨hup1, hup2⟩ := sqrtUpperAux_spec n 256 2 1 (by omega) (by norm_num)
    exact natSqrtStep_spec n 1 _ _ (by omega) hup1
      (Nat.sub_le_of_le_add (by rw [add_comm]; exact hup2))

theorem natSqrt_eq_sqrt (n : Nat) : natSqrt n = Nat.sqrt n :=
  Nat.eq_sqrt.mpr ⟨(natSqrt_spec n).1, by have := (natSqrt_spec n).2; omega⟩

theorem natSqrt_ne_sq_not_square (d : Nat) (h : natSqrt d * natSqrt d ≠ d) :
    ∀ t : Nat, t * t ≠ d := by
  intro t ht
  have ⟨hlo, hhi⟩ := natSqrt_spec d
  by_cases hle : t ≤ natSqrt d
  · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · exact h ht
  · have := Nat.mul_le_mul (by omega : natSqrt d + 1 ≤ t) (by omega : natSqrt d + 1 ≤ t); omega

theorem stripTwosAux_spec (fuel s d : Nat) :
    2 ^ (stripTwosAux fuel s d).1 * (stripTwosAux fuel s d).2 = 2 ^ s * d := by
  induction fuel generalizing s d with
  | zero => rfl
  | succ fuel' ih =>
    unfold stripTwosAux; rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq]
    split
    · rename_i h0; simp only [beq_iff_eq] at h0
      rw [nat_add_eq, nat_div_eq, ih (s + 1) (d / 2)]
      have hd : d = 2 * (d / 2) := by omega
      calc 2 ^ (s + 1) * (d / 2) = 2 ^ s * (2 * (d / 2)) := by ring
        _ = 2 ^ s * d := by rw [← hd]
    · rfl

theorem stripTwos_spec (n : Nat) : 2 ^ (stripTwos n).1 * (stripTwos n).2 = n := by
  unfold stripTwos; rw [cond_eq_ite, nat_beq_eq_beq]
  split
  · rename_i h0; simp only [beq_iff_eq] at h0; subst h0; simp
  · rw [stripTwosAux_spec]; simp

theorem checkBlsNoSquare_sound (f blsS blsR : Nat) (h : checkBlsNoSquare f blsS blsR = true) :
    blsS = 0 ∨ f < blsR ∨ blsR * blsR < 8 * blsS ∨
      ∀ t : ℕ, t * t ≠ blsR * blsR - 8 * blsS := by
  unfold checkBlsNoSquare at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq, nat_sub_eq,
    decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · exact Or.inl ‹_›
  · split at h
    · exact Or.inr (Or.inl ‹_›)
    · split at h
      · exact Or.inr (Or.inr (Or.inl ‹_›))
      · simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
        exact Or.inr (Or.inr (Or.inr (natSqrt_ne_sq_not_square _ h)))

/-! ### Part 2: Multi-Witness Pocklington and BLS Theorems -/

/-- Under per-factor multi-witness Pocklington conditions for `n - 1 = f * r_val`,
    every prime divisor `p ∣ n` satisfies `f ∣ p - 1`. -/
theorem lemma_pocklington_prime_factor_dvd_multi (n f r_val p : ℕ) (hn : 1 < n)
    (h_eq : n - 1 = f * r_val) (hp : p.Prime) (hp_dvd : p ∣ n)
    (h_witness : ∀ q, q.Prime ∧ q ∣ f →
      ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧
        a ^ ((n - 1) / q) % n ≠ 1 ∧
        Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    f ∣ p - 1 := by
  have hn1_pos : 0 < n - 1 := by omega
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp at h_eq; omega)
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← Nat.factorization_le_iff_dvd hf_pos.ne' hp1_pos.ne']
  intro q
  by_cases hq_dvd_f : q.Prime ∧ q ∣ f
  · obtain ⟨hq_prime, hqf⟩ := hq_dvd_f
    obtain ⟨a, h_pow, _, h_gcd⟩ := h_witness q ⟨hq_prime, hqf⟩
    have hp_gt1 : 1 < p := hp.one_lt
    have h_pow_p := lemma_modpow_mod_divisibility a (n - 1) n p (by omega) hp_gt1 hp_dvd h_pow
    obtain ⟨d, hd_pos, hd_pow, hd_least, hd_dvd⟩ :=
      lemma_order_exists a (n - 1) p hp_gt1 hn1_pos h_pow_p
    have h_d_dvd_p1 := lemma_order_dvd_p_minus_1 a d p hp hd_pos hd_least hd_pow
    have h_not_dvd_q : ¬ (d ∣ (n - 1) / q) := by
      rintro ⟨k, hk⟩
      have h_pow_div : a ^ ((n - 1) / q) % p = 1 := by
        have := lemma_modpow_add_mul a k d 0 p hp_gt1 hd_pow
        rw [add_zero, Nat.mul_comm k d, ← hk] at this
        rw [this]; exact Nat.mod_eq_of_lt hp_gt1
      have h_mod_mod : (a ^ ((n - 1) / q) % n) % p = 1 := by
        rw [Nat.mod_mod_of_dvd _ hp_dvd]; exact h_pow_div
      have h_p_dvd_sub : p ∣ a ^ ((n - 1) / q) % n - 1 := by
        have hdm := Nat.div_add_mod (a ^ ((n - 1) / q) % n) p
        rw [h_mod_mod] at hdm; exact ⟨(a ^ ((n - 1) / q) % n) / p, by omega⟩
      have h_p_dvd_gcd := Nat.dvd_gcd h_p_dvd_sub hp_dvd
      rw [h_gcd] at h_p_dvd_gcd; exact hp.not_dvd_one h_p_dvd_gcd
    have hq_dvd_n1 : q ∣ n - 1 := dvd_trans hqf ⟨r_val, h_eq⟩
    have hdiv_pos : 0 < (n - 1) / q :=
      Nat.div_pos (Nat.le_of_dvd hn1_pos hq_dvd_n1) hq_prime.pos
    have h_n1_le_d : (n - 1).factorization q ≤ d.factorization q := by
      by_contra hlt; push Not at hlt; apply h_not_dvd_q
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hdiv_pos.ne']
      intro r
      have hfac_n1 :
          (n - 1).factorization r = q.factorization r + ((n - 1) / q).factorization r := by
        conv_lhs => rw [← Nat.mul_div_cancel' hq_dvd_n1]
        rw [Nat.factorization_mul hq_prime.ne_zero hdiv_pos.ne', Finsupp.add_apply]
      have hd_le_n1 := (Nat.factorization_le_iff_dvd hd_pos.ne' hn1_pos.ne').mpr hd_dvd r
      by_cases hrq : r = q
      · subst hrq; rw [hq_prime.factorization_self] at hfac_n1; omega
      · have hq0 : q.factorization r = 0 := by
          rw [hq_prime.factorization, Finsupp.single_eq_of_ne hrq]
        rw [hq0, zero_add] at hfac_n1; omega
    have hf_le_n1 := (Nat.factorization_le_iff_dvd hf_pos.ne' hn1_pos.ne').mpr ⟨r_val, h_eq⟩ q
    have hd_le_p1 := (Nat.factorization_le_iff_dvd hd_pos.ne' hp1_pos.ne').mpr h_d_dvd_p1 q
    omega
  · have hfq0 : f.factorization q = 0 := by
      by_cases hqp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq_dvd_f ⟨hqp, h⟩)
      · exact Nat.factorization_eq_zero_of_not_prime f hqp
    omega

/-- Multi-witness Pocklington `F^2 > n - 1` primality certificate theorem allowing a
    distinct witness base `a_q` for each prime factor `q ∣ f`. -/
@[ualbf_core_theorem]
theorem lemma_pocklington_certificate_multi (n f r_val : ℕ) (hn : 1 < n)
    (h_eq : n - 1 = f * r_val) (h_gt : r_val < f)
    (h_witness : ∀ q, q.Prime ∧ q ∣ f →
      ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧
        a ^ ((n - 1) / q) % n ≠ 1 ∧
        Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    n.Prime := by
  by_contra h_not_prime
  obtain ⟨p, hp_prime, hp_dvd, hp_sq⟩ := lemma_composite_has_prime_factor_le_sqrt n hn h_not_prime
  have hf_dvd_p1 :=
    lemma_pocklington_prime_factor_dvd_multi n f r_val p hn h_eq hp_prime hp_dvd h_witness
  have hf_le_p1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hf_dvd_p1
  exact lemma_square_comparison_contradiction p f n hp_sq
    (lemma_f_squared_gt_n_minus_1 f r_val n h_eq h_gt) (by have := hp_prime.one_lt; omega)

/-- Multi-witness Brillhart–Lehmer–Selfridge (1975) `F^3 > n - 1` primality certificate
    theorem allowing a distinct witness base `a_q` for each prime factor `q ∣ f`. -/
@[ualbf_core_theorem]
theorem lemma_bls_certificate_multi (n f r_val : ℕ) (hn : 1 < n) (h_eq : n - 1 = f * r_val)
    (hf_even : 2 ∣ f) (hr_odd : r_val % 2 = 1) (h_cube : n - 1 < f * f * f)
    (h_witness : ∀ q, q.Prime ∧ q ∣ f →
      ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧
        a ^ ((n - 1) / q) % n ≠ 1 ∧
        Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1)
    (h_nosq :
      let s := r_val / (2 * f)
      let r := r_val % (2 * f)
      s = 0 ∨ f < r ∨ r * r < 8 * s ∨ ∀ t : ℕ, t * t ≠ r * r - 8 * s) :
    n.Prime := by
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp at h_eq; omega)
  by_contra h_not_prime
  obtain ⟨p₁, hp₁, ⟨m, hm_eq⟩, _⟩ := lemma_composite_has_prime_factor_le_sqrt n hn h_not_prime
  have hm_gt1 : 1 < m := by
    by_contra hle; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp at hm_eq; omega
    · simp at hm_eq; exact h_not_prime (hm_eq ▸ hp₁)
  obtain ⟨c₁, hc₁⟩ :=
    lemma_pocklington_prime_factor_dvd_multi n f r_val p₁ hn h_eq hp₁ ⟨m, hm_eq⟩ h_witness
  have hp₁_val : p₁ = c₁ * f + 1 := by have := hp₁.one_lt; rw [mul_comm] at hc₁; omega
  have hc₁_pos : 1 ≤ c₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hp₁_val; exact hp₁.ne_one hp₁_val)
  have hm_prime : m.Prime := by
    by_contra hm_not_prime
    obtain ⟨p₂, hp₂, ⟨k, hk_eq⟩, _⟩ :=
      lemma_composite_has_prime_factor_le_sqrt m hm_gt1 hm_not_prime
    have hk_gt1 : 1 < k := by
      by_contra hle; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp at hk_eq; omega
      · simp at hk_eq; exact hm_not_prime (hk_eq ▸ hp₂)
    obtain ⟨p₃, hp₃, hp₃_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hm_n : m ∣ n := ⟨p₁, by rw [hm_eq, mul_comm]⟩
    have hp₂_mod := lemma_pocklington_prime_factor_dvd_multi n f r_val p₂ hn h_eq hp₂
      (dvd_trans ⟨k, hk_eq⟩ hm_n) h_witness
    have hp₃_mod := lemma_pocklington_prime_factor_dvd_multi n f r_val p₃ hn h_eq hp₃
      (dvd_trans hp₃_dvd (dvd_trans ⟨p₂, by rw [hk_eq, mul_comm]⟩ hm_n)) h_witness
    have hp₁_ge : f + 1 ≤ p₁ := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₁.one_lt) ⟨c₁, hc₁⟩; omega
    have hp₂_ge : f + 1 ≤ p₂ := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₂.one_lt) hp₂_mod; omega
    have hp₃_ge : f + 1 ≤ p₃ := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₃.one_lt) hp₃_mod; omega
    have hm_ge : (f + 1) * (f + 1) ≤ m := by
      rw [hk_eq]; exact Nat.mul_le_mul hp₂_ge (le_trans hp₃_ge (Nat.le_of_dvd (by omega) hp₃_dvd))
    have hn_ge : (f + 1) * (f + 1) * (f + 1) ≤ n := by
      rw [hm_eq]; calc (f + 1) * (f + 1) * (f + 1) = (f + 1) * ((f + 1) * (f + 1)) := by ring
        _ ≤ p₁ * m := Nat.mul_le_mul hp₁_ge hm_ge
    have : (f + 1) * (f + 1) * (f + 1) = f * f * f + 3 * f * f + 3 * f + 1 := by ring
    omega
  obtain ⟨c₂, hc₂⟩ := lemma_pocklington_prime_factor_dvd_multi n f r_val m hn h_eq hm_prime
    ⟨p₁, by rw [hm_eq, mul_comm]⟩ h_witness
  have hm_val : m = c₂ * f + 1 := by have := hm_prime.one_lt; rw [mul_comm] at hc₂; omega
  have hc₂_pos : 1 ≤ c₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at hm_val; exact hm_prime.ne_one hm_val)
  have hr_formula : r_val = c₁ * c₂ * f + (c₁ + c₂) := by
    have hn_exp : n = f * (c₁ * c₂ * f + (c₁ + c₂)) + 1 := by rw [hm_eq, hp₁_val, hm_val]; ring
    exact Nat.eq_of_mul_eq_mul_left hf_pos (by omega)
  have hr_lt_fsq : r_val < f * f := Nat.lt_of_mul_lt_mul_left
    (by calc f * r_val = n - 1 := h_eq.symm
          _ < f * f * f := h_cube
          _ = f * (f * f) := by ring)
  have hc_prod_lt : c₁ * c₂ < f := by
    by_contra hge; have := Nat.mul_le_mul_right f (Nat.le_of_not_lt hge); omega
  have hc_sum_le : c₁ + c₂ ≤ f := by
    have : c₁ + c₂ ≤ c₁ * c₂ + 1 := by zify [hc₁_pos, hc₂_pos]; nlinarith
    omega
  have hc_sum_odd : (c₁ + c₂) % 2 = 1 := by
    obtain ⟨f', hf'⟩ := hf_even
    have : r_val = 2 * (c₁ * c₂ * f') + (c₁ + c₂) := by rw [hr_formula, hf']; ring
    omega
  obtain ⟨k, hk⟩ : 2 ∣ c₁ * c₂ := by
    by_cases h1 : c₁ % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) c₂
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) c₁
  have hk_pos : 1 ≤ k := by have := Nat.mul_pos hc₁_pos hc₂_pos; omega
  have hr_decomp : r_val = (2 * f) * k + (c₁ + c₂) := by rw [hr_formula, hk]; ring
  have hsum_lt_2f : c₁ + c₂ < 2 * f := by omega
  have hs_eq : r_val / (2 * f) = k := by
    rw [hr_decomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsum_lt_2f, add_zero]
  have hrem_eq : r_val % (2 * f) = c₁ + c₂ := by
    rw [hr_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt_2f]
  dsimp only at h_nosq; rw [hs_eq, hrem_eq] at h_nosq
  have hdisc : (c₁ + c₂) * (c₁ + c₂) = 8 * k + (c₁ - c₂) * (c₁ - c₂) ∨
      (c₁ + c₂) * (c₁ + c₂) = 8 * k + (c₂ - c₁) * (c₂ - c₁) := by
    by_cases hle : c₂ ≤ c₁
    · left; zify [hle]; linear_combination -4 * (by exact_mod_cast hk.symm : (2 * k : ℤ) = c₁ * c₂)
    · right; have hle' : c₁ ≤ c₂ := by omega
      zify [hle']; linear_combination -4 * (by exact_mod_cast hk.symm : (2 * k : ℤ) = c₁ * c₂)
  rcases h_nosq with hk0 | hgt_f | hlt_8k | hnot_sq
  · omega
  · omega
  · rcases hdisc with hd | hd <;> omega
  · rcases hdisc with hd | hd
    · exact hnot_sq (c₁ - c₂) (by omega)
    · exact hnot_sq (c₂ - c₁) (by omega)

/-! ### Part 3: Soundness of `checkPrimalityCert` and `checkCompositenessWitness` -/

theorem prodPrimePowsMulti_mem_dvd (factors : List (ℕ × ℕ × ℕ)) (q : ℕ) (hq : q.Prime)
    (hdvd : q ∣ prodPrimePowsMulti factors) (hall : ∀ pe ∈ factors, pe.1.Prime) :
    ∃ pe ∈ factors, pe.1 = q := by
  induction factors with
  | nil => simp [prodPrimePowsMulti] at hdvd; exact absurd hdvd hq.ne_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e, a⟩
    simp only [prodPrimePowsMulti, nat_mul_eq, nat_pow_eq] at hdvd
    rcases hq.dvd_mul.mp hdvd with hd1 | hd2
    · have hp : p.Prime := hall (p, e, a) (by simp)
      have heq := (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hd1)).resolve_left hq.ne_one
      exact ⟨(p, e, a), by simp, heq.symm⟩
    · obtain ⟨pe', hmem, hpeq⟩ := ih hd2 (fun x hx => hall x (by simp [hx]))
      exact ⟨pe', by simp [hmem], hpeq⟩

private lemma bls_nosq_of_eq {f r blsS blsR : ℕ}
    (hS : blsS = r / (2 * f)) (hR : blsR = r % (2 * f)) (h : checkBlsNoSquare f blsS blsR = true) :
    let s := r / (2 * f); let r' := r % (2 * f)
    s = 0 ∨ f < r' ∨ r' * r' < 8 * s ∨ ∀ t : ℕ, t * t ≠ r' * r' - 8 * s := by
  dsimp only; rw [← hS, ← hR]; exact checkBlsNoSquare_sound f blsS blsR h

mutual
  /-- Global soundness theorem for the pure-Init Pocklington/BLS (single- and multi-witness)
      primality certificate checker. -/
  @[ualbf_core_theorem]
  theorem checkPrimalityCert_sound :
      ∀ cert : PrimalityCert, checkPrimalityCert cert = true → cert.target.Prime
    | .smallPrime n, h => isPrimeSmall_sound n h
    | .pocklington n a f r factors subCerts, h => by
      unfold checkPrimalityCert at h
      rcases cond_false_true h with ⟨hn, h⟩; rcases cond_false_true h with ⟨hfr, h⟩
      rcases cond_false_true h with ⟨hrf, h⟩; rcases cond_false_true h with ⟨hprod, h⟩
      rcases cond_false_true h with ⟨hpow, h⟩
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at hn hfr hrf hprod hpow
      rw [modPow_sound a (n - 1) n hn] at hpow
      have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
      apply lemma_pocklington_certificate n a f r hn hfr.symm hrf hpow
      intro q ⟨hq_prime, hq_dvd⟩; rw [← hprod] at hq_dvd
      obtain ⟨pe, hmem, hpeq⟩ :=
        prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
      rw [← hpeq]; exact (hfacs pe hmem).2
    | .bls n a f r blsS blsR factors subCerts, h => by
      unfold checkPrimalityCert at h; dsimp only at h
      rcases cond_false_true h with ⟨hn, h⟩; rcases cond_false_true h with ⟨hfr, h⟩
      rcases cond_false_true h with ⟨hfeven, h⟩; rcases cond_false_true h with ⟨hrodd, h⟩
      rcases cond_false_true h with ⟨hcube, h⟩; rcases cond_false_true h with ⟨hblsS, h⟩
      rcases cond_false_true h with ⟨hblsR, h⟩; rcases cond_false_true h with ⟨hnosq, h⟩
      rcases cond_false_true h with ⟨hprod, h⟩; rcases cond_false_true h with ⟨hpow, h⟩
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq, nat_mod_eq,
        nat_div_eq, decide_eq_true_eq, beq_iff_eq] at hn hfr hfeven hrodd hcube hblsS hblsR hprod hpow
      rw [modPow_sound a (n - 1) n hn] at hpow
      have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
      apply lemma_bls_certificate n a f r hn hfr.symm (Nat.dvd_of_mod_eq_zero hfeven) hrodd hcube
        hpow _ (bls_nosq_of_eq hblsS hblsR hnosq)
      intro q ⟨hq_prime, hq_dvd⟩; rw [← hprod] at hq_dvd
      obtain ⟨pe, hmem, hpeq⟩ :=
        prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
      rw [← hpeq]; exact (hfacs pe hmem).2
    | .pocklingtonMulti n f r factors subCerts, h => by
      unfold checkPrimalityCert at h
      rcases cond_false_true h with ⟨hn, h⟩; rcases cond_false_true h with ⟨hfr, h⟩
      rcases cond_false_true h with ⟨hrf, h⟩; rcases cond_false_true h with ⟨hprod, h⟩
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at hn hfr hrf hprod
      have hfacs := checkPocklingtonFactorsMulti_sound n factors subCerts hn h
      apply lemma_pocklington_certificate_multi n f r hn hfr.symm hrf
      intro q ⟨hq_prime, hq_dvd⟩; rw [← hprod] at hq_dvd
      obtain ⟨pe, hmem, hpeq⟩ :=
        prodPrimePowsMulti_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
      rw [← hpeq]; exact ⟨pe.2.2, (hfacs pe hmem).2⟩
    | .blsMulti n f r blsS blsR factors subCerts, h => by
      unfold checkPrimalityCert at h; dsimp only at h
      rcases cond_false_true h with ⟨hn, h⟩; rcases cond_false_true h with ⟨hfr, h⟩
      rcases cond_false_true h with ⟨hfeven, h⟩; rcases cond_false_true h with ⟨hrodd, h⟩
      rcases cond_false_true h with ⟨hcube, h⟩; rcases cond_false_true h with ⟨hblsS, h⟩
      rcases cond_false_true h with ⟨hblsR, h⟩; rcases cond_false_true h with ⟨hnosq, h⟩
      rcases cond_false_true h with ⟨hprod, h⟩
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq, nat_mod_eq,
        nat_div_eq, decide_eq_true_eq, beq_iff_eq] at hn hfr hfeven hrodd hcube hblsS hblsR hprod
      have hfacs := checkPocklingtonFactorsMulti_sound n factors subCerts hn h
      apply lemma_bls_certificate_multi n f r hn hfr.symm (Nat.dvd_of_mod_eq_zero hfeven) hrodd
        hcube _ (bls_nosq_of_eq hblsS hblsR hnosq)
      intro q ⟨hq_prime, hq_dvd⟩; rw [← hprod] at hq_dvd
      obtain ⟨pe, hmem, hpeq⟩ :=
        prodPrimePowsMulti_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
      rw [← hpeq]; exact ⟨pe.2.2, (hfacs pe hmem).2⟩

  theorem checkPocklingtonFactors_sound (n a : Nat) :
      ∀ (factors : List (Nat × Nat)) (subCerts : List PrimalityCert),
      1 < n → checkPocklingtonFactors n a factors subCerts = true →
      ∀ pe ∈ factors, pe.1.Prime ∧
        a ^ ((n - 1) / pe.1) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / pe.1) % n - 1) n = 1
    | [], [], _, _, _, hmem => by simp at hmem
    | (q, e) :: fs, c :: cs, hn, h, pe, hmem => by
      unfold checkPocklingtonFactors at h; dsimp only at h
      rcases cond_false_true h with ⟨_, h⟩; rcases cond_false_true h with ⟨hctarget, h⟩
      rcases cond_false_true h with ⟨hcvalid, h⟩; rcases cond_false_true h with ⟨hxne1, h⟩
      rcases cond_false_true h with ⟨hgcd1, h⟩
      simp only [nat_beq_eq_beq, nat_div_eq, nat_sub_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at hctarget hxne1 hgcd1
      have hqprime : q.Prime := by rw [← hctarget]; exact checkPrimalityCert_sound c hcvalid
      rw [modPow_sound a ((n - 1) / q) n hn] at hxne1 hgcd1
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨hqprime, hxne1, hgcd1⟩
      · exact checkPocklingtonFactors_sound n a fs cs hn h pe hrest
    | [], _ :: _, _, h, _, _ => by simp [checkPocklingtonFactors] at h
    | _ :: _, [], _, h, _, _ => by simp [checkPocklingtonFactors] at h

  theorem checkPocklingtonFactorsMulti_sound (n : Nat) :
      ∀ (factors : List (Nat × Nat × Nat)) (subCerts : List PrimalityCert),
      1 < n → checkPocklingtonFactorsMulti n factors subCerts = true →
      ∀ pe ∈ factors, pe.1.Prime ∧ pe.2.2 ^ (n - 1) % n = 1 ∧
        pe.2.2 ^ ((n - 1) / pe.1) % n ≠ 1 ∧ Nat.gcd (pe.2.2 ^ ((n - 1) / pe.1) % n - 1) n = 1
    | [], [], _, _, _, hmem => by simp at hmem
    | (q, e, a) :: fs, c :: cs, hn, h, pe, hmem => by
      unfold checkPocklingtonFactorsMulti at h; dsimp only at h
      rcases cond_false_true h with ⟨_, h⟩; rcases cond_false_true h with ⟨hctarget, h⟩
      rcases cond_false_true h with ⟨hcvalid, h⟩; rcases cond_false_true h with ⟨hpow1, h⟩
      rcases cond_false_true h with ⟨hxne1, h⟩; rcases cond_false_true h with ⟨hgcd1, h⟩
      simp only [nat_beq_eq_beq, nat_div_eq, nat_sub_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at hctarget hpow1 hxne1 hgcd1
      have hqprime : q.Prime := by rw [← hctarget]; exact checkPrimalityCert_sound c hcvalid
      rw [modPow_sound a (n - 1) n hn] at hpow1
      rw [modPow_sound a ((n - 1) / q) n hn] at hxne1 hgcd1
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨hqprime, hpow1, hxne1, hgcd1⟩
      · exact checkPocklingtonFactorsMulti_sound n fs cs hn h pe hrest
    | [], _ :: _, _, h, _, _ => by simp [checkPocklingtonFactorsMulti] at h
    | _ :: _, [], _, h, _, _ => by simp [checkPocklingtonFactorsMulti] at h
end

theorem checkPrimeFactorCerts_sound (fs : List (Nat × Nat)) (cs : List PrimalityCert)
    (h : checkPrimeFactorCerts fs cs = true) : ∀ pe ∈ fs, pe.1.Prime := by
  induction fs generalizing cs with
  | nil => intro _ hm; simp at hm
  | cons pe rest ih =>
    cases cs with
    | nil => simp [checkPrimeFactorCerts] at h
    | cons c cs' =>
      rcases pe with ⟨p, e⟩; unfold checkPrimeFactorCerts at h
      rcases cond_false_true h with ⟨htarget, h⟩; rcases cond_false_true h with ⟨hcert, h⟩
      simp only [nat_beq_eq_beq, beq_iff_eq] at htarget
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
      · rw [← htarget]; exact checkPrimalityCert_sound c hcert
      · exact ih cs' h x hmem

private lemma mrNoNeg1_sound (n a d steps : Nat) :
    ∀ k x, x = a ^ (2 ^ k * d) % n → mrNoNeg1 n steps x = true →
    ∀ j < steps, a ^ (2 ^ (k + j) * d) % n ≠ n - 1 := by
  induction steps with
  | zero => intro _ _ _ _ j hj; omega
  | succ steps' ih =>
    intro k x hx hmr j hj
    unfold mrNoNeg1 at hmr; rw [cond_eq_ite, nat_beq_eq_beq, nat_sub_eq] at hmr
    split at hmr
    · simp at hmr
    · rename_i hne; simp only [beq_iff_eq] at hne
      cases j with
      | zero => simp only [Nat.add_zero]; rwa [← hx]
      | succ j' =>
        have hsq : Nat.mod (Nat.mul x x) n = a ^ (2 ^ (k + 1) * d) % n := by
          rw [nat_mod_eq, nat_mul_eq, hx, ← Nat.mul_mod,
            show a ^ (2 ^ (k + 1) * d) = a ^ (2 ^ k * d) * a ^ (2 ^ k * d) by
              rw [pow_succ, show 2 ^ k * 2 * d = 2 ^ k * d + 2 ^ k * d by ring, pow_add]]
        have hstep := ih (k + 1) (Nat.mod (Nat.mul x x) n) hsq hmr j' (by omega)
        rwa [show k + 1 + j' = k + (j' + 1) by omega] at hstep

/-- Global soundness theorem for the pure-Init arbitrary-precision compositeness witness checker. -/
@[ualbf_core_theorem]
theorem checkCompositenessWitness_sound (w : CompositenessWitness)
    (h : checkCompositenessWitness w = true) : ¬ w.candidate.Prime := by
  unfold checkCompositenessWitness at h
  cases hk : w.kind with
  | divisor =>
    rw [hk] at h; rcases cond_false_true h with ⟨h1w, h⟩; rcases cond_false_true h with ⟨hwn, h⟩
    simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, decide_eq_true_eq,
      beq_iff_eq] at h1w hwn h
    exact lemma_divisor_composite w.candidate w.witness h1w hwn (Nat.dvd_of_mod_eq_zero h)
  | millerRabin =>
    rw [hk] at h
    rcases cond_false_true h with ⟨hn2, h⟩; rcases cond_false_true h with ⟨_, h⟩
    rcases cond_false_true h with ⟨h1w, h⟩; rcases cond_false_true h with ⟨hwn, h⟩
    dsimp only at h
    rcases cond_false_true h with ⟨hs1, h⟩; rcases cond_false_true h with ⟨hx0_ne1, h⟩
    simp only [nat_blt_eq_decide, nat_ble_eq_decide, nat_beq_eq_beq, nat_sub_eq,
      decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hn2 h1w hwn hs1 hx0_ne1
    simp only [nat_sub_eq] at h
    set sd := stripTwos (w.candidate - 1)
    have hsd : w.candidate - 1 = 2 ^ sd.1 * sd.2 := (stripTwos_spec _).symm
    rw [modPow_sound w.witness sd.2 w.candidate (by omega)] at hx0_ne1 h
    have hno_neg1 :
        ∀ r < sd.1, w.witness ^ (2 ^ r * sd.2) % w.candidate ≠ w.candidate - 1 := fun r hr => by
      simpa using mrNoNeg1_sound w.candidate w.witness sd.2 sd.1 0
        (w.witness ^ sd.2 % w.candidate) (by simp) h r hr
    exact lemma_miller_rabin_composite w.candidate w.witness sd.1 sd.2
      hn2 hs1 hsd h1w hwn hx0_ne1 hno_neg1

end NumberTheory.PrimalityCert
