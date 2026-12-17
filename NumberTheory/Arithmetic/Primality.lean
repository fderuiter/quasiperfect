import NumberTheory.Arithmetic.Order

/-!
# BLS & Miller-Rabin Primality, Divisor-Sum Squares & Mod-16 Character Helpers
-/

namespace NumberTheory.Arithmetic

open Finset
open Nat

/-- Brillhart–Lehmer–Selfridge (1975) `F^3 > n - 1` primality certificate theorem.
    Given `n - 1 = f * r_val` with `2 ∣ f`, `r_val` odd, `n - 1 < f^3`, Pocklington base
    conditions for `a`, and Euclidean quotient/remainder `s = r_val / (2 * f)`,
    `r = r_val % (2 * f)` ruling out `n = (c_1 * f + 1)(c_2 * f + 1)`, `n` is prime. -/
@[ualbf_core_theorem]
theorem lemma_bls_certificate (n a f r_val : ℕ) (hn : 1 < n) (h_eq : n - 1 = f * r_val)
    (hf_even : 2 ∣ f) (hr_odd : r_val % 2 = 1) (h_cube : n - 1 < f * f * f)
    (h_pow : a ^ (n - 1) % n = 1)
    (h_gcd : ∀ q, q.Prime ∧ q ∣ f →
      a ^ ((n - 1) / q) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1)
    (h_nosq :
      let s := r_val / (2 * f)
      let r := r_val % (2 * f)
      s = 0 ∨ f < r ∨ r * r < 8 * s ∨ ∀ t : ℕ, t * t ≠ r * r - 8 * s) :
    n.Prime := by
  have hf_pos : 0 < f := by
    by_contra h0
    have : f = 0 := by omega
    rw [this, zero_mul] at h_eq
    omega
  by_contra h_not_prime
  obtain ⟨p₁, hp₁, hp₁_dvd, _⟩ := lemma_composite_has_prime_factor_le_sqrt n hn h_not_prime
  obtain ⟨m, hm_eq⟩ := hp₁_dvd
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 0 ∨ m = 1 := by omega
    rcases hm1 with rfl | rfl
    · simp at hm_eq; omega
    · simp at hm_eq; exact h_not_prime (hm_eq ▸ hp₁)
  have hp₁_mod : f ∣ p₁ - 1 :=
    lemma_pocklington_prime_factor_dvd n a f r_val p₁ hn h_eq hp₁ ⟨m, hm_eq⟩ h_pow h_gcd
  obtain ⟨c₁, hc₁⟩ := hp₁_mod
  have hp₁_val : p₁ = c₁ * f + 1 := by
    have := hp₁.one_lt
    rw [mul_comm] at hc₁
    omega
  have hc₁_pos : 1 ≤ c₁ := by
    by_contra h0
    have : c₁ = 0 := by omega
    rw [this, zero_mul, zero_add] at hp₁_val
    exact hp₁.ne_one hp₁_val
  -- Every prime factor of m also satisfies f ∣ q - 1, so m must be prime (otherwise n ≥ (f+1)^3).
  have hm_prime : m.Prime := by
    by_contra hm_not_prime
    obtain ⟨p₂, hp₂, hp₂_dvd, _⟩ := lemma_composite_has_prime_factor_le_sqrt m hm_gt1 hm_not_prime
    obtain ⟨k, hk_eq⟩ := hp₂_dvd
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl
      · simp at hk_eq; omega
      · simp at hk_eq; exact hm_not_prime (hk_eq ▸ hp₂)
    obtain ⟨p₃, hp₃, hp₃_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hm_n : m ∣ n := ⟨p₁, by rw [hm_eq, mul_comm]⟩
    have hp₂_n : p₂ ∣ n := dvd_trans ⟨k, hk_eq⟩ hm_n
    have hk_m : k ∣ m := ⟨p₂, by rw [hk_eq, mul_comm]⟩
    have hp₃_n : p₃ ∣ n := dvd_trans hp₃_dvd (dvd_trans hk_m hm_n)
    have hp₂_mod : f ∣ p₂ - 1 :=
      lemma_pocklington_prime_factor_dvd n a f r_val p₂ hn h_eq hp₂ hp₂_n h_pow h_gcd
    have hp₃_mod : f ∣ p₃ - 1 :=
      lemma_pocklington_prime_factor_dvd n a f r_val p₃ hn h_eq hp₃ hp₃_n h_pow h_gcd
    have hp₁_ge : f + 1 ≤ p₁ := by
      have h1 : f ≤ p₁ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₁.one_lt) ⟨c₁, hc₁⟩
      omega
    have hp₂_ge : f + 1 ≤ p₂ := by
      have h2 : f ≤ p₂ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₂.one_lt) hp₂_mod
      omega
    have hp₃_ge : f + 1 ≤ p₃ := by
      have h3 : f ≤ p₃ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₃.one_lt) hp₃_mod
      omega
    have hk_ge : p₃ ≤ k := Nat.le_of_dvd (by omega) hp₃_dvd
    have hm_ge : (f + 1) * (f + 1) ≤ m := by
      rw [hk_eq]
      exact Nat.mul_le_mul hp₂_ge (le_trans hp₃_ge hk_ge)
    have hn_ge : (f + 1) * (f + 1) * (f + 1) ≤ n := by
      rw [hm_eq]
      calc (f + 1) * (f + 1) * (f + 1)
          = (f + 1) * ((f + 1) * (f + 1)) := by ring
        _ ≤ p₁ * m := Nat.mul_le_mul hp₁_ge hm_ge
    have h_exp : (f + 1) * (f + 1) * (f + 1) = f * f * f + 3 * f * f + 3 * f + 1 := by ring
    omega
  have hm_mod : f ∣ m - 1 :=
    lemma_pocklington_prime_factor_dvd n a f r_val m hn h_eq hm_prime ⟨p₁, by rw [hm_eq, mul_comm]⟩ h_pow h_gcd
  obtain ⟨c₂, hc₂⟩ := hm_mod
  have hm_val : m = c₂ * f + 1 := by
    have := hm_prime.one_lt
    rw [mul_comm] at hc₂
    omega
  have hc₂_pos : 1 ≤ c₂ := by
    by_contra h0
    have : c₂ = 0 := by omega
    rw [this, zero_mul, zero_add] at hm_val
    exact hm_prime.ne_one hm_val
  -- Substitute n = (c₁ * f + 1) * (c₂ * f + 1) into n - 1 = f * r_val
  have hr_formula : r_val = c₁ * c₂ * f + (c₁ + c₂) := by
    have hn_exp : n = f * (c₁ * c₂ * f + (c₁ + c₂)) + 1 := by
      rw [hm_eq, hp₁_val, hm_val]
      ring
    have hfr : f * r_val = f * (c₁ * c₂ * f + (c₁ + c₂)) := by omega
    exact Nat.eq_of_mul_eq_mul_left hf_pos hfr
  -- From n - 1 < f^3 and n - 1 = f * r_val, we get r_val < f^2, so c₁ * c₂ < f and c₁ + c₂ ≤ f
  have hr_lt_fsq : r_val < f * f := by
    have : f * r_val < f * (f * f) := by
      calc f * r_val = n - 1 := h_eq.symm
        _ < f * f * f := h_cube
        _ = f * (f * f) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hc_prod_lt : c₁ * c₂ < f := by
    by_contra hge
    have h1 : f ≤ c₁ * c₂ := Nat.le_of_not_lt hge
    have h2 : f * f ≤ c₁ * c₂ * f := Nat.mul_le_mul_right f h1
    omega
  have hc_sum_le : c₁ + c₂ ≤ f := by
    have h1 : (c₁ - 1) * (c₂ - 1) ≥ 0 := Nat.zero_le _
    have h2 : c₁ + c₂ ≤ c₁ * c₂ + 1 := by
      zify [hc₁_pos, hc₂_pos]
      nlinarith
    omega
  -- Since 2 ∣ f and r_val is odd, c₁ + c₂ is odd, so c₁ * c₂ is even
  obtain ⟨f_half, hf_half⟩ := hf_even
  have hc_sum_odd : (c₁ + c₂) % 2 = 1 := by
    have h_even_term : c₁ * c₂ * (2 * f_half) = 2 * (c₁ * c₂ * f_half) := by ring
    rw [hr_formula, hf_half, h_even_term] at hr_odd
    omega
  have hc_prod_even : 2 ∣ c₁ * c₂ := by
    have hpar : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
    rcases hpar with h1 | h2
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) c₂
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) c₁
  obtain ⟨s', hs'⟩ := hc_prod_even
  have hs'_pos : 1 ≤ s' := by
    have : 1 ≤ c₁ * c₂ := Nat.mul_pos hc₁_pos hc₂_pos
    omega
  have hr_div_form : r_val = (2 * f) * s' + (c₁ + c₂) := by
    rw [hr_formula, hs']
    ring
  have h2f_pos : 0 < 2 * f := by omega
  have h_sum_lt_2f : c₁ + c₂ < 2 * f := by omega
  have hs_eq : r_val / (2 * f) = s' := by
    rw [hr_div_form, Nat.mul_add_div h2f_pos, Nat.div_eq_of_lt h_sum_lt_2f, add_zero]
  have hr_eq : r_val % (2 * f) = c₁ + c₂ := by
    rw [hr_div_form, Nat.mul_add_mod, Nat.mod_eq_of_lt h_sum_lt_2f]
  dsimp only at h_nosq
  rw [hs_eq, hr_eq] at h_nosq
  have h8s : 8 * s' = 4 * (c₁ * c₂) := by omega
  have hsq_ge : 8 * s' ≤ (c₁ + c₂) * (c₁ + c₂) := by
    have h4 : 4 * (c₁ * c₂) ≤ (c₁ + c₂) * (c₁ + c₂) := by
      zify
      nlinarith [sq_nonneg ((c₁ : ℤ) - c₂)]
    omega
  rcases h_nosq with h_s0 | h_rgt | h_lt8 | h_nsq
  · omega
  · omega
  · omega
  · -- (c₁ + c₂)^2 - 8 * s' = (c₁ - c₂)^2 (or (c₂ - c₁)^2)
    by_cases hle : c₂ ≤ c₁
    · apply h_nsq (c₁ - c₂)
      zify [hle, hsq_ge]
      rw [show (8 : ℤ) * s' = 4 * ((c₁ : ℤ) * c₂) by exact_mod_cast h8s]
      ring
    · have hlt : c₁ < c₂ := Nat.lt_of_not_le hle
      apply h_nsq (c₂ - c₁)
      zify [le_of_lt hlt, hsq_ge]
      rw [show (8 : ℤ) * s' = 4 * ((c₁ : ℤ) * c₂) by exact_mod_cast h8s]
      ring

/-- Any nontrivial divisor `1 < d < n` proves `n` is not prime. -/
@[ualbf_core_theorem]
theorem lemma_divisor_composite (n d : ℕ) (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

/-- Miller–Rabin compositeness witness soundness:
    if `n > 2` with `n - 1 = 2^s * d` (`s ≥ 1`), `1 < a < n`, `a^d % n ≠ 1`,
    and `∀ r < s, a^(2^r * d) % n ≠ n - 1`, then `n` is not prime. -/
@[ualbf_core_theorem]
theorem lemma_miller_rabin_composite (n a s d : ℕ) (hn : 2 < n) (_hs : 1 ≤ s)
    (heq : n - 1 = 2 ^ s * d) (ha1 : 1 < a) (han : a < n)
    (h0 : a ^ d % n ≠ 1)
    (h_no_neg1 : ∀ r < s, a ^ (2 ^ r * d) % n ≠ n - 1) :
    ¬ n.Prime := by
  intro hp
  have h_not_dvd : ¬ n ∣ a := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h_flt : a ^ (2 ^ s * d) % n = 1 := by
    rw [← heq]
    exact lemma_fermat_little_theorem a n hp h_not_dvd
  -- Find the least `r ≤ s` such that `a ^ (2 ^ r * d) % n = 1`.
  have h_exists : ∃ r, a ^ (2 ^ r * d) % n = 1 := ⟨s, h_flt⟩
  let r := Nat.find h_exists
  have hr_spec : a ^ (2 ^ r * d) % n = 1 := Nat.find_spec h_exists
  have hr_le : r ≤ s := Nat.find_min' h_exists h_flt
  have hr_pos : 1 ≤ r := by
    by_contra hle
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, one_mul] at hr_spec
    exact h0 hr_spec
  set k := r - 1
  have hk_lt_r : k < r := by omega
  have hk_lt_s : k < s := by omega
  have hr_eq : r = k + 1 := by omega
  have hk_ne1 : a ^ (2 ^ k * d) % n ≠ 1 := Nat.find_min h_exists hk_lt_r
  have hk_nen1 : a ^ (2 ^ k * d) % n ≠ n - 1 := h_no_neg1 k hk_lt_s
  set x := a ^ (2 ^ k * d) % n
  have hx_lt : x < n := Nat.mod_lt _ (by omega)
  have hx_pos : 0 < x := by
    by_contra hx0
    have hxeq0 : x = 0 := by omega
    have hn_dvd_pow : n ∣ a ^ (2 ^ k * d) := Nat.dvd_of_mod_eq_zero hxeq0
    exact h_not_dvd (hp.dvd_of_dvd_pow hn_dvd_pow)
  have hx_sq_mod : (x * x) % n = 1 := by
    have hpow : a ^ (2 ^ r * d) = a ^ (2 ^ k * d) * a ^ (2 ^ k * d) := by
      rw [hr_eq, pow_succ, show 2 ^ k * 2 * d = 2 ^ k * d + 2 ^ k * d by ring, pow_add]
    calc (x * x) % n = (a ^ (2 ^ k * d) * a ^ (2 ^ k * d)) % n := by
          rw [← Nat.mul_mod]
      _ = a ^ (2 ^ r * d) % n := by rw [← hpow]
      _ = 1 := hr_spec
  have hn_dvd_sq : n ∣ (x - 1) * (x + 1) := by
    have h_eq_sq : (x - 1) * (x + 1) = x * x - 1 := by
      zify [show 1 ≤ x by omega, show 1 ≤ x * x by nlinarith]
      ring
    rw [h_eq_sq]
    have hmod_sub : (x * x - 1) % n = 0 := by
      have hdiv := Nat.div_add_mod (x * x) n
      rw [hx_sq_mod] at hdiv
      have : x * x - 1 = n * (x * x / n) := by omega
      rw [this]
      exact Nat.mul_mod_right n _
    exact Nat.dvd_of_mod_eq_zero hmod_sub
  rcases hp.dvd_mul.mp hn_dvd_sq with h_dvd_m1 | h_dvd_p1
  · have hm1_pos : 0 < x - 1 := by omega
    have := Nat.le_of_dvd hm1_pos h_dvd_m1
    omega
  · have hp1_pos : 0 < x + 1 := by omega
    have := Nat.le_of_dvd hp1_pos h_dvd_p1
    omega

/-- For any `z > 1`, `1`, `z`, and `z^2` are distinct divisors of `z^2`, so `σ(z^2) ≥ z^2 + z + 1`. -/
theorem sigma_sq_ge_sq_add_self_add_one (z : ℕ) (hz : 1 < z) :
    z ^ 2 + z + 1 ≤ sigma (z ^ 2) := by
  have hz2_ne : z ^ 2 ≠ 0 := by nlinarith
  have h1_lt_z : 1 < z := hz
  have hz_lt_z2 : z < z ^ 2 := by nlinarith
  have h_sub : ({1, z, z ^ 2} : Finset ℕ) ⊆ (z ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, hz2_ne⟩
    · exact ⟨⟨d, by ring⟩, hz2_ne⟩
    · exact ⟨dvd_rfl, hz2_ne⟩
  have h_sum_le : ∑ d ∈ ({1, z, z ^ 2} : Finset ℕ), d ≤ sigma (z ^ 2) := by
    unfold sigma
    exact Finset.sum_le_sum_of_subset h_sub
  have h1_ne : (1 : ℕ) ∉ ({z, z ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hz_ne : z ∉ ({z ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert h1_ne, Finset.sum_insert hz_ne, Finset.sum_singleton] at h_sum_le
  omega

/-- For any `z > 1`, `σ(z^2) = z^2 + z + 1` holds if and only if `z` is prime. -/
theorem sigma_sq_eq_sq_add_self_add_one_iff_prime (z : ℕ) (hz : 1 < z) :
    sigma (z ^ 2) = z ^ 2 + z + 1 ↔ Nat.Prime z := by
  constructor
  · intro h_eq
    by_contra h_not_prime
    obtain ⟨d, hd_dvd, hd_gt1, hd_lt_z⟩ := Nat.exists_dvd_of_not_prime2 hz h_not_prime
    have hz2_ne : z ^ 2 ≠ 0 := by nlinarith
    have hz_lt_z2 : z < z ^ 2 := by nlinarith
    have hd_dvd_z2 : d ∣ z ^ 2 := dvd_trans hd_dvd ⟨z, by ring⟩
    have h_sub : ({1, d, z, z ^ 2} : Finset ℕ) ⊆ (z ^ 2).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨one_dvd _, hz2_ne⟩
      · exact ⟨hd_dvd_z2, hz2_ne⟩
      · exact ⟨⟨x, by ring⟩, hz2_ne⟩
      · exact ⟨dvd_rfl, hz2_ne⟩
    have h_sum_le : ∑ x ∈ ({1, d, z, z ^ 2} : Finset ℕ), x ≤ sigma (z ^ 2) := by
      unfold sigma
      exact Finset.sum_le_sum_of_subset h_sub
    have h1_ne : (1 : ℕ) ∉ ({d, z, z ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hd_ne : d ∉ ({z, z ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hz_ne : z ∉ ({z ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.sum_insert h1_ne, Finset.sum_insert hd_ne, Finset.sum_insert hz_ne,
      Finset.sum_singleton] at h_sum_le
    omega
  · intro h_prime
    unfold sigma
    rw [Nat.sum_divisors_prime_pow h_prime]
    simp [Finset.sum_range_succ]
    ring

/-- Group isomorphism `χ₁₆ : {1, 3, 9, 11} ⊂ (ℤ/16ℤ)* → ℤ/4ℤ` mapping
    `1 ↦ 0, 3 ↦ 1, 9 ↦ 2, 11 ↦ 3` (and `0` outside `{1, 3, 9, 11}`). -/
def chi16 (x : ℕ) : ℕ :=
  match x % 16 with
  | 1 => 0
  | 3 => 1
  | 9 => 2
  | 11 => 3
  | _ => 0

/-- `χ₁₆` is a group homomorphism from `{1, 3, 9, 11} ⊂ (ℤ/16ℤ)*` onto `ℤ/4ℤ`. -/
@[ualbf_core_theorem]
theorem chi16_mul_hom {a b : ℕ}
    (ha : a % 8 = 1 ∨ a % 8 = 3) (hb : b % 8 = 1 ∨ b % 8 = 3) :
    chi16 (a * b) = (chi16 a + chi16 b) % 4 := by
  have ha16 : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 9 ∨ a % 16 = 11 := by omega
  have hb16 : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 9 ∨ b % 16 = 11 := by omega
  unfold chi16
  rw [Nat.mul_mod]
  rcases ha16 with h1 | h1 | h1 | h1 <;>
    rcases hb16 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

private lemma prod_mod_8_one_or_three {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x % 8 = 1 ∨ f x % 8 = 3) :
    (∏ x ∈ S, f x) % 8 = 1 ∨ (∏ x ∈ S, f x) % 8 = 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x % 8 = 1 ∨ f x % 8 = 3 :=
      fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hs := ih hfs
    rw [Finset.prod_insert ha, Nat.mul_mod]
    rcases hfa with h1 | h1 <;> rcases hs with h2 | h2 <;> simp [h1, h2]

/-- Homomorphism lifting `χ₁₆` to finite products of elements congruent to `1` or `3 (mod 8)`. -/
@[ualbf_core_theorem]
theorem prod_mod_16_of_mod_8 {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x % 8 = 1 ∨ f x % 8 = 3) :
    chi16 (∏ x ∈ S, f x) = (∑ x ∈ S, chi16 (f x)) % 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chi16]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x % 8 = 1 ∨ f x % 8 = 3 :=
      fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hs_mod8 := prod_mod_8_one_or_three s f hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [chi16_mul_hom hfa hs_mod8, ih hfs]
    omega

/-- For any odd natural number `m`, `2 * m^2 + 1 ≡ 3 (mod 16)`. -/
theorem two_mul_odd_sq_add_one_mod_16 {m : ℕ} (hm : m % 2 = 1) :
    (2 * m ^ 2 + 1) % 16 = 3 := by
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  have hsq : m ^ 2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hm8 with h | h | h | h <;> simp [h]
  omega

/-- `9` never divides `p ^ 2 + p + 1` for any natural number `p`. -/
@[ualbf_core_theorem]
theorem not_nine_dvd_sq_add_self_add_one (p : ℕ) : ¬ (9 ∣ p ^ 2 + p + 1) := by
  intro h
  have hmod : (p ^ 2 + p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hr : p % 9 < 9 := Nat.mod_lt p (by decide)
  have hdiv : p = 9 * (p / 9) + p % 9 := (Nat.div_add_mod p 9).symm
  have hred : (p ^ 2 + p + 1) % 9 = ((p % 9) ^ 2 + (p % 9) + 1) % 9 := by
    conv_lhs => rw [hdiv]
    have hexp :
        (9 * (p / 9) + p % 9) ^ 2 + (9 * (p / 9) + p % 9) + 1 =
          ((p % 9) ^ 2 + (p % 9) + 1) + 9 * (9 * (p / 9) ^ 2 + 2 * (p / 9) * (p % 9) + (p / 9)) := by
      ring
    rw [hexp, Nat.add_mul_mod_self_left]
  rw [hred] at hmod
  generalize p % 9 = r at hr hmod
  interval_cases r <;> simp at hmod

/-- If `p ≥ 1` and `p ^ 2 + p + 1 = R`, then `Nat.sqrt R ≤ p` (in fact `Nat.sqrt R = p`). -/
@[ualbf_core_theorem]
theorem nat_sqrt_le_of_sq_add_self_add_one_eq {p R : ℕ} (hp : 1 ≤ p)
    (h : p ^ 2 + p + 1 = R) : Nat.sqrt R ≤ p := by
  have hlt : R < (p + 1) * (p + 1) := by nlinarith
  have hsqrt_lt : Nat.sqrt R < p + 1 := Nat.sqrt_lt.mpr hlt
  omega

/-- If `p ≥ 1`, `p ^ 2 + p + 1 = R`, and `M ^ 2 ≤ R`, then `M ≤ p`. -/
theorem le_of_sq_le_sq_add_self_add_one {p R M : ℕ} (hp : 1 ≤ p)
    (h : p ^ 2 + p + 1 = R) (hM : M ^ 2 ≤ R) : M ≤ p := by
  have h1 : M ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by rwa [← sq])
  exact le_trans h1 (nat_sqrt_le_of_sq_add_self_add_one_eq hp h)

/-- If `p ≥ 1` and `p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R`, then `Nat.sqrt (Nat.sqrt R) ≤ p`. -/
@[ualbf_core_theorem]
theorem nat_sqrt_sqrt_le_of_pow_four_sum_eq {p R : ℕ} (hp : 1 ≤ p)
    (h : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R) : Nat.sqrt (Nat.sqrt R) ≤ p := by
  have hlt1 : R < ((p + 1) ^ 2) * ((p + 1) ^ 2) := by nlinarith
  have hsqrt1 : Nat.sqrt R < (p + 1) ^ 2 := Nat.sqrt_lt.mpr hlt1
  have hlt2 : Nat.sqrt R < (p + 1) * (p + 1) := by rwa [sq] at hsqrt1
  have hsqrt2 : Nat.sqrt (Nat.sqrt R) < p + 1 := Nat.sqrt_lt.mpr hlt2
  omega

/-- If `p ≥ 1`, `p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R`, and `M ^ 4 ≤ R`, then `M ≤ p`. -/
theorem le_of_pow_four_le_pow_four_sum {p R M : ℕ} (hp : 1 ≤ p)
    (h : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R) (hM : M ^ 4 ≤ R) : M ≤ p := by
  have h1 : M ^ 2 ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by nlinarith)
  have h2 : M ≤ Nat.sqrt (Nat.sqrt R) := Nat.le_sqrt.mpr (by rwa [← sq])
  exact le_trans h2 (nat_sqrt_sqrt_le_of_pow_four_sum_eq hp h)


end NumberTheory.Arithmetic
