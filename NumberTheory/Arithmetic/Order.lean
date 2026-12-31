import NumberTheory.Arithmetic.GeometricSum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Multiplicative Order & Pocklington Primality Certificates
-/

namespace NumberTheory.Arithmetic

open Finset
open Nat

@[ualbf_core_theorem]
theorem lemma_divisibility_transitive (n d c : ℕ) (_hc : 0 < c) (_hd : 0 < d) (hnd : d ∣ n) (hdc : c ∣ d) :
    c ∣ n :=
  dvd_trans hdc hnd

@[ualbf_core_theorem]
theorem lemma_smallest_factor_is_prime (n d : ℕ) (_hn : 1 < n) (hd : 1 < d) (hdvd : d ∣ n)
    (hmin : ∀ c, 1 < c ∧ c < d → ¬ c ∣ n) : d.Prime := by
  refine Nat.prime_def_minFac.mpr ⟨hd, ?_⟩
  have h_minFac_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  have h_minFac_le : d.minFac ≤ d := Nat.le_of_dvd (by omega) h_minFac_dvd
  have h_minFac_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
  have h_minFac_gt1 : 1 < d.minFac := h_minFac_prime.one_lt
  by_cases h_eq : d.minFac = d
  · exact h_eq
  · have h_lt : d.minFac < d := lt_of_le_of_ne h_minFac_le h_eq
    have h_dvd_n : d.minFac ∣ n := dvd_trans h_minFac_dvd hdvd
    exfalso
    exact hmin d.minFac ⟨h_minFac_gt1, h_lt⟩ h_dvd_n

@[ualbf_core_theorem]
theorem lemma_composite_has_prime_factor_le_sqrt (n : ℕ) (hn : 1 < n) (hnot : ¬ n.Prime) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p * p ≤ n :=
  ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, by
    have h := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    rwa [sq] at h⟩

@[ualbf_core_theorem]
theorem lemma_modpow_mod_divisibility (a m n p : ℕ) (_hn : 0 < n) (hp : 1 < p) (hdiv : p ∣ n) (hpow : a ^ m % n = 1) :
    a ^ m % p = 1 := by
  have h_base : n * (a ^ m / n) + 1 = a ^ m := by
    have := Nat.div_add_mod (a ^ m) n
    rwa [hpow] at this
  have h_dvd : n ∣ a ^ m - 1 := ⟨a ^ m / n, by omega⟩
  have h_pdvd : p ∣ a ^ m - 1 := dvd_trans hdiv h_dvd
  obtain ⟨k, hk⟩ := h_pdvd
  have h_eq : a ^ m = p * k + 1 := by omega
  rw [h_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]

@[ualbf_core_theorem]
theorem lemma_modpow_add_mul (a q d r p : ℕ) (hp : 1 < p) (hpow : a ^ d % p = 1) :
    a ^ (q * d + r) % p = a ^ r % p := by
  rw [pow_add, pow_mul']
  have h_mod : (a ^ d) ^ q % p = 1 := by
    induction q with
    | zero => simp [Nat.mod_eq_of_lt hp]
    | succ q ih =>
      rw [pow_succ, Nat.mul_mod, ih, hpow]
      simp [Nat.mod_eq_of_lt hp]
  rw [Nat.mul_mod, h_mod, one_mul, Nat.mod_mod]

@[ualbf_core_theorem]
theorem lemma_order_exists (a m p : ℕ) (hp : 1 < p) (hm : 0 < m) (hpow : a ^ m % p = 1) :
    ∃ d, 0 < d ∧ a ^ d % p = 1 ∧ (∀ k, 0 < k ∧ k < d → a ^ k % p ≠ 1) ∧ d ∣ m := by
  have h_ex : ∃ k, 0 < k ∧ a ^ k % p = 1 := ⟨m, hm, hpow⟩
  set d := Nat.find h_ex
  have hd_prop := Nat.find_spec h_ex
  have hd_pos : 0 < d := hd_prop.1
  have hd_pow : a ^ d % p = 1 := hd_prop.2
  have hd_least : ∀ k, 0 < k ∧ k < d → a ^ k % p ≠ 1 := by
    intro k hk h_contra
    exact Nat.find_min h_ex hk.2 ⟨hk.1, h_contra⟩
  have hd_dvd : d ∣ m := by
    by_contra h_not_dvd
    have h_div := Nat.div_add_mod m d
    have hr_pos : 0 < m % d := Nat.pos_of_ne_zero (by
      intro h0
      exact h_not_dvd (Nat.dvd_of_mod_eq_zero h0))
    have hr_lt : m % d < d := Nat.mod_lt m hd_pos
    have h_r_pow : a ^ (m % d) % p = 1 := by
      have := lemma_modpow_add_mul a (m / d) d (m % d) p hp hd_pow
      rw [Nat.mul_comm (m / d) d, h_div] at this
      rw [← this, hpow]
    exact hd_least (m % d) ⟨hr_pos, hr_lt⟩ h_r_pow
  exact ⟨d, hd_pos, hd_pow, hd_least, hd_dvd⟩

@[ualbf_core_theorem]
theorem lemma_order_prime_factor (d f r_val _p : ℕ) (_hd : 0 < d) (hf : 0 < f) (_hr : 0 < r_val)
    (h_dvd : d ∣ f * r_val) (h_not : ∀ q, q.Prime ∧ q ∣ f → ¬ (d ∣ (f * r_val) / q)) : f ∣ d := by
  by_contra h_not_dvd
  have hg_pos : 0 < Nat.gcd f d := Nat.gcd_pos_of_pos_left d hf
  have hcop0 := Nat.coprime_div_gcd_div_gcd hg_pos
  obtain ⟨f', hf'⟩ := Nat.gcd_dvd_left f d
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right f d
  rw [Nat.gcd_comm] at hcop0 hg_pos hf' hd'
  generalize Nat.gcd d f = g at hg_pos hcop0 hf' hd'
  have hf_div : f / g = f' := by
    rw [hf']
    exact Nat.mul_div_cancel_left f' hg_pos
  have hd_div : d / g = d' := by
    rw [hd']
    exact Nat.mul_div_cancel_left d' hg_pos
  rw [hf_div, hd_div] at hcop0
  have hf1 : f' ≠ 1 := by
    intro h1
    apply h_not_dvd
    rw [h1, mul_one] at hf'
    rw [hf']
    exact ⟨d', hd'⟩
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hf1
  obtain ⟨u, hu⟩ := hqd
  have hcop : Nat.Coprime d' q := (hcop0.coprime_dvd_left ⟨u, hu⟩).symm
  apply h_not q ⟨hq, ?_⟩ ?_
  · rw [hf', hu]
    exact ⟨g * u, by ring⟩
  · have h1 : f * r_val / q = g * (u * r_val) := by
      rw [hf', hu, show g * (q * u) * r_val = q * (g * (u * r_val)) by ring]
      exact Nat.mul_div_cancel_left _ hq.pos
    rw [h1]
    obtain ⟨k, hk⟩ := h_dvd
    have h2 : q * (u * r_val) = d' * k := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (q * (u * r_val)) = g * (q * u) * r_val := by ring
        _ = f * r_val := by rw [← hu, ← hf']
        _ = d * k := hk
        _ = g * (d' * k) := by rw [hd', mul_assoc]
    have h3 : d' ∣ u * r_val := hcop.dvd_of_dvd_mul_left ⟨k, h2⟩
    rw [hd']
    exact Nat.mul_dvd_mul_left _ h3

@[ualbf_core_theorem]
theorem lemma_divisibility_bounds (a b : ℕ) (_ha : 0 < a) (hb : 0 < b) (hdvd : a ∣ b) : a ≤ b :=
  Nat.le_of_dvd hb hdvd

@[ualbf_core_theorem]
theorem lemma_fermat_little_theorem (a p : ℕ) (hp : p.Prime) (hcop : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have h_coprime : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcop).symm
  have h_totient := Nat.ModEq.pow_totient h_coprime
  rw [Nat.totient_prime hp] at h_totient
  rw [h_totient]
  exact Nat.mod_eq_of_lt hp.one_lt

@[ualbf_core_theorem]
theorem lemma_order_le_p_minus_1 (a d p : ℕ) (hp : p.Prime) (hd_pos : 0 < d)
    (hd_least : ∀ k, 0 < k ∧ k < d → a ^ k % p ≠ 1) (hd_dvd : a ^ d % p = 1) :
    d ≤ p - 1 := by
  have h_cop : ¬ p ∣ a := by
    intro h_dvd
    have h_zero : a ^ d % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h_dvd hd_pos.ne')
    rw [h_zero] at hd_dvd
    contradiction
  have h_flt := lemma_fermat_little_theorem a p hp h_cop
  by_contra h_lt
  rw [not_le] at h_lt
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have := hd_least (p - 1) ⟨hp1_pos, h_lt⟩
  exact this h_flt

@[ualbf_core_theorem]
theorem lemma_square_comparison_contradiction (p f n : ℕ) (hp : p * p ≤ n) (hf : n - 1 < f * f) (hfp : f < p) : False := by
  have h1 : f * f < p * p := by nlinarith
  have h2 : f * f ≤ n - 1 := by omega
  omega

@[ualbf_core_theorem]
theorem lemma_f_squared_gt_n_minus_1 (f r_val n : ℕ) (h_eq : n - 1 = f * r_val) (h_gt : r_val < f) : n - 1 < f * f := by
  nlinarith

/-- If `d` is the multiplicative order of `a` modulo a prime `p`, then `d ∣ p - 1`. -/
theorem lemma_order_dvd_p_minus_1 (a d p : ℕ) (hp : p.Prime) (hd_pos : 0 < d)
    (hd_least : ∀ k, 0 < k ∧ k < d → a ^ k % p ≠ 1) (hd_pow : a ^ d % p = 1) :
    d ∣ p - 1 := by
  have hp_gt1 : 1 < p := hp.one_lt
  have h_cop : ¬ p ∣ a := by
    intro h_dvd
    have h_zero : a ^ d % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h_dvd hd_pos.ne')
    rw [h_zero] at hd_pow
    contradiction
  have h_flt : a ^ (p - 1) % p = 1 := lemma_fermat_little_theorem a p hp h_cop
  set rem := (p - 1) % d
  have h_rem_lt : rem < d := Nat.mod_lt (p - 1) hd_pos
  have h_div_eq : p - 1 = (p - 1) / d * d + rem := (Nat.div_add_mod' (p - 1) d).symm
  have h_pow_rem : a ^ rem % p = 1 := by
    have h1 := lemma_modpow_add_mul a ((p - 1) / d) d rem p hp_gt1 hd_pow
    rw [← h_div_eq] at h1
    rw [← h1, h_flt]
  by_cases h0 : rem = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    exact hd_least rem ⟨Nat.pos_of_ne_zero h0, h_rem_lt⟩ h_pow_rem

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
      by_contra hlt
      have hlt' : d.factorization q < (n - 1).factorization q := Nat.lt_of_not_le hlt
      apply h_not_dvd_q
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

/-- Under Pocklington's base conditions for `n - 1 = f * r_val`, every prime divisor `p ∣ n`
    satisfies `f ∣ p - 1`. -/
theorem lemma_pocklington_prime_factor_dvd (n a f r_val p : ℕ) (hn : 1 < n)
    (h_eq : n - 1 = f * r_val) (hp : p.Prime) (hp_dvd : p ∣ n)
    (h_pow : a ^ (n - 1) % n = 1)
    (h_gcd : ∀ q, q.Prime ∧ q ∣ f →
      a ^ ((n - 1) / q) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    f ∣ p - 1 :=
  lemma_pocklington_prime_factor_dvd_multi n f r_val p hn h_eq hp hp_dvd
    (fun q hq => ⟨a, h_pow, (h_gcd q hq).1, (h_gcd q hq).2⟩)

@[ualbf_core_theorem]
theorem lemma_pocklington_certificate (n a f r_val : ℕ) (hn : 1 < n) (h_eq : n - 1 = f * r_val) (h_gt : r_val < f)
    (h_pow : a ^ (n - 1) % n = 1)
    (h_gcd : ∀ q, q.Prime ∧ q ∣ f → a ^ ((n - 1) / q) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    n.Prime :=
  lemma_pocklington_certificate_multi n f r_val hn h_eq h_gt
    (fun q hq => ⟨a, h_pow, (h_gcd q hq).1, (h_gcd q hq).2⟩)

end NumberTheory.Arithmetic
