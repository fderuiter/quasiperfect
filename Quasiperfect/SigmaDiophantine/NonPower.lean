import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Quasiperfect.Basic
import NumberTheory.DiophantinePower
import NumberTheory.Zsigmondy
import Quasiperfect.BHVBridge
import Quasiperfect.BasicProperties
import Quasiperfect.LjunggrenBridge
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.SmoothnessBound
import Quasiperfect.TouchardQPN
/-!
# Diophantine Non-Power and Prime-Power Obstructions for `σ(N) = 2m² + 1`

Layer 2 QPN domain module establishing unconditional non-primality, non-power, and
prime-power obstructions for every quasiperfect number `N`:

- `qpn_sigma_not_prime`: `¬ (sigma N).Prime` (from `ω(N) ≥ 7` and multiplicativity of `σ`).
- `qpn_sigma_not_square`: `¬ IsSquare (sigma N)` (from `σ(N) ≡ 3 (mod 4)`).
- `qpn_sigma_not_cube`: `¬ ∃ y : ℕ, sigma N = y ^ 3` (via `ℤ[√(-2)]` UFD).
- `qpn_sigma_not_fifth_power`: `¬ ∃ y : ℕ, sigma N = y ^ 5` (via `ℤ[√(-2)]` UFD, ruling out
  `m = 0` via `0 < N` and `m = 11` via `σ(121) = 133 ≠ 243`).
- `qpn_sigma_not_perfect_power`: `¬ ∃ y k : ℕ, 2 ≤ k ∧ sigma N = y ^ k` (for all exponents `k ≥ 2`,
  via `two_mul_sq_add_one_eq_pow_prime` and `qpn_sigma_largest_prime_factor_ge_19`).
- `qpn_sigma_not_prime_power`: `¬ ∃ q k : ℕ, q.Prime ∧ sigma N = q ^ k`.
- `qpn_sigma_omega_ge_two`: `2 ≤ (sigma N).primeFactors.card` (and `qpn_two_mul_add_one_omega_ge_two`
  for `2 * N + 1`).
- `qpn_sigma_prime_power_mod_48`: if `σ(N) = q ^ k` with `q` prime, then
  `((q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3)) ∧ 7 ≤ k`.
- `qpn_sigma_prime_power_exp_dvd`: if `σ(N) = q ^ k` with `q` prime, then for every
  `p ∈ N.primeFactors` and prime `r ∣ N.factorization p + 1`, `r ∣ q - 1`.
- `qpn_component_sigma_not_square`: per-component non-squareness for every `(p, v_p(N)) ≠ (3, 4)`
  via `Quasiperfect.LjunggrenBridge`.
- `qpn_two_mul_add_one_omega_ge_three_of_tau_ge_four` and
  `qpn_two_mul_add_one_omega_ge_three_of_two_prime_factors_val_succ`:
  composite-index `ω(2N + 1) ≥ 3` corollaries via `Quasiperfect.BHVBridge`.
-/

namespace UALBF.QPN.SigmaDiophantine

open UALBF
open NumberTheory.DiophantinePower
open NumberTheory.Zsigmondy
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.TouchardQPN

/-! ### Helper Lemmas -/

/-- Multiplicativity of `σ` over the prime-power factorization of any nonzero `N`. -/
lemma sigma_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) := by
  classical
  have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
      sigma (∏ p ∈ T, p ^ (N.factorization p)) =
        ∏ p ∈ T, sigma (p ^ (N.factorization p)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp [sigma]
    | @insert p s hps ih =>
      intro hs_sub
      have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
      have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime (p ^ (N.factorization p)) (∏ q ∈ s, q ^ (N.factorization q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop
  have hfull : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N :=
    Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← hfull]
  exact h_sub N.primeFactors (Finset.Subset.refl _)

/-- For any `n ≥ 2`, `1 < σ(n)` since `1` and `n` are distinct divisors of `n`. -/
lemma one_lt_sigma_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 < sigma n := by
  unfold sigma
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn_mem
  have hsum : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  have hpair : ∑ d ∈ ({1, n} : Finset ℕ), d = 1 + n := by
    rw [Finset.sum_pair (by omega : 1 ≠ n)]
  omega

/-- For any `p ∈ N.primeFactors` of a QPN `N`, `1 < σ(p ^ (N.factorization p))`. -/
lemma one_lt_sigma_prime_pow_of_mem {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : 1 < sigma (p ^ (N.factorization p)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he_ge : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have hpow_ge : 2 ≤ p ^ (N.factorization p) := by
    calc 2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (N.factorization p) := Nat.pow_le_pow_right hp_prime.pos (by omega)
  exact one_lt_sigma_of_two_le hpow_ge

/-! ### Non-Primality and Non-Power Obstructions -/

/-- For every quasiperfect number `N`, `σ(N)` is not prime. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_prime {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (sigma N).Prime := by
  have hgt1 : 1 < N.primeFactors.card := by
    have h_gt2 := qpn_prod_ratio_gt_two h_qpn
    by_contra hle
    have hle1 : N.primeFactors.card ≤ 1 := by omega
    interval_cases hc : N.primeFactors.card
    · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at h_gt2; norm_num at h_gt2
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hp_mem : p ∈ N.primeFactors := by rw [hp]; simp
      have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
      have h_odd := (qpn_is_odd_square h_qpn).1
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2; rcases h_odd with ⟨m, hm⟩; rcases hp_dvd with ⟨q, hq⟩; omega
      have hp_ge3 : (3 : ℚ) ≤ (p : ℚ) := by
        have := hp_pr.two_le; exact_mod_cast (show 3 ≤ p by omega)
      rw [hp, Finset.prod_singleton] at h_gt2
      have hle2 : (p : ℚ) / ((p : ℚ) - 1) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
  have hprod := sigma_eq_prod_primeFactors h_qpn.1.ne'
  have hsplit :
      ∏ r ∈ N.primeFactors, sigma (r ^ (N.factorization r)) =
        sigma (p ^ (N.factorization p)) *
          ∏ r ∈ N.primeFactors.erase p, sigma (r ^ (N.factorization r)) :=
    (Finset.mul_prod_erase N.primeFactors (fun r => sigma (r ^ (N.factorization r))) hp).symm
  rw [hsplit] at hprod
  have ha_gt1 : 1 < sigma (p ^ (N.factorization p)) := one_lt_sigma_prime_pow_of_mem h_qpn hp
  have hq_mem : q ∈ N.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hq_gt1 : 1 < sigma (q ^ (N.factorization q)) := one_lt_sigma_prime_pow_of_mem h_qpn hq
  have hrest_gt1 : 1 < ∏ r ∈ N.primeFactors.erase p, sigma (r ^ (N.factorization r)) := by
    have hpos : ∀ r ∈ N.primeFactors.erase p, 1 ≤ sigma (r ^ (N.factorization r)) := by
      intro r hr
      exact (one_lt_sigma_prime_pow_of_mem h_qpn (Finset.mem_of_mem_erase hr)).le
    have hle : sigma (q ^ (N.factorization q)) ≤
        ∏ r ∈ N.primeFactors.erase p, sigma (r ^ (N.factorization r)) := by
      have hsplit2 :=
        (Finset.mul_prod_erase (N.primeFactors.erase p)
          (fun r => sigma (r ^ (N.factorization r))) hq_mem).symm
      rw [hsplit2]
      have hprod_ge1 : 1 ≤ ∏ r ∈ (N.primeFactors.erase p).erase q,
          sigma (r ^ (N.factorization r)) :=
        Finset.one_le_prod' fun r hr => hpos r (Finset.mem_of_mem_erase hr)
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hprod]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- For every quasiperfect number `N`, `σ(N)` is not a perfect square. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_square {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ IsSquare (sigma N) := by
  rintro ⟨k, hk⟩
  have hmod4 : sigma N % 4 = 3 := qpn_mod_4_eq_3 h_qpn
  rw [hk] at hmod4
  have hk_mod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk_mod with h | h | h | h <;>
    (rw [Nat.mul_mod, h] at hmod4; norm_num at hmod4)

/-- For every quasiperfect number `N`, `σ(N)` is not a perfect cube. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_cube {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ ∃ y : ℕ, sigma N = y ^ 3 := by
  rintro ⟨y, hy⟩
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have heq : 2 * m ^ 2 + 1 = y ^ 3 := by
    rw [← hm, ← h_qpn.2, hy]
  obtain ⟨hm0, _⟩ := two_mul_sq_add_one_eq_cube_iff.mp heq
  have hN0 : N = 0 := by rw [hm, hm0]; norm_num
  have hN_pos : 0 < N := h_qpn.1
  omega

/-- For every quasiperfect number `N`, `σ(N)` is not a perfect fifth power. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_fifth_power {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ ∃ y : ℕ, sigma N = y ^ 5 := by
  rintro ⟨y, hy⟩
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have heq : 2 * m ^ 2 + 1 = y ^ 5 := by
    rw [← hm, ← h_qpn.2, hy]
  rcases two_mul_sq_add_one_eq_pow_five_iff.mp heq with ⟨hm0, _⟩ | ⟨hm11, hy3⟩
  · have hN0 : N = 0 := by rw [hm, hm0]; norm_num
    have hN_pos : 0 < N := h_qpn.1
    omega
  · have hN121 : N = 11 ^ 2 := by rw [hm, hm11]
    have hsigma121 : sigma (11 ^ 2) = 133 := by
      unfold sigma
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 11)]
      norm_num [Finset.sum_range_succ]
    rw [hN121, hsigma121, hy3] at hy
    norm_num at hy

/-- For every quasiperfect number `N`, `σ(N)` is not a perfect `k`-th power for any `k ≥ 2`.
    Reduces any `k ≥ 2` to either `k = 2` (`qpn_sigma_not_square`) or an odd prime factor `p ∣ k`,
    where `two_mul_sq_add_one_eq_pow_prime` forces `σ(N) = 3 ^ p`, contradicting
    `qpn_sigma_largest_prime_factor_ge_19`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_perfect_power {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ ∃ y k : ℕ, 2 ≤ k ∧ sigma N = y ^ k := by
  rintro ⟨y, k, hk, hyk⟩
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨t, ht⟩ := hp_dvd
  have hpow : sigma N = (y ^ t) ^ p := by
    rw [hyk, ht, mul_comm, pow_mul]
  by_cases hp2 : p = 2
  · rw [hp2, pow_two] at hpow
    exact qpn_sigma_not_square h_qpn ⟨y ^ t, hpow⟩
  · have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with ⟨s, hs⟩ | hodd
      · exfalso
        have h2_dvd : 2 ∣ p := ⟨s, by omega⟩
        exact hp2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp_prime).mp h2_dvd).symm
      · exact hodd
    obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      have hN0 : N = 0 := by rw [hm, hm0]; norm_num
      have hN_pos : 0 < N := h_qpn.1
      omega
    have heq : 2 * m ^ 2 + 1 = (y ^ t) ^ p := by
      rw [← hm, ← h_qpn.2, hpow]
    obtain ⟨hy3, _⟩ := two_mul_sq_add_one_eq_pow_prime hp_prime hp_odd hm_ne0 heq
    rw [hy3] at hpow
    obtain ⟨q, hq_mem, hq_ge19⟩ := qpn_sigma_largest_prime_factor_ge_19 h_qpn
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_3p : q ∣ 3 ^ p := by
      rw [← hpow]
      exact Nat.dvd_of_mem_primeFactors hq_mem
    have hq_eq3 : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 3)).mp
        (hq_prime.dvd_of_dvd_pow hq_dvd_3p)
    omega

/-- For every quasiperfect number `N`, `σ(N)` is not a prime power `q ^ k`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_prime_power {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ ∃ q k : ℕ, q.Prime ∧ sigma N = q ^ k := by
  rintro ⟨q, k, hq_prime, h_eq⟩
  have hsig_ge3 : 3 ≤ sigma N := by
    have hN_pos : 0 < N := h_qpn.1
    rw [h_qpn.2]
    omega
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero] at h_eq
    omega
  · by_cases hk1 : k = 1
    · rw [hk1, pow_one] at h_eq
      rw [← h_eq] at hq_prime
      exact qpn_sigma_not_prime h_qpn hq_prime
    · exact qpn_sigma_not_perfect_power h_qpn ⟨q, k, by omega, h_eq⟩

/-- For every quasiperfect number `N`, `σ(N)` has at least two distinct prime factors:
    `ω(σ(N)) ≥ 2`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_omega_ge_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    2 ≤ (sigma N).primeFactors.card := by
  by_contra hlt
  have hsig_ge3 : 3 ≤ sigma N := by
    have hN_pos : 0 < N := h_qpn.1
    rw [h_qpn.2]
    omega
  have hcard_cases : (sigma N).primeFactors.card = 0 ∨ (sigma N).primeFactors.card = 1 := by
    omega
  rcases hcard_cases with h0 | h1
  · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : sigma N ≠ 1)
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
    have hpos : 0 < (sigma N).primeFactors.card := Finset.card_pos.mpr ⟨q, hq_mem⟩
    omega
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_mem : q ∈ (sigma N).primeFactors := by
      rw [hq_eq]
      exact Finset.mem_singleton_self q
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hprod : sigma N = q ^ ((sigma N).factorization q) := by
      have hfull := Nat.prod_factorization_pow_eq_self (by omega : sigma N ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hq_eq, Finset.prod_singleton] at hfull
      exact hfull.symm
    exact qpn_sigma_not_prime_power h_qpn ⟨q, (sigma N).factorization q, hq_prime, hprod⟩

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has at least two distinct prime factors. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_omega_ge_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    2 ≤ (2 * N + 1).primeFactors.card := by
  rw [← h_qpn.2]
  exact qpn_sigma_omega_ge_two h_qpn


end UALBF.QPN.SigmaDiophantine
