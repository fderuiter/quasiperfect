import Quasiperfect.LagrangianMultiplicity.Core

/-!
# Exact Rational Lagrangian Combinators and Cleared-Denominator Helpers
-/

namespace UALBF.QPN.LagrangianMultiplicity

open Finset Nat
open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 4: Generic `(M, r)` Exact Rational Lagrangian Combinator for `Ω(N)` -/

/-- Generic `(M, r)` exact rational Lagrangian lower bound on `r ^ Ω(N)`:
    accepts an arbitrary sound prime floor function `v_min` and an optional
    finite set `forced ⊆ N.primeFactors` of forced prime divisors. -/
theorem qpn_bigOmega_lagrangian {N M P_cut : ℕ} {r : ℚ}
    {v_min : ℕ → ℕ} {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hr : 1 ≤ r)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ r ^ 2)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_ge1 : ∀ p ∈ deficits, r ^ (v_min p) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ r ^ (v_min p)) :
    (2 : ℚ) ^ M /
      (∏ p ∈ forced ∪ deficits, (((p : ℚ) / ((p : ℚ) - 1)) ^ M / r ^ (v_min p))) <
      r ^ (N.factorization.sum (fun _ k => k)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h_prod_eq :
      r ^ (N.factorization.sum (fun _ k => k)) =
        ∏ p ∈ N.primeFactors, r ^ (N.factorization p) := by
    unfold Finsupp.sum
    exact Finset.prod_pow_eq_pow_sum N.primeFactors (fun p => N.factorization p) r |>.symm
  rw [h_prod_eq]
  exact qpn_prod_weight_gt_lagrangian h_qpn hM hP_cut h_cut
    (fun p _ => pow_pos hr_pos (v_min p))
    (fun p hp => pow_le_pow_right₀ hr (hv_sound p hp))
    (fun p hp _ => pow_le_pow_right₀ hr (qpn_factorization_ge_two h_qpn hp))
    h_disj h_forced_sub h_deficits_ge2
    (fun p _ => pow_pos hr_pos (v_min p))
    h_deficits_ge1 h_non_deficit

/-- Derives `target ≤ Ω(N)` from the generic `(M, r)` Lagrangian bound whenever
    `r ^ (target - 1) < 2 ^ M / ∏ d(p)` (with `1 < r`). -/
theorem qpn_bigOmega_ge_of_lagrangian {N M P_cut target : ℕ} {r : ℚ}
    {v_min : ℕ → ℕ} {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hr : 1 < r)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ r ^ 2)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_ge1 : ∀ p ∈ deficits, r ^ (v_min p) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ r ^ (v_min p))
    (h_target :
      r ^ (target - 1) <
        (2 : ℚ) ^ M /
          (∏ p ∈ forced ∪ deficits, (((p : ℚ) / ((p : ℚ) - 1)) ^ M / r ^ (v_min p)))) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have h_lag := qpn_bigOmega_lagrangian h_qpn hM (le_of_lt hr) hP_cut h_cut hv_sound
    h_disj h_forced_sub h_deficits_ge2 h_deficits_ge1 h_non_deficit
  have h_pow_lt : r ^ (target - 1) < r ^ (N.factorization.sum (fun _ k => k)) :=
    lt_trans h_target h_lag
  by_contra hlt
  push Not at hlt
  have hle : N.factorization.sum (fun _ k => k) ≤ target - 1 := by omega
  have h_pow_le : r ^ (N.factorization.sum (fun _ k => k)) ≤ r ^ (target - 1) :=
    pow_le_pow_right₀ (le_of_lt hr) hle
  linarith

/-- Parity-sharpened `(M, r)` Lagrangian bound for even `target`:
    since `Ω(N)` is always even (`qpn_bigOmega_even`), `r ^ (target - 2) < 2 ^ M / ∏ d(p)`
    suffices to prove `target ≤ Ω(N)` whenever `2 ∣ target`. -/
theorem qpn_bigOmega_ge_even_of_lagrangian {N M P_cut target : ℕ} {r : ℚ}
    {v_min : ℕ → ℕ} {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (htarget_even : 2 ∣ target)
    (hM : 0 < M)
    (hr : 1 < r)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ r ^ 2)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_ge1 : ∀ p ∈ deficits, r ^ (v_min p) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ r ^ (v_min p))
    (h_target :
      r ^ (target - 2) <
        (2 : ℚ) ^ M /
          (∏ p ∈ forced ∪ deficits, (((p : ℚ) / ((p : ℚ) - 1)) ^ M / r ^ (v_min p)))) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have h_lag := qpn_bigOmega_lagrangian h_qpn hM (le_of_lt hr) hP_cut h_cut hv_sound
    h_disj h_forced_sub h_deficits_ge2 h_deficits_ge1 h_non_deficit
  have h_pow_lt : r ^ (target - 2) < r ^ (N.factorization.sum (fun _ k => k)) :=
    lt_trans h_target h_lag
  have h_even := qpn_bigOmega_even h_qpn
  by_contra hlt
  push Not at hlt
  have hle : N.factorization.sum (fun _ k => k) ≤ target - 2 := by
    obtain ⟨a, ha⟩ := htarget_even
    obtain ⟨b, hb⟩ := h_even
    omega
  have h_pow_le : r ^ (N.factorization.sum (fun _ k => k)) ≤ r ^ (target - 2) :=
    pow_le_pow_right₀ (le_of_lt hr) hle
  linarith

/-! ### Part 5: Generic `(M, K)` Exact Rational Lagrangian Combinator for `τ(N)` -/

/-- Generic `(M, K)` exact rational Lagrangian lower bound on `(τ(N) : ℚ) ^ K`:
    accepts an arbitrary sound prime floor function `v_min` and an optional
    finite set `forced ⊆ N.primeFactors` of forced prime divisors. -/
theorem qpn_tau_lagrangian {N M K P_cut : ℕ}
    {v_min : ℕ → ℕ} {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ (3 : ℚ) ^ K)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_ge1 : ∀ p ∈ deficits,
      ((v_min p + 1 : ℕ) : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((v_min p + 1 : ℕ) : ℚ) ^ K) :
    (2 : ℚ) ^ M /
      (∏ p ∈ forced ∪ deficits,
        (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K)) <
      (N.divisors.card : ℚ) ^ K := by
  have h_tau_eq :
      (N.divisors.card : ℚ) ^ K =
        ∏ p ∈ N.primeFactors, ((N.factorization p + 1 : ℕ) : ℚ) ^ K := by
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne', Nat.cast_prod, Finset.prod_pow]
  rw [h_tau_eq]
  exact qpn_prod_weight_gt_lagrangian h_qpn hM hP_cut h_cut
    (fun p _ => pow_pos (by exact_mod_cast Nat.succ_pos (v_min p)) K)
    (fun p hp => pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hv_sound p hp) 1) K)
    (fun p hp _ => pow_le_pow_left₀ (by positivity)
      (by
        have h2 := qpn_factorization_ge_two h_qpn hp
        exact_mod_cast (show 3 ≤ N.factorization p + 1 by omega)) K)
    h_disj h_forced_sub h_deficits_ge2
    (fun p _ => pow_pos (by exact_mod_cast Nat.succ_pos (v_min p)) K)
    h_deficits_ge1 h_non_deficit

/-- Derives `target ≤ τ(N)` from the generic `(M, K)` Lagrangian bound whenever
    `((target - 1 : ℕ) : ℚ) ^ K < 2 ^ M / ∏ d(p)`. -/
theorem qpn_tau_ge_of_lagrangian {N M K P_cut target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ (3 : ℚ) ^ K)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_ge1 : ∀ p ∈ deficits,
      ((v_min p + 1 : ℕ) : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((v_min p + 1 : ℕ) : ℚ) ^ K)
    (h_target :
      ((target - 1 : ℕ) : ℚ) ^ K <
        (2 : ℚ) ^ M /
          (∏ p ∈ forced ∪ deficits,
            (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K))) :
    target ≤ N.divisors.card := by
  have h_lag := qpn_tau_lagrangian h_qpn hM hP_cut h_cut hv_sound
    h_disj h_forced_sub h_deficits_ge2 h_deficits_ge1 h_non_deficit
  have h_pow_lt : ((target - 1 : ℕ) : ℚ) ^ K < (N.divisors.card : ℚ) ^ K :=
    lt_trans h_target h_lag
  by_contra hlt
  push Not at hlt
  have hle : N.divisors.card ≤ target - 1 := by omega
  have h_pow_le : (N.divisors.card : ℚ) ^ K ≤ ((target - 1 : ℕ) : ℚ) ^ K :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) K
  linarith

/-! ### Part 6: Pure-Kernel Cleared-Denominator `ℕ` Reflective Checkers -/

/-- Structurally recursive check that no `d` with `2 ≤ d ≤ k` and `d < n` divides `n`. -/
def noDivisorUpTo (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 =>
    (decide (n ≤ k + 2) || decide (n % (k + 2) ≠ 0)) && noDivisorUpTo n (k + 1)

lemma noDivisorUpTo_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, noDivisorUpTo p k = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    unfold noDivisorUpTo
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨?_, noDivisorUpTo_of_prime hp (k + 1)⟩
    by_cases hle : p ≤ k + 2
    · exact Or.inl hle
    · right
      intro hmod
      have hdvd : k + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (k + 2) hdvd with h1 | hself <;> omega

/-- Pure-kernel primality check (exact up to `32^2 = 1024`, sound for all `n`):
    only the `Nat.Prime → true` direction is required for soundness. -/
def isPrimeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisorUpTo n 31

lemma isPrimeCheck_of_prime {p : ℕ} (hp : p.Prime) :
    isPrimeCheck p = true := by
  unfold isPrimeCheck
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivisorUpTo_of_prime hp 31⟩

/-- Cleared-denominator `ℕ` bridge for `((p : ℚ) / (p - 1)) ^ M ≤ (a / b) ^ e`. -/
lemma rat_euler_pow_le_rat_pow {p M a b e : ℕ}
    (hp : 2 ≤ p) (hb : 0 < b)
    (h_nat : p ^ M * b ^ e ≤ (p - 1) ^ M * a ^ e) :
    ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((a : ℚ) / (b : ℚ)) ^ e := by
  have hp_sub_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ M := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    exact pow_pos (by linarith) M
  have hb_pos : (0 : ℚ) < (b : ℚ) ^ e := pow_pos (by exact_mod_cast hb) e
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [div_pow, div_pow, div_le_div_iff₀ hp_sub_pos hb_pos]
  have hq : ((p ^ M * b ^ e : ℕ) : ℚ) ≤ (((p - 1) ^ M * a ^ e : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simp only [Nat.cast_mul, Nat.cast_pow, hcast_sub] at hq
  linarith

/-- Cleared-denominator `ℕ` bridge for `(a / b) ^ e ≤ ((p : ℚ) / (p - 1)) ^ M`. -/
lemma rat_pow_le_rat_euler_pow {p M a b e : ℕ}
    (hp : 2 ≤ p) (hb : 0 < b)
    (h_nat : a ^ e * (p - 1) ^ M ≤ b ^ e * p ^ M) :
    ((a : ℚ) / (b : ℚ)) ^ e ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M := by
  have hp_sub_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ M := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    exact pow_pos (by linarith) M
  have hb_pos : (0 : ℚ) < (b : ℚ) ^ e := pow_pos (by exact_mod_cast hb) e
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [div_pow, div_pow, div_le_div_iff₀ hb_pos hp_sub_pos]
  have hq : ((a ^ e * (p - 1) ^ M : ℕ) : ℚ) ≤ ((b ^ e * p ^ M : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simp only [Nat.cast_mul, Nat.cast_pow, hcast_sub] at hq
  linarith

/-- Cleared-denominator `ℕ` bridge for `((p : ℚ) / (p - 1)) ^ M ≤ (c : ℚ) ^ K`. -/
lemma rat_euler_pow_le_nat_pow {p M c K : ℕ} (hp : 2 ≤ p)
    (h_nat : p ^ M ≤ (p - 1) ^ M * c ^ K) :
    ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ (c : ℚ) ^ K := by
  have h := rat_euler_pow_le_rat_pow (p := p) (M := M) (a := c) (b := 1) (e := K) hp
    (by omega) (by simpa using h_nat)
  simpa using h

/-- Cleared-denominator `ℕ` bridge for `(c : ℚ) ^ K ≤ ((p : ℚ) / (p - 1)) ^ M`. -/
lemma nat_pow_le_rat_euler_pow {p M c K : ℕ} (hp : 2 ≤ p)
    (h_nat : c ^ K * (p - 1) ^ M ≤ p ^ M) :
    (c : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M := by
  have h := rat_pow_le_rat_euler_pow (p := p) (M := M) (a := c) (b := 1) (e := K) hp
    (by omega) (by simpa using h_nat)
  simpa using h


end UALBF.QPN.LagrangianMultiplicity
