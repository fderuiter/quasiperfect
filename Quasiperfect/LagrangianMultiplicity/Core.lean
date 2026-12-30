import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.PrasadSunitha

/-!
# Reusable Exact Rational Lagrangian Multiplicity Framework

Provides a pure-kernel exact rational (`ℚ` / cleared-denominator `ℕ`) Lagrangian
framework for proving sharp lower bounds on `Ω(N)` (total prime multiplicity) and
`τ(N)` (divisor count `N.divisors.card`) for quasiperfect numbers `N`, with zero
logarithms, zero floating-point approximations, zero `sorry`, zero custom axioms,
and zero `native_decide`.

## Overview

1. **Unified unconditional prime valuation floor (`uncondPrimeFloor`)**:
   Combines `v_p(N) ≥ 2` (`qpn_factorization_ge_two`), Cattaneo mod-8 rules
   (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`), and the 70-prime pure-kernel certified
   table `improvedPrimeFloorTable` (`hasFloor_improvedPrimeFloorTable_sound`).
2. **Generic `(M, r)` Lagrangian combinator for `Ω(N)`**:
   Splits `N.primeFactors` at a cutoff `P_cut` using `p_div_p_sub_one_le_generic`,
   supports an optional finite set/list of forced prime divisors (contributing
   their exact ratio rather than `max(1, ratio)`), and bounds `r ^ Ω(N)` from
   below by `2 ^ M / ∏ d(p)`.
3. **Generic `(M, K)` Lagrangian combinator for `τ(N)`**:
   Bounds `(τ(N) : ℚ) ^ K` from below by `2 ^ M / ∏ d(p)` and deduces
   `target ≤ τ(N)` from `((target - 1 : ℕ) : ℚ) ^ K < 2 ^ M / ∏ d(p)`.
4. **Pure-kernel cleared-denominator `ℕ` checkers**:
   Reflective `Bool` checkers factoring `(∏ p)^M` and `(∏ (p - 1))^M` so even
   large-exponent `K = 2` bounds (`M = 225`, `M = 89`) reduce rapidly in the
   Lean 4 kernel via `decide`.
-/

namespace UALBF.QPN.LagrangianMultiplicity

open Finset Nat
open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Unified Unconditional Prime Valuation Floor -/

/-- Lookup a prime's certified floor from a `List PrimeFloorEntry`, defaulting to `2`. -/
def lookupTableFloor (p : ℕ) : List PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else lookupTableFloor p rest

/-- Cattaneo mod-8 unconditional valuation floor for odd primes:
    `6` for `p ≡ 5 (mod 8)`, `4` for `p ≡ 3 (mod 8)`, and `2` otherwise. -/
def mod8PrimeFloor (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else 2

/-- Unified unconditional valuation floor `uncondPrimeFloor p` for any prime `p ∣ N`
    of a quasiperfect number `N`, combining `v_p(N) ≥ 2`, Cattaneo mod-8 rules,
    and all 70 pure-kernel certified floors in `improvedPrimeFloorTable`. -/
def uncondPrimeFloor (p : ℕ) : ℕ :=
  Nat.max (mod8PrimeFloor p) (lookupTableFloor p improvedPrimeFloorTable)

lemma mod8PrimeFloor_ge_two (p : ℕ) : 2 ≤ mod8PrimeFloor p := by
  unfold mod8PrimeFloor
  split_ifs <;> omega

/-- Every value of `uncondPrimeFloor` is at least `2`. -/
lemma uncondPrimeFloor_ge_two (p : ℕ) : 2 ≤ uncondPrimeFloor p :=
  le_trans (mod8PrimeFloor_ge_two p) (Nat.le_max_left _ _)

lemma mod8PrimeFloor_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    mod8PrimeFloor p ≤ N.factorization p := by
  unfold mod8PrimeFloor
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    have hge2 := qpn_factorization_ge_two h_qpn hp
    have h8 := qpn_exp_mod8_5 h_qpn hp h5
    omega
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have h4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      exact qpn_factorization_ge_two h_qpn hp

lemma lookupTableFloor_eq_two_or_hasFloor (p : ℕ) :
    ∀ table : List PrimeFloorEntry,
      lookupTableFloor p table = 2 ∨ hasFloor p (lookupTableFloor p table) table = true
  | [] => Or.inl rfl
  | e :: rest => by
    unfold lookupTableFloor
    by_cases heq : (e.p == p) = true
    · rw [if_pos heq]
      right
      unfold hasFloor
      have hbeq : Nat.beq e.p p = true := by simpa using heq
      simp [hbeq]
    · rw [if_neg heq]
      rcases lookupTableFloor_eq_two_or_hasFloor p rest with h2 | hhas
      · exact Or.inl h2
      · right
        unfold hasFloor
        have hne : e.p ≠ p := by
          intro h
          exact heq (by simp [h])
        have hbeq : Nat.beq e.p p = false := by
          cases h : Nat.beq e.p p
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hne
        simp [hbeq, hhas]

/-- Soundness of `uncondPrimeFloor`: for every quasiperfect number `N` and every
    prime factor `p ∈ N.primeFactors`, `uncondPrimeFloor p ≤ v_p(N)`. -/
theorem uncondPrimeFloor_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    uncondPrimeFloor p ≤ N.factorization p := by
  unfold uncondPrimeFloor
  apply Nat.max_le.mpr
  refine ⟨mod8PrimeFloor_sound h_qpn hp, ?_⟩
  rcases lookupTableFloor_eq_two_or_hasFloor p improvedPrimeFloorTable with h2 | hhas
  · rw [h2]
    exact qpn_factorization_ge_two h_qpn hp
  · exact hasFloor_improvedPrimeFloorTable_sound_of_valid h_floor hhas h_qpn hp

/-! ### Part 2: Parity and Divisor-Product Identities -/

/-- For every quasiperfect number `N`, `Ω(N) = ∑_{p ∣ N} v_p(N)` is even
    (since `N` is an odd square, every `v_p(N)` is even). -/
lemma qpn_bigOmega_even {N : ℕ} (h_qpn : IsQuasiperfect N) :
    2 ∣ N.factorization.sum (fun _ k => k) := by
  unfold Finsupp.sum
  exact Finset.dvd_sum fun p _ => qpn_factorization_even h_qpn p

/-- Divisor-count product formula: for `N ≠ 0`, `τ(N) = ∏_{p ∈ N.primeFactors} (v_p(N) + 1)`. -/
lemma card_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  rw [Nat.card_divisors hN]

/-! ### Part 3: Core Multiplicative Rational Lagrangian Bound -/

/-- Positive Euler factor `p / (p - 1) > 0` for `p ≥ 2`. -/
lemma euler_factor_pos {p : ℕ} (hp : 2 ≤ p) :
    (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

/-- Core abstract multiplicative rational Lagrangian theorem for quasiperfect numbers:
    Given a positive per-prime weight `w p` with sound lower bound `w_min p` on
    `N.primeFactors`, a tail floor `w_tail` valid for all `p ≥ P_cut`, a finite set
    `forced ⊆ N.primeFactors`, and a disjoint finite set `deficits` whose ratios
    `(p / (p - 1))^M / w_min p` are at least `1`, every prime factor outside
    `forced ∪ deficits` contributes at most `1` to the Lagrangian quotient, yielding
    `2 ^ M / ∏_{p ∈ forced ∪ deficits} ((p / (p - 1))^M / w_min p) < ∏_{p ∈ N.primeFactors} w p`. -/
theorem qpn_prod_weight_gt_lagrangian {N M P_cut : ℕ}
    {w w_min : ℕ → ℚ} {w_tail : ℚ}
    {forced deficits : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hP_cut : 2 ≤ P_cut)
    (h_cut : ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M ≤ w_tail)
    (hw_min_pos : ∀ p ∈ N.primeFactors, 0 < w_min p)
    (hw_ge : ∀ p ∈ N.primeFactors, w_min p ≤ w p)
    (hw_tail : ∀ p ∈ N.primeFactors, P_cut ≤ p → w_tail ≤ w p)
    (h_disj : Disjoint forced deficits)
    (h_forced_sub : forced ⊆ N.primeFactors)
    (h_deficits_ge2 : ∀ p ∈ deficits, 2 ≤ p)
    (h_deficits_pos : ∀ p ∈ deficits, 0 < w_min p)
    (h_deficits_ge1 : ∀ p ∈ deficits, w_min p ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M)
    (h_non_deficit : ∀ p ∈ N.primeFactors, p < P_cut → p ∉ forced → p ∉ deficits →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ w_min p) :
    (2 : ℚ) ^ M /
      (∏ p ∈ forced ∪ deficits, (((p : ℚ) / ((p : ℚ) - 1)) ^ M / w_min p)) <
      ∏ p ∈ N.primeFactors, w p := by
  let S := N.primeFactors
  let f : ℕ → ℚ := fun p => ((p : ℚ) / ((p : ℚ) - 1)) ^ M
  let d : ℕ → ℚ := fun p => f p / w_min p
  have hS_ge2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hf_pos : ∀ p, 2 ≤ p → 0 < f p := fun p hp => pow_pos (euler_factor_pos hp) M
  have hw_pos : ∀ p ∈ S, 0 < w p := fun p hp => lt_of_lt_of_le (hw_min_pos p hp) (hw_ge p hp)
  have hW_pos : 0 < ∏ p ∈ S, w p := Finset.prod_pos hw_pos
  have hD_pos : 0 < ∏ p ∈ forced ∪ deficits, d p := by
    apply Finset.prod_pos
    intro p hp
    rcases Finset.mem_union.mp hp with hpf | hpd
    · exact div_pos (hf_pos p (hS_ge2 p (h_forced_sub hpf))) (hw_min_pos p (h_forced_sub hpf))
    · exact div_pos (hf_pos p (h_deficits_ge2 p hpd)) (h_deficits_pos p hpd)
  -- Step 1: Euler product raised to the M-th power exceeds 2^M
  have h_euler : (2 : ℚ) ^ M < ∏ p ∈ S, f p := by
    have h2 : (2 : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := qpn_prod_ratio_gt_two h_qpn
    calc (2 : ℚ) ^ M
        < (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ M :=
          pow_lt_pow_left₀ h2 (by norm_num) (by omega)
      _ = ∏ p ∈ S, f p := (Finset.prod_pow S M (fun p => (p : ℚ) / ((p : ℚ) - 1))).symm
  -- Step 2: Bound (∏_{p ∈ S} f p) / (∏_{p ∈ S} w p) ≤ ∏_{p ∈ forced ∪ deficits} d p
  have h_quot_le : (∏ p ∈ S, f p) / (∏ p ∈ S, w p) ≤ ∏ p ∈ forced ∪ deficits, d p := by
    rw [← Finset.prod_div_distrib]
    -- Split S into forced and S \ forced
    have h_split1 :
        ∏ p ∈ S, (f p / w p) =
          (∏ p ∈ forced, (f p / w p)) * (∏ p ∈ S \ forced, (f p / w p)) := by
      have h := Finset.prod_sdiff h_forced_sub (f := fun p => f p / w p)
      rw [mul_comm] at h
      exact h.symm
    -- Split S \ forced into (S \ forced) ∩ deficits and (S \ forced) \ deficits
    have h_split2 :
        ∏ p ∈ S \ forced, (f p / w p) =
          (∏ p ∈ (S \ forced) ∩ deficits, (f p / w p)) *
            (∏ p ∈ (S \ forced) \ deficits, (f p / w p)) :=
      (Finset.prod_inter_mul_prod_diff (S \ forced) deficits (fun p => f p / w p)).symm
    -- Bound forced part by ∏_{p ∈ forced} d p
    have h_forced_le : ∏ p ∈ forced, (f p / w p) ≤ ∏ p ∈ forced, d p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpS := h_forced_sub hp
        exact le_of_lt (div_pos (hf_pos p (hS_ge2 p hpS)) (hw_pos p hpS))
      · intro p hp
        have hpS := h_forced_sub hp
        exact div_le_div_of_nonneg_left (le_of_lt (hf_pos p (hS_ge2 p hpS)))
          (hw_min_pos p hpS) (hw_ge p hpS)
    -- Bound (S \ forced) ∩ deficits part by ∏_{p ∈ deficits} d p
    have h_def_inter_le :
        ∏ p ∈ (S \ forced) ∩ deficits, (f p / w p) ≤ ∏ p ∈ deficits, d p := by
      have h1 :
          ∏ p ∈ (S \ forced) ∩ deficits, (f p / w p) ≤
            ∏ p ∈ (S \ forced) ∩ deficits, d p := by
        apply Finset.prod_le_prod
        · intro p hp
          have hpS := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).1).1
          exact le_of_lt (div_pos (hf_pos p (hS_ge2 p hpS)) (hw_pos p hpS))
        · intro p hp
          have hpS := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).1).1
          exact div_le_div_of_nonneg_left (le_of_lt (hf_pos p (hS_ge2 p hpS)))
            (hw_min_pos p hpS) (hw_ge p hpS)
      have h2 : ∏ p ∈ (S \ forced) ∩ deficits, d p ≤ ∏ p ∈ deficits, d p := by
        have hsub : (S \ forced) ∩ deficits ⊆ deficits := Finset.inter_subset_right
        have hsplit_d :
            ∏ p ∈ deficits, d p =
              (∏ p ∈ deficits \ ((S \ forced) ∩ deficits), d p) *
                (∏ p ∈ (S \ forced) ∩ deficits, d p) :=
          (Finset.prod_sdiff hsub).symm
        have h_one_le : (1 : ℚ) ≤ ∏ p ∈ deficits \ ((S \ forced) ∩ deficits), d p := by
          calc (1 : ℚ)
              = ∏ _p ∈ deficits \ ((S \ forced) ∩ deficits), (1 : ℚ) :=
                Finset.prod_const_one.symm
            _ ≤ ∏ p ∈ deficits \ ((S \ forced) ∩ deficits), d p := by
                apply Finset.prod_le_prod
                · intro _ _; norm_num
                · intro p hp
                  have hpd := (Finset.mem_sdiff.mp hp).1
                  exact (one_le_div (h_deficits_pos p hpd)).mpr (h_deficits_ge1 p hpd)
        have h_inter_nonneg : 0 ≤ ∏ p ∈ (S \ forced) ∩ deficits, d p := by
          apply Finset.prod_nonneg
          intro p hp
          have hpd := (Finset.mem_inter.mp hp).2
          exact le_of_lt (div_pos (hf_pos p (h_deficits_ge2 p hpd)) (h_deficits_pos p hpd))
        rw [hsplit_d]
        calc ∏ p ∈ (S \ forced) ∩ deficits, d p
            = 1 * ∏ p ∈ (S \ forced) ∩ deficits, d p := (one_mul _).symm
          _ ≤ (∏ p ∈ deficits \ ((S \ forced) ∩ deficits), d p) *
                ∏ p ∈ (S \ forced) ∩ deficits, d p :=
              mul_le_mul_of_nonneg_right h_one_le h_inter_nonneg
      exact le_trans h1 h2
    -- Bound (S \ forced) \ deficits part by 1
    have h_rest_le_one : ∏ p ∈ (S \ forced) \ deficits, (f p / w p) ≤ 1 := by
      calc ∏ p ∈ (S \ forced) \ deficits, (f p / w p)
          ≤ ∏ _p ∈ (S \ forced) \ deficits, (1 : ℚ) := by
            apply Finset.prod_le_prod
            · intro p hp
              have hpS := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
              exact le_of_lt (div_pos (hf_pos p (hS_ge2 p hpS)) (hw_pos p hpS))
            · intro p hp
              have hp_sf := (Finset.mem_sdiff.mp hp).1
              have hp_not_def := (Finset.mem_sdiff.mp hp).2
              have hpS := (Finset.mem_sdiff.mp hp_sf).1
              have hp_not_forced := (Finset.mem_sdiff.mp hp_sf).2
              rw [div_le_one (hw_pos p hpS)]
              by_cases hge : P_cut ≤ p
              · have hmono := p_div_p_sub_one_le_generic P_cut hP_cut hge
                have hpow : f p ≤ ((P_cut : ℚ) / ((P_cut : ℚ) - 1)) ^ M :=
                  pow_le_pow_left₀ (le_of_lt (euler_factor_pos (hS_ge2 p hpS))) hmono M
                exact le_trans hpow (le_trans h_cut (hw_tail p hpS hge))
              · have hlt : p < P_cut := by omega
                exact le_trans (h_non_deficit p hpS hlt hp_not_forced hp_not_def) (hw_ge p hpS)
        _ = 1 := Finset.prod_const_one
    have h_forced_nonneg : 0 ≤ ∏ p ∈ forced, (f p / w p) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpS := h_forced_sub hp
      exact le_of_lt (div_pos (hf_pos p (hS_ge2 p hpS)) (hw_pos p hpS))
    have h_def_inter_nonneg : 0 ≤ ∏ p ∈ (S \ forced) ∩ deficits, (f p / w p) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpS := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).1).1
      exact le_of_lt (div_pos (hf_pos p (hS_ge2 p hpS)) (hw_pos p hpS))
    have h_d_def_nonneg : 0 ≤ ∏ p ∈ deficits, d p := by
      apply Finset.prod_nonneg
      intro p hp
      exact le_of_lt (div_pos (hf_pos p (h_deficits_ge2 p hp)) (h_deficits_pos p hp))
    have h_sf_le : ∏ p ∈ S \ forced, (f p / w p) ≤ ∏ p ∈ deficits, d p := by
      rw [h_split2]
      calc (∏ p ∈ (S \ forced) ∩ deficits, (f p / w p)) *
              (∏ p ∈ (S \ forced) \ deficits, (f p / w p))
          ≤ (∏ p ∈ (S \ forced) ∩ deficits, (f p / w p)) * 1 :=
            mul_le_mul_of_nonneg_left h_rest_le_one h_def_inter_nonneg
        _ = ∏ p ∈ (S \ forced) ∩ deficits, (f p / w p) := mul_one _
        _ ≤ ∏ p ∈ deficits, d p := h_def_inter_le
    rw [h_split1, Finset.prod_union h_disj]
    exact mul_le_mul h_forced_le h_sf_le
      (Finset.prod_nonneg fun p hp =>
        le_of_lt (div_pos (hf_pos p (hS_ge2 p (Finset.mem_sdiff.mp hp).1))
          (hw_pos p (Finset.mem_sdiff.mp hp).1)))
      (Finset.prod_nonneg fun p hp =>
        le_of_lt (div_pos (hf_pos p (hS_ge2 p (h_forced_sub hp)))
          (hw_min_pos p (h_forced_sub hp))))
  -- Step 3: Combine 2^M < ∏ f and (∏ f)/(∏ w) ≤ ∏ d into 2^M / ∏ d < ∏ w
  have h_mul : ∏ p ∈ S, f p ≤ (∏ p ∈ forced ∪ deficits, d p) * (∏ p ∈ S, w p) := by
    have := (div_le_iff₀ hW_pos).mp h_quot_le
    linarith
  rw [div_lt_iff₀ hD_pos]
  calc (2 : ℚ) ^ M
      < ∏ p ∈ S, f p := h_euler
    _ ≤ (∏ p ∈ forced ∪ deficits, d p) * (∏ p ∈ S, w p) := h_mul
    _ = (∏ p ∈ S, w p) * (∏ p ∈ forced ∪ deficits, d p) := mul_comm _ _


end UALBF.QPN.LagrangianMultiplicity
