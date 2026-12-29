import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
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

private lemma mod8PrimeFloor_ge_two (p : ℕ) : 2 ≤ mod8PrimeFloor p := by
  unfold mod8PrimeFloor
  split_ifs <;> omega

/-- Every value of `uncondPrimeFloor` is at least `2`. -/
lemma uncondPrimeFloor_ge_two (p : ℕ) : 2 ≤ uncondPrimeFloor p :=
  le_trans (mod8PrimeFloor_ge_two p) (Nat.le_max_left _ _)

private lemma mod8PrimeFloor_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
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

private lemma lookupTableFloor_eq_two_or_hasFloor (p : ℕ) :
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
private lemma euler_factor_pos {p : ℕ} (hp : 2 ≤ p) :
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

private lemma noDivisorUpTo_of_prime {p : ℕ} (hp : p.Prime) :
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

private lemma isPrimeCheck_of_prime {p : ℕ} (hp : p.Prime) :
    isPrimeCheck p = true := by
  unfold isPrimeCheck
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivisorUpTo_of_prime hp 31⟩

/-- Cleared-denominator `ℕ` bridge for `((p : ℚ) / (p - 1)) ^ M ≤ (a / b) ^ e`. -/
private lemma rat_euler_pow_le_rat_pow {p M a b e : ℕ}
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
private lemma rat_pow_le_rat_euler_pow {p M a b e : ℕ}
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
private lemma rat_euler_pow_le_nat_pow {p M c K : ℕ} (hp : 2 ≤ p)
    (h_nat : p ^ M ≤ (p - 1) ^ M * c ^ K) :
    ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ (c : ℚ) ^ K := by
  have h := rat_euler_pow_le_rat_pow (p := p) (M := M) (a := c) (b := 1) (e := K) hp
    (by omega) (by simpa using h_nat)
  simpa using h

/-- Cleared-denominator `ℕ` bridge for `(c : ℚ) ^ K ≤ ((p : ℚ) / (p - 1)) ^ M`. -/
private lemma nat_pow_le_rat_euler_pow {p M c K : ℕ} (hp : 2 ≤ p)
    (h_nat : c ^ K * (p - 1) ^ M ≤ p ^ M) :
    (c : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M := by
  have h := rat_pow_le_rat_euler_pow (p := p) (M := M) (a := c) (b := 1) (e := K) hp
    (by omega) (by simpa using h_nat)
  simpa using h

/-! #### `Ω(N)` Reflective Certificate Checkers -/

/-- Pure-kernel check that every prime `p < P_cut` not in `excluded` satisfies
    `(p / (p - 1))^M ≤ (r_num / r_den)^(v_min p)`. -/
def checkOmegaNonDeficits (P_cut M r_num r_den : ℕ) (v_min : ℕ → ℕ)
    (excluded : List ℕ) : Bool :=
  (List.range P_cut).all fun p =>
    !isPrimeCheck p || excluded.contains p ||
      decide (p ^ M * r_den ^ (v_min p) ≤ (p - 1) ^ M * r_num ^ (v_min p))

/-- Pure-kernel check that every `p ∈ deficits` has `2 ≤ p` and
    `(r_num / r_den)^(v_min p) ≤ (p / (p - 1))^M`. -/
def checkOmegaDeficits (M r_num r_den : ℕ) (v_min : ℕ → ℕ)
    (deficits : List ℕ) : Bool :=
  deficits.all fun p =>
    decide (2 ≤ p) &&
      decide (r_num ^ (v_min p) * (p - 1) ^ M ≤ r_den ^ (v_min p) * p ^ M)

/-- Pure-kernel factored cleared-denominator check for
    `(r_num / r_den)^E < 2^M / ∏_{p ∈ S} ((p/(p-1))^M / (r_num/r_den)^(v_min p))`. -/
def checkOmegaTargetNat (E M r_num r_den : ℕ) (v_min : ℕ → ℕ) (S : List ℕ) : Bool :=
  let P_num := S.prod
  let P_den := (S.map (fun p => p - 1)).prod
  let V_sum := (S.map v_min).sum
  decide (r_num ^ E * r_den ^ V_sum * P_num ^ M <
    2 ^ M * r_den ^ E * r_num ^ V_sum * P_den ^ M)

private lemma checkOmegaNonDeficits_sound {P_cut M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {excluded : List ℕ}
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaNonDeficits P_cut M r_num r_den v_min excluded = true) :
    ∀ p, p.Prime → p < P_cut → p ∉ excluded →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p) := by
  intro p hp hlt hnot
  unfold checkOmegaNonDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  have hmem := hcheck p (List.mem_range.mpr hlt)
  have hpc : isPrimeCheck p = true := isPrimeCheck_of_prime hp
  have hcont : excluded.contains p = false := by
    cases hc : excluded.contains p
    · rfl
    · exact absurd (List.elem_iff.mp hc) hnot
  simp only [hpc, Bool.not_true, Bool.false_or, hcont, decide_eq_true_eq] at hmem
  exact rat_euler_pow_le_rat_pow hp.two_le hr_den hmem

private lemma checkOmegaDeficits_sound {M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {deficits : List ℕ}
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaDeficits M r_num r_den v_min deficits = true) :
    (∀ p ∈ deficits.toFinset, 2 ≤ p) ∧
    (∀ p ∈ deficits.toFinset,
      ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M) := by
  unfold checkOmegaDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  refine ⟨?_, ?_⟩
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact hmem.1
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact rat_pow_le_rat_euler_pow hmem.1 hr_den hmem.2

private lemma checkOmegaTargetNat_sound {E M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {S : List ℕ}
    (hS_nodup : S.Nodup)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hr_num : 0 < r_num)
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaTargetNat E M r_num r_den v_min S = true) :
    ((r_num : ℚ) / (r_den : ℚ)) ^ E <
      (2 : ℚ) ^ M /
        (∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p))) := by
  unfold checkOmegaTargetNat at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hr_num_pos : (0 : ℚ) < (r_num : ℚ) := by exact_mod_cast hr_num
  have hr_den_pos : (0 : ℚ) < (r_den : ℚ) := by exact_mod_cast hr_den
  have hr_pos : (0 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := div_pos hr_num_pos hr_den_pos
  have hP_num_eq : ((S.prod : ℕ) : ℚ) = ∏ p ∈ S.toFinset, (p : ℚ) := by
    have hmap : S.prod = (S.map id).prod := by simp
    rw [hmap, ← List.prod_toFinset id hS_nodup, Nat.cast_prod]
    simp
  have hP_den_eq : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((p : ℚ) - 1) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hS_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hV_sum_eq : (S.map v_min).sum = ∑ p ∈ S.toFinset, v_min p := by
    rw [← List.sum_toFinset _ hS_nodup]
  have hP_num_pos : (0 : ℚ) < ((S.prod : ℕ) : ℚ) ^ M := by
    rw [hP_num_eq]
    exact pow_pos (Finset.prod_pos fun p hp =>
      by exact_mod_cast (show 0 < p by have := hS_ge2 p (List.mem_toFinset.mp hp); omega)) M
  have hP_den_pos : (0 : ℚ) < (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M := by
    rw [hP_den_eq]
    exact pow_pos (Finset.prod_pos fun p hp => by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p (List.mem_toFinset.mp hp)
      linarith) M
  have hprod_d :
      ∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p)) =
        (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum)) /
          ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
            (r_num : ℚ) ^ ((S.map v_min).sum)) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, div_pow, div_pow, ← hP_num_eq, ← hP_den_eq, ← hV_sum_eq]
    have h1 : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M ≠ 0 := ne_of_gt hP_den_pos
    have h2 : (r_num : ℚ) ^ ((S.map v_min).sum) ≠ 0 := ne_of_gt (pow_pos hr_num_pos _)
    have h3 : (r_den : ℚ) ^ ((S.map v_min).sum) ≠ 0 := ne_of_gt (pow_pos hr_den_pos _)
    field_simp [h1, h2, h3]
  rw [hprod_d, div_pow]
  have hden_pos : (0 : ℚ) <
      (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum)) /
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (r_num : ℚ) ^ ((S.map v_min).sum)) :=
    div_pos (mul_pos hP_num_pos (pow_pos hr_den_pos _))
      (mul_pos hP_den_pos (pow_pos hr_num_pos _))
  rw [lt_div_iff₀ hden_pos]
  have hq :
      ((r_num ^ E * r_den ^ (S.map v_min).sum * S.prod ^ M : ℕ) : ℚ) <
        ((2 ^ M * r_den ^ E * r_num ^ (S.map v_min).sum *
          (S.map (fun p => p - 1)).prod ^ M : ℕ) : ℚ) := by
    exact_mod_cast hcheck
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  have hden2_pos : (0 : ℚ) <
      (r_den : ℚ) ^ E *
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (r_num : ℚ) ^ ((S.map v_min).sum)) :=
    mul_pos (pow_pos hr_den_pos E) (mul_pos hP_den_pos (pow_pos hr_num_pos _))
  have hlhs_eq :
      (r_num : ℚ) ^ E / (r_den : ℚ) ^ E *
          (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum) /
            ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
              (r_num : ℚ) ^ ((S.map v_min).sum))) =
        ((r_num : ℚ) ^ E * (r_den : ℚ) ^ ((S.map v_min).sum) * ((S.prod : ℕ) : ℚ) ^ M) /
          ((r_den : ℚ) ^ E *
            ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
              (r_num : ℚ) ^ ((S.map v_min).sum))) := by
    ring
  rw [hlhs_eq, div_lt_iff₀ hden2_pos]
  linarith

/-- End-to-end pure-kernel certificate wrapper for `target ≤ Ω(N)` using `r = r_num / r_den`,
    an arbitrary sound floor `v_min`, optional `forced` list, `deficits` list, and an
    `excluded_branch` list of primes ruled out by the branch hypothesis (e.g. `[2, 3, 5]`). -/
theorem qpn_bigOmega_ge_of_cert {N M P_cut r_num r_den target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hr_den : 0 < r_den)
    (hr_gt : r_den < r_num)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M * r_den ^ 2 ≤ (P_cut - 1) ^ M * r_num ^ 2)
    (h_def : checkOmegaDeficits M r_num r_den v_min deficits = true)
    (h_nondef : checkOmegaNonDeficits P_cut M r_num r_den v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkOmegaTargetNat (target - 1) M r_num r_den v_min
      (forced ++ deficits) = true) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have hr_one_lt : (1 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := by
    rw [one_lt_div (by exact_mod_cast hr_den)]
    exact_mod_cast hr_gt
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkOmegaDeficits_sound hr_den h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkOmegaTargetNat_sound h_nodup h_S_ge2 (by omega) hr_den h_target
  rw [h_union] at h_target_q
  exact qpn_bigOmega_ge_of_lagrangian h_qpn hM hr_one_lt hP_cut
    (rat_euler_pow_le_rat_pow hP_cut hr_den h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkOmegaNonDeficits_sound hr_den h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

/-- Parity-sharpened end-to-end pure-kernel certificate wrapper for even `target ≤ Ω(N)`:
    uses `2 ∣ Ω(N)` so `checkOmegaTargetNat (target - 2) ...` suffices. -/
theorem qpn_bigOmega_ge_even_of_cert {N M P_cut r_num r_den target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (htarget_even : 2 ∣ target)
    (hM : 0 < M)
    (hr_den : 0 < r_den)
    (hr_gt : r_den < r_num)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M * r_den ^ 2 ≤ (P_cut - 1) ^ M * r_num ^ 2)
    (h_def : checkOmegaDeficits M r_num r_den v_min deficits = true)
    (h_nondef : checkOmegaNonDeficits P_cut M r_num r_den v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkOmegaTargetNat (target - 2) M r_num r_den v_min
      (forced ++ deficits) = true) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have hr_one_lt : (1 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := by
    rw [one_lt_div (by exact_mod_cast hr_den)]
    exact_mod_cast hr_gt
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkOmegaDeficits_sound hr_den h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkOmegaTargetNat_sound h_nodup h_S_ge2 (by omega) hr_den h_target
  rw [h_union] at h_target_q
  exact qpn_bigOmega_ge_even_of_lagrangian h_qpn htarget_even hM hr_one_lt hP_cut
    (rat_euler_pow_le_rat_pow hP_cut hr_den h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkOmegaNonDeficits_sound hr_den h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

/-! #### `τ(N)` Reflective Certificate Checkers -/

/-- Pure-kernel check that every prime `p < P_cut` not in `excluded` satisfies
    `(p / (p - 1))^M ≤ (v_min p + 1)^K`. -/
def checkTauNonDeficits (P_cut M K : ℕ) (v_min : ℕ → ℕ)
    (excluded : List ℕ) : Bool :=
  (List.range P_cut).all fun p =>
    !isPrimeCheck p || excluded.contains p ||
      decide (p ^ M ≤ (p - 1) ^ M * (v_min p + 1) ^ K)

/-- Pure-kernel check that every `p ∈ deficits` has `2 ≤ p` and
    `(v_min p + 1)^K ≤ (p / (p - 1))^M`. -/
def checkTauDeficits (M K : ℕ) (v_min : ℕ → ℕ) (deficits : List ℕ) : Bool :=
  deficits.all fun p =>
    decide (2 ≤ p) &&
      decide ((v_min p + 1) ^ K * (p - 1) ^ M ≤ p ^ M)

/-- Pure-kernel factored cleared-denominator check for
    `(target - 1)^K < 2^M / ∏_{p ∈ S} ((p/(p-1))^M / (v_min p + 1)^K)`.
    Factors `(∏ p)^M`, `(∏ (p - 1))^M`, and `(∏ (v_min p + 1))^K` so large-exponent
    checks (`M = 225`, `M = 89`, `K = 2`) verify rapidly in the Lean 4 kernel. -/
def checkTauTargetNat (target M K : ℕ) (v_min : ℕ → ℕ) (S : List ℕ) : Bool :=
  let P_num := S.prod
  let P_den := (S.map (fun p => p - 1)).prod
  let V_prod := (S.map (fun p => v_min p + 1)).prod
  decide ((target - 1) ^ K * P_num ^ M < 2 ^ M * P_den ^ M * V_prod ^ K)

private lemma checkTauNonDeficits_sound {P_cut M K : ℕ}
    {v_min : ℕ → ℕ} {excluded : List ℕ}
    (hcheck : checkTauNonDeficits P_cut M K v_min excluded = true) :
    ∀ p, p.Prime → p < P_cut → p ∉ excluded →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((v_min p + 1 : ℕ) : ℚ) ^ K := by
  intro p hp hlt hnot
  unfold checkTauNonDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  have hmem := hcheck p (List.mem_range.mpr hlt)
  have hpc : isPrimeCheck p = true := isPrimeCheck_of_prime hp
  have hcont : excluded.contains p = false := by
    cases hc : excluded.contains p
    · rfl
    · exact absurd (List.elem_iff.mp hc) hnot
  simp only [hpc, Bool.not_true, Bool.false_or, hcont, decide_eq_true_eq] at hmem
  exact rat_euler_pow_le_nat_pow hp.two_le hmem

private lemma checkTauDeficits_sound {M K : ℕ}
    {v_min : ℕ → ℕ} {deficits : List ℕ}
    (hcheck : checkTauDeficits M K v_min deficits = true) :
    (∀ p ∈ deficits.toFinset, 2 ≤ p) ∧
    (∀ p ∈ deficits.toFinset,
      ((v_min p + 1 : ℕ) : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M) := by
  unfold checkTauDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  refine ⟨?_, ?_⟩
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact hmem.1
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact nat_pow_le_rat_euler_pow hmem.1 hmem.2

private lemma checkTauTargetNat_sound {target M K : ℕ}
    {v_min : ℕ → ℕ} {S : List ℕ}
    (hS_nodup : S.Nodup)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hcheck : checkTauTargetNat target M K v_min S = true) :
    ((target - 1 : ℕ) : ℚ) ^ K <
      (2 : ℚ) ^ M /
        (∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K)) := by
  unfold checkTauTargetNat at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hP_num_eq : ((S.prod : ℕ) : ℚ) = ∏ p ∈ S.toFinset, (p : ℚ) := by
    have hmap : S.prod = (S.map id).prod := by simp
    rw [hmap, ← List.prod_toFinset id hS_nodup, Nat.cast_prod]
    simp
  have hP_den_eq : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((p : ℚ) - 1) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hS_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hV_prod_eq : (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((v_min p + 1 : ℕ) : ℚ) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
  have hP_num_pos : (0 : ℚ) < ((S.prod : ℕ) : ℚ) ^ M := by
    rw [hP_num_eq]
    exact pow_pos (Finset.prod_pos fun p hp =>
      by exact_mod_cast (show 0 < p by have := hS_ge2 p (List.mem_toFinset.mp hp); omega)) M
  have hP_den_pos : (0 : ℚ) < (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M := by
    rw [hP_den_eq]
    exact pow_pos (Finset.prod_pos fun p hp => by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p (List.mem_toFinset.mp hp)
      linarith) M
  have hV_prod_pos : (0 : ℚ) < (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K := by
    rw [hV_prod_eq]
    exact pow_pos (Finset.prod_pos fun p _ => by exact_mod_cast Nat.succ_pos (v_min p)) K
  have hprod_d :
      ∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K) =
        ((S.prod : ℕ) : ℚ) ^ M /
          ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
            (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_pow,
        div_pow, ← hP_num_eq, ← hP_den_eq, ← hV_prod_eq]
    have h1 : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M ≠ 0 := ne_of_gt hP_den_pos
    have h2 : (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K ≠ 0 := ne_of_gt hV_prod_pos
    field_simp [h1, h2]
  rw [hprod_d]
  have hden_pos : (0 : ℚ) <
      ((S.prod : ℕ) : ℚ) ^ M /
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K) :=
    div_pos hP_num_pos (mul_pos hP_den_pos hV_prod_pos)
  rw [lt_div_iff₀ hden_pos]
  have hq :
      (((target - 1) ^ K * S.prod ^ M : ℕ) : ℚ) <
        ((2 ^ M * (S.map (fun p => p - 1)).prod ^ M *
          (S.map (fun p => v_min p + 1)).prod ^ K : ℕ) : ℚ) := by
    exact_mod_cast hcheck
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  have hden2_pos : (0 : ℚ) <
      (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
        (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K :=
    mul_pos hP_den_pos hV_prod_pos
  rw [← mul_div_assoc, div_lt_iff₀ hden2_pos]
  linarith

/-- End-to-end pure-kernel certificate wrapper for `target ≤ τ(N)` using `(M, K)`,
    an arbitrary sound floor `v_min`, optional `forced` list, `deficits` list, and an
    `excluded_branch` list of primes ruled out by the branch hypothesis. -/
theorem qpn_tau_ge_of_cert {N M K P_cut target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M ≤ (P_cut - 1) ^ M * 3 ^ K)
    (h_def : checkTauDeficits M K v_min deficits = true)
    (h_nondef : checkTauNonDeficits P_cut M K v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkTauTargetNat target M K v_min (forced ++ deficits) = true) :
    target ≤ N.divisors.card := by
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkTauDeficits_sound h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkTauTargetNat_sound h_nodup h_S_ge2 h_target
  rw [h_union] at h_target_q
  exact qpn_tau_ge_of_lagrangian h_qpn hM hP_cut
    (rat_euler_pow_le_nat_pow hP_cut h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkTauNonDeficits_sound h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

end UALBF.QPN.LagrangianMultiplicity
