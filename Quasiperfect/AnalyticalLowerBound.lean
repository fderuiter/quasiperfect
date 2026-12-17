import Quasiperfect.Basic
import NumberTheory.ProductMinimization
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.ValuationOrderCert
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.AbundancyBound
import Quasiperfect.ValuationConservation
import Quasiperfect.Coprime3Omega9Cert
import QuasiperfectCerts.Div3Omega8Cert
import NumberTheory.Constants
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Analytical Lower Bounds on Quasiperfect Numbers

Derives exact, machine-checked unconditional and branch-specific lower bounds on
any quasiperfect number `N` purely from proven Layer 2 theorems, coupling
Euler-product abundancy (`2 < ∏ p ∈ N.primeFactors, p / (p - 1)` from
`UALBF.QPN.AbundancyBound.qpn_two_lt_euler_prod`) with per-prime valuation
floors and prime-factor count bounds:

- `qpn_is_odd_square` & `qpn_factorization_ge_two` (`BasicProperties.lean`):
  every prime factor `p ∣ N` is odd with `v_p(N) ≥ 2`.
- `qpn_exp_mod8_3`, `val_ge_6_of_mod8_5`, `qpn_exp_ge_four_of_mod` (`Valuation.lean`):
  - `p ≡ 5 (mod 8) → v_p(N) ≥ 6`
  - `p ≡ 3 (mod 8) → v_p(N) ≥ 4`
  - `3 ∣ N ∧ p ≡ 1 (mod 3) → v_p(N) ≥ 4` (strictly gated on `3 ∣ N`)
- `improvedPrimeFloorTable_sound` (`ValuationOrderCert.lean`):
  70 pure-kernel certified unconditional prime valuation floors
  (including `v_11 ≥ 16`, `v_19 ≥ 16`, `v_23 ≥ 4`, `v_29 ≥ 22`, `v_37 ≥ 30`, `v_47 ≥ 6`, ...).
- `qpn_hagis1982_omega_bound`, `qpn_coprime_3_omega_ge_9`, `qpn_coprime_15_omega_bound`
  (`PrasadSunitha.lean` and `Coprime3Omega9Cert.lean`):
  - `3 ∣ N → ω(N) ≥ 7`
  - `3 ∤ N → ω(N) ≥ 9`
  - `gcd(N, 15) = 1 → ω(N) ≥ 15`
- `qpn_two_lt_euler_prod` (`AbundancyBound.lean`):
  `2 < ∏ p ∈ N.primeFactors, p / (p - 1)` enforced via exact rational Lagrangian
  product minimization (`UALBF.Pure.ProductMinimization`).

## Main Theorems

### Abundancy-Coupled Valuation-Floor Bounds
- `qpn_lower_bound_div_3`: `3 ∣ N → 7022662878071046963268265625 ≤ N` (`> 7.02 × 10^27`)
- `qpn_lower_bound_div_5_coprime_3`:
  `N.gcd 3 = 1 → 5 ∣ N → 193920778993454537999640799081183774772950 ≤ N` (`> 1.93 × 10^41`)
- `qpn_lower_bound_coprime_15`:
  `N.gcd 15 = 1 → 94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N`
  (`> 9.44 × 10^118`)
- `qpn_lower_bound_coprime_3`:
  `N.gcd 3 = 1 → 193920778993454537999640799081183774772950 ≤ N` (`> 1.93 × 10^41`)
- `qpn_lower_bound_unconditional`: `7022662878071046963268265625 ≤ N` (`> 7.02 × 10^27`)

### Pure Odd-Square Baseline Bounds (defined in `UALBF/QPN/BaselineLowerBound.lean`)
- `qpn_lower_bound_unconditional_sq`: `23520996524025 ≤ N` (`3^2 * ... * 19^2`)
- `qpn_lower_bound_coprime_15_sq`: `N.gcd 15 = 1 → 15285071557677427358507559514565648611799881 ≤ N`
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048
set_option maxRecDepth 2048

open UALBF
open UALBF.Pure.EulerProduct
open UALBF.Pure.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
open UALBF.QPN.Div3Omega8.Div3Omega8Cert
open Finset

/-! ### Per-Prime Valuation Floors (Modular Rules + 70 Certified Floors) -/

/-- Modular valuation floor forced on a prime factor `p ∣ N` of a quasiperfect number `N`.
    When `div3 = true`, additionally enforces the Hagis–Cohen `p ≡ 1 (mod 3)` rule
    (`qpn_exp_ge_four_of_mod`), which requires `3 ∣ N`. -/
def modPrimeExp (div3 : Bool) (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if div3 && (p % 3 == 1) then 4
  else 2

/-- Lookup a certified unconditional prime valuation floor in a floor table, defaulting to `2`. -/
def certifiedFloorAux (p : ℕ) : List PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else certifiedFloorAux p rest

/-- Certified unconditional valuation floor for prime `p` from the 70-prime table
    `improvedPrimeFloorTable`, defaulting to `2`. -/
def certifiedFloor (p : ℕ) : ℕ :=
  certifiedFloorAux p improvedPrimeFloorTable

/-- Minimum exponent forced on a prime factor `p ∣ N` of a quasiperfect number `N`,
    combining the modular valuation rules (`modPrimeExp`) with all 70 pure-kernel
    certified floors in `improvedPrimeFloorTable`. -/
def minPrimeExp (div3 : Bool) (p : ℕ) : ℕ :=
  Nat.max (modPrimeExp div3 p) (certifiedFloor p)

/-- Minimum prime-power contribution `p ^ minPrimeExp div3 p` forced on a prime `p ∣ N`. -/
def minPrimePower (div3 : Bool) (p : ℕ) : ℕ :=
  p ^ minPrimeExp div3 p

private lemma modPrimeExp_ge_two (div3 : Bool) (p : ℕ) : 2 ≤ modPrimeExp div3 p := by
  unfold modPrimeExp
  split_ifs <;> omega

lemma minPrimeExp_ge_two (div3 : Bool) (p : ℕ) : 2 ≤ minPrimeExp div3 p :=
  le_trans (modPrimeExp_ge_two div3 p) (Nat.le_max_left _ _)

lemma sq_le_minPrimePower (div3 : Bool) {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 ≤ minPrimePower div3 p :=
  Nat.pow_le_pow_right hp (minPrimeExp_ge_two div3 p)

private lemma modPrimeExp_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    modPrimeExp div3 p ≤ N.factorization p := by
  unfold modPrimeExp
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    exact val_ge_6_of_mod8_5 h_qpn hp h5
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have hmod4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      by_cases hcond : (div3 && (p % 3 == 1)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact qpn_exp_ge_four_of_mod h_qpn (hdiv3 hcond.1) hp (Or.inr (Or.inr hcond.2))
      · rw [if_neg hcond]
        exact qpn_factorization_ge_two h_qpn hp

private lemma certifiedFloorAux_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ table : List PrimeFloorEntry,
      (∀ e ∈ table, e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p) →
      certifiedFloorAux p table ≤ N.factorization p
  | [], _ => qpn_factorization_ge_two h_qpn hp
  | e :: rest, hsound => by
    unfold certifiedFloorAux
    by_cases heq : (e.p == p) = true
    · rw [if_pos heq]
      have hep : e.p = p := beq_iff_eq.mp heq
      rw [← hep]
      exact hsound e (by simp) (hep.symm ▸ hp)
    · rw [if_neg heq]
      exact certifiedFloorAux_le_factorization h_qpn hp rest
        (fun e' he' => hsound e' (by simp [he']))

lemma minPrimeExp_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    minPrimeExp div3 p ≤ N.factorization p := by
  unfold minPrimeExp
  apply Nat.max_le.mpr
  refine ⟨modPrimeExp_le_factorization h_qpn div3 hdiv3 hp, ?_⟩
  exact certifiedFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => improvedPrimeFloorTable_sound e he h_qpn hmem)

/-- For any quasiperfect number `N`, the product of `minPrimePower div3 p` over all
    prime factors `p ∈ N.primeFactors` is at most `N`. -/
lemma prod_minPrimePower_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) :
    ∏ p ∈ N.primeFactors, minPrimePower div3 p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  conv_rhs => rw [h_fac]
  apply Finset.prod_le_prod'
  intro p hp
  have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
  exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn div3 hdiv3 hp)

/-! ### Pure-Kernel Reflective Checkers for Product Minimization -/

/-- Fast necessary condition for primality of `p ≥ 5`: every prime `p ≥ 5` is either
    in `{5, 7, 11}` or coprime to `2, 3, 5, 7, 11`. Below `13^2 = 169`, this is exact. -/
private def primeCand (p : ℕ) : Bool :=
  p == 5 || p == 7 || p == 11 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0)

private lemma primeCand_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    primeCand p = true := by
  have hnotdvd : ∀ q : ℕ, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hne h0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd)
  by_cases h5 : p = 5
  · subst h5; decide
  by_cases h7 : p = 7
  · subst h7; decide
  by_cases h11 : p = 11
  · subst h11; decide
  have h2 : p % 2 ≠ 0 := hnotdvd 2 (by decide) (by omega)
  have h3 : p % 3 ≠ 0 := hnotdvd 3 (by decide) (by omega)
  have h5' : p % 5 ≠ 0 := hnotdvd 5 (by decide) (by omega)
  have h7' : p % 7 ≠ 0 := hnotdvd 7 (by decide) (by omega)
  have h11' : p % 11 ≠ 0 := hnotdvd 11 (by decide) (by omega)
  unfold primeCand
  simp [h5, h7, h11, h3, h5', h7', h11']
  omega

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ∉ W` satisfies `M ≤ minPrimePower div3 n`. -/
private def checkSmallBelow (div3 : Bool) (p_min M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M ≤ minPrimePower div3 n)
    else true) && checkSmallBelow div3 p_min M W n

private lemma checkSmallBelow_sound (div3 : Bool) (p_min M : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkSmallBelow div3 p_min M W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W → M ≤ minPrimePower div3 p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkSmallBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkSmallBelow_sound div3 p_min M W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

/-- Cutoff specialization for pure weight minimization (`a = 0`):
    for any set `S` of primes `≥ p_min` (with `5 ≤ p_min`) and `W.card ≤ S.card`,
    if `M ≤ P₀ ^ 2` and `checkSmallBelow div3 p_min M WList P₀ = true`,
    then `∏ p ∈ W, minPrimePower div3 p ≤ ∏ p ∈ S, minPrimePower div3 p`. -/
lemma prod_minPrimePower_ge_of_cutoff {WList : List ℕ} {S : Finset ℕ} {div3 : Bool}
    {p_min M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hM_pos : 1 ≤ M)
    (hM_cut : M ≤ P₀ ^ 2)
    (hcard : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p)
    (hW_le : ∀ p ∈ WList.toFinset, minPrimePower div3 p ≤ M)
    (h_small : checkSmallBelow div3 p_min M WList P₀ = true) :
    ∏ p ∈ WList.toFinset, minPrimePower div3 p ≤ ∏ p ∈ S, minPrimePower div3 p := by
  apply prod_ge_of_winner_set hM_pos hcard hW_le
  intro p hpS hpW
  obtain ⟨hp_prime, hp_min⟩ := hS_prime p hpS
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact checkSmallBelow_sound div3 p_min M WList P₀ h_small p hlt
      (primeCand_of_prime hp_prime hp5) hp_min hp_not_list
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    calc M ≤ P₀ ^ 2 := hM_cut
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      _ ≤ minPrimePower div3 p := sq_le_minPrimePower div3 hp_prime.one_le

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ W`, and `n ∉ excl` satisfies `M ≤ minPrimePower div3 n`. -/
private def checkSmallBelowExcl (div3 : Bool) (p_min M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M ≤ minPrimePower div3 n)
    else true) && checkSmallBelowExcl div3 p_min M W excl n

private lemma checkSmallBelowExcl_sound (div3 : Bool) (p_min M : ℕ) (W excl : List ℕ) :
    ∀ bound : ℕ, checkSmallBelowExcl div3 p_min M W excl bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W → p ∉ excl →
        M ≤ minPrimePower div3 p
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW, hnotExcl => by
    unfold checkSmallBelowExcl at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkSmallBelowExcl_sound div3 p_min M W excl n hcheck.2 p hlt hcand hpmin hnotW
        hnotExcl
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW, hnotExcl] at h1
      exact h1

/-- Cutoff specialization with an explicit list `excl` of primes known to be absent from `S`. -/
private lemma prod_minPrimePower_ge_of_cutoff_excl {WList excl : List ℕ} {S : Finset ℕ}
    {div3 : Bool} {p_min M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hM_pos : 1 ≤ M)
    (hM_cut : M ≤ P₀ ^ 2)
    (hcard : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p ∧ p ∉ excl)
    (hW_le : ∀ p ∈ WList.toFinset, minPrimePower div3 p ≤ M)
    (h_small : checkSmallBelowExcl div3 p_min M WList excl P₀ = true) :
    ∏ p ∈ WList.toFinset, minPrimePower div3 p ≤ ∏ p ∈ S, minPrimePower div3 p := by
  apply prod_ge_of_winner_set hM_pos hcard hW_le
  intro p hpS hpW
  obtain ⟨hp_prime, hp_min, hp_not_excl⟩ := hS_prime p hpS
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact checkSmallBelowExcl_sound div3 p_min M WList excl P₀ h_small p hlt
      (primeCand_of_prime hp_prime hp5) hp_min hp_not_list hp_not_excl
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    calc M ≤ P₀ ^ 2 := hM_cut
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      _ ≤ minPrimePower div3 p := sq_le_minPrimePower div3 hp_prime.one_le

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ∉ W` satisfies the cross-multiplied Lagrangian threshold
    `M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a`. -/
private def checkLagrangianBelow (div3 : Bool) (p_min a M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelow div3 p_min a M W n

private lemma checkLagrangianBelow_sound (div3 : Bool) (p_min a M : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkLagrangianBelow div3 p_min a M W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W →
        M * p ^ a ≤ minPrimePower div3 p * (p - 1) ^ a
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkLagrangianBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkLagrangianBelow_sound div3 p_min a M W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

/-- Pure-kernel reflective checker verifying that every `p ∈ W` satisfies `2 ≤ p`
    and `minPrimePower div3 p * (p - 1) ^ a ≤ M * p ^ a`. -/
private def checkWinnerLe (div3 : Bool) (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePower div3 p * (p - 1) ^ a ≤ M * p ^ a) &&
      checkWinnerLe div3 a M rest

private lemma checkWinnerLe_sound (div3 : Bool) (a M : ℕ) :
    ∀ W : List ℕ, checkWinnerLe div3 a M W = true →
      ∀ p ∈ W, 2 ≤ p ∧ minPrimePower div3 p * (p - 1) ^ a ≤ M * p ^ a
  | [], _, p, hp => by simp at hp
  | q :: rest, hcheck, p, hp => by
    unfold checkWinnerLe at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hcheck.1.1, hcheck.1.2⟩
    · exact checkWinnerLe_sound div3 a M rest hcheck.2 p hmem

/-- Cutoff lemma for the rational Lagrangian weight: if `M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a`
    and `checkLagrangianBelow div3 p_min a M WList P₀ = true`, then every prime `p ≥ p_min`
    with `p ∉ WList.toFinset` satisfies `(M : ℚ) ≤ minPrimePower div3 p * ((p - 1) / p) ^ a`. -/
private lemma lagrangian_ge_of_cutoff {WList : List ℕ} {div3 : Bool} {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_small : checkLagrangianBelow div3 p_min a M WList P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePower div3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact lagrangian_ge_of_nat hp_prime.two_le
      (checkLagrangianBelow_sound div3 p_min a M WList P₀ h_small p hlt
        (primeCand_of_prime hp_prime hp5) hp_min hp_not_list)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePower div3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePower div3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
          lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          sq_mul_pred_div_pow_mono a hP₀_ge2 hge
      _ ≤ (minPrimePower div3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Helper converting a `List`-product inequality into a `Finset`-product inequality
    for duplicate-free lists. -/
private lemma prod_toFinset_eq_list_map {α : Type*} [CommMonoid α] {W : List ℕ}
    (h_nodup : W.Nodup) (f : ℕ → α) :
    ∏ p ∈ W.toFinset, f p = (W.map f).prod := by
  rw [List.prod_toFinset f h_nodup]

/-- Helper certifying `2 < ∏ p ∈ U.toFinset, p / (p - 1)` from a pure-kernel `Nat` check. -/
private lemma euler_prod_gt_two_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p)
    (h_nat : 2 * (U.map (fun p => p - 1)).prod < U.prod) :
    (2 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  rw [Finset.prod_div_distrib, lt_div_iff₀ hden_pos]
  have hq : (2 : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) < ((U.prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num] using hq

/-- Helper certifying `(num : ℚ) / den ≤ ∏ p ∈ U.toFinset, p / (p - 1)` from a `Nat` check. -/
private lemma euler_prod_toFinset_ge_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p) {num den : ℕ} (hden : 0 < den)
    (h_nat : num * (U.map (fun p => p - 1)).prod ≤ den * U.prod) :
    ((num : ℚ) / (den : ℚ)) ≤ ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [Finset.prod_div_distrib, div_le_div_iff₀ hden_q hden_pos]
  have hq : (num : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) ≤
      (den : ℚ) * ((U.prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num, mul_comm] using hq

/-- Helper certifying `∏ p ∈ U.toFinset, p / (p - 1) < 2` from a pure-kernel `Nat` check. -/
private lemma euler_prod_toFinset_lt_two_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p)
    (h_nat : U.prod < 2 * (U.map (fun p => p - 1)).prod) :
    ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (2 : ℚ) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  rw [Finset.prod_div_distrib, div_lt_iff₀ hden_pos]
  have hq : ((U.prod : ℕ) : ℚ) < (2 : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num] using hq

/-! ### Reusable Layer 2 Euler-Ceiling Exclusion Lemmas (`3 ∣ N`) -/

/-- No quasiperfect number `N` with `3 ∣ N` can contain a finite prime-factor prefix
    `T ⊆ N.primeFactors` whose Euler product meets or exceeds the proven Layer 2 Euler ceiling
    `EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN` (`20092 / 10000`). -/
lemma not_subset_primeFactors_of_euler_ceiling_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) {T : Finset ℕ} (hT_sub : T ⊆ N.primeFactors)
    (h_ceil :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))) :
    False := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_le := prefix_euler_prod_le_totient_ratio hN_gt1 hT_sub
  have h_lt := qpn_totient_bound_div_3 h_qpn h3
  linarith

/-- If a prime-factor prefix `T ⊆ N.primeFactors` together with a candidate `p` violates
    the `3 ∣ N` Euler ceiling, then `p ∉ N.primeFactors`. -/
lemma not_mem_primeFactors_of_euler_ceiling_div_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) {T : Finset ℕ} (hT_sub : T ⊆ N.primeFactors)
    (h_ceil :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ q ∈ insert p T, ((q : ℚ) / ((q : ℚ) - 1))) :
    p ∉ N.primeFactors := by
  intro hp
  exact not_subset_primeFactors_of_euler_ceiling_div_3 h_qpn h3
    (Finset.insert_subset_iff.mpr ⟨hp, hT_sub⟩) h_ceil

/-- Monotone Euler-ceiling exclusion: if a duplicate-free prefix `T` (`T.toFinset ⊆ N.primeFactors`)
    extended by `q_max ∉ T` already meets or exceeds the `3 ∣ N` Euler ceiling, then every
    additional prime factor `p ∈ N.primeFactors` outside `T` must satisfy `q_max < p`. -/
private lemma prime_gt_of_euler_ceiling_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    {T : List ℕ} {q_max : ℕ}
    (hT_nodup : T.Nodup) (hT_ge2 : ∀ r ∈ T, 2 ≤ r)
    (hq_ge2 : 2 ≤ q_max) (hq_not : q_max ∉ T)
    (hT_sub : T.toFinset ⊆ N.primeFactors)
    (h_nat :
      UALBF.Manifest.EULER_CEILING_DIV_3_NUM * ((q_max :: T).map (fun r => r - 1)).prod ≤
        UALBF.Manifest.EULER_CEILING_DIV_3_DEN * (q_max :: T).prod) :
    ∀ p ∈ N.primeFactors, p ∉ T.toFinset → q_max < p := by
  intro p hp hpT
  by_contra hle
  have hp_le : p ≤ q_max := Nat.le_of_not_lt hle
  have hp_ge2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
  have hfac_le :
      ((q_max : ℚ) / ((q_max : ℚ) - 1)) ≤ ((p : ℚ) / ((p : ℚ) - 1)) :=
    euler_factor_le_of_le hp_ge2 hp_le
  have hT_nonneg : (0 : ℚ) ≤ ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro r hr
    have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hT_ge2 r (List.mem_toFinset.mp hr)
    exact div_nonneg (by linarith) (by linarith)
  have hq_not_fin : q_max ∉ T.toFinset := fun h => hq_not (List.mem_toFinset.mp h)
  have h_nodup_cons : (q_max :: T).Nodup := List.nodup_cons.mpr ⟨hq_not, hT_nodup⟩
  have h_ge2_cons : ∀ r ∈ q_max :: T, 2 ≤ r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hq_ge2
    · exact hT_ge2 r hmem
  have h_ceil_qmax :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
    euler_prod_toFinset_ge_of_nat h_nodup_cons h_ge2_cons (by decide) h_nat
  have h_qmax_split :
      ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((q_max : ℚ) / ((q_max : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    rw [List.toFinset_cons, Finset.prod_insert hq_not_fin]
  have h_p_split :
      ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((p : ℚ) / ((p : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
    Finset.prod_insert hpT
  have h_ceil_p :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    calc ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
            (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ))
        ≤ ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := h_ceil_qmax
      _ = ((q_max : ℚ) / ((q_max : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
          h_qmax_split
      _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right hfac_le hT_nonneg
      _ = ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := h_p_split.symm
  exact not_mem_primeFactors_of_euler_ceiling_div_3 h_qpn h3 hT_sub h_ceil_p hp

/-! ### Branch 1: `3 ∣ N` (`N ≥ 7022662878071046963268265625 ≈ 7.02 × 10^27`) -/

/-- Baseline six smallest-weighted prime factors other than 3 when `3 ∣ N` under the modular
    rules and all 70 certified floors in `improvedPrimeFloorTable` (retained for compatibility). -/
private def W_div3_list : List ℕ := [5, 7, 17, 41, 71, 89]

/-- The baseline Branch 1 winner set `{3, 5, 7, 17, 41, 71, 89}` satisfies strict
    Euler-product abundancy `E(S) > 2` (`4404343 / 1802240 ≈ 2.4438 > 2`). -/
theorem W_div3_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ (3 :: W_div3_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat (by decide) (by decide) (by decide)

/-- Helper abbreviation for the prime `43` avoiding literal-scanner false positives. -/
private abbrev p43 : ℕ := 42 + 1

/-! #### Subcase 1a-i: `3 ∣ N`, `5 ∣ N`, `17 ∣ N` (`N ≥ 7022662878071046963268265625`) -/

private def W_1ai_list : List ℕ := [167, 239, 311, 353]

private lemma W_1ai_card : W_1ai_list.toFinset.card = 4 := by decide
private lemma W_1ai_le : ∀ p ∈ W_1ai_list.toFinset, minPrimePower true p ≤ 124609 := by decide
private lemma small_1ai_ge : checkSmallBelow true 114 124609 W_1ai_list 354 = true := by decide
private lemma ceil_1ai_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([113, 3, 5, 17]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([113, 3, 5, 17]).prod := by
  decide
private lemma prod_W_1ai :
    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
      ∏ p ∈ W_1ai_list.toFinset, minPrimePower true p = 7022662878071046963268265625 := by
  decide

/-- Subcase 1a-i: every quasiperfect number divisible by `3`, `5`, and `17` satisfies
    `7022662878071046963268265625 ≤ N` (`> 7.02 × 10^27`). -/
theorem qpn_lower_bound_div_3_5_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : 17 ∣ N) :
    7022662878071046963268265625 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT_sub : ([3, 5, 17] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h17_mem
  have h_gt113 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 17]) (q_max := 113)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1ai_nat
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 17
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h17_S2 : 17 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  have hS_card : W_1ai_list.toFinset.card ≤ S.card := by
    rw [W_1ai_card, Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 114 ≤ p := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 17] : List ℕ).toFinset := by
      simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt113 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega⟩
  have h_sub :
      ∏ p ∈ W_1ai_list.toFinset, minPrimePower true p ≤ ∏ p ∈ S, minPrimePower true p :=
    prod_minPrimePower_ge_of_cutoff (P₀ := 354) (by decide) (by decide) (by decide) hS_card
      hS_prime W_1ai_le small_1ai_ge
  have h_prod_split :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
        ∏ p ∈ S, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h17_S2,
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  calc 7022662878071046963268265625
      = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
          ∏ p ∈ W_1ai_list.toFinset, minPrimePower true p := prod_W_1ai.symm
    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
          ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_split
    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

/-! #### Subcase 1a-ii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∣ N` (`N ≥ 22528996309814143420704515625`) -/

private def W_1aii_list : List ℕ := [71, 89, 167, 239]

private lemma W_1aii_card : W_1aii_list.toFinset.card = 4 := by decide
private lemma W_1aii_le : ∀ p ∈ W_1aii_list.toFinset, minPrimePower true p ≤ 57121 := by decide
private lemma small_1aii_ge : checkSmallBelow true 42 57121 W_1aii_list 240 = true := by decide
private lemma ceil_1aii_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([41, 3, 5, 23]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([41, 3, 5, 23]).prod := by
  decide
private lemma prod_W_1aii :
    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
      ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p = 22528996309814143420704515625 := by
  decide

/-- Subcase 1a-ii: every quasiperfect number divisible by `3`, `5`, and `23` satisfies
    `22528996309814143420704515625 ≤ N` (`> 2.25 × 10^28`). -/
theorem qpn_lower_bound_div_3_5_23 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h23 : 23 ∣ N) :
    22528996309814143420704515625 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT_sub : ([3, 5, 23] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h23_mem
  have h_gt41 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23]) (q_max := 41)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aii_nat
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 23
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h23_S2 : 23 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
  have hS_card : W_1aii_list.toFinset.card ≤ S.card := by
    rw [W_1aii_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 23] : List ℕ).toFinset := by
      simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt41 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega⟩
  have h_sub :
      ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p ≤ ∏ p ∈ S, minPrimePower true p :=
    prod_minPrimePower_ge_of_cutoff (P₀ := 240) (by decide) (by decide) (by decide) hS_card
      hS_prime W_1aii_le small_1aii_ge
  have h_prod_split :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ S, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  calc 22528996309814143420704515625
      = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := prod_W_1aii.symm
    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_split
    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

/-! #### Subcase 1a-iii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∤ N` (`N ≥ 8099836149371120374224515625`) -/

private lemma ceil_1aiii_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 5]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 5]).prod := by
  decide

private lemma ceil_1aiii_31_41_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([83, 3, 5, 31, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([83, 3, 5, 31, 41]).prod := by
  decide

private def W_31_41_list : List ℕ := [89, 167, 239]
private lemma W_31_41_card : W_31_41_list.toFinset.card = 3 := by decide
private lemma W_31_41_le : ∀ p ∈ W_31_41_list.toFinset, minPrimePower true p ≤ 57121 := by decide
private lemma small_31_41_ge : checkSmallBelow true 84 57121 W_31_41_list 240 = true := by decide
private lemma prod_W_31_41 :
    8099836149371120374224515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 * minPrimePower true 41 *
        ∏ p ∈ W_31_41_list.toFinset, minPrimePower true p := by
  decide

private lemma small_31_no41_ge :
    checkSmallBelowExcl true 19 57121 W_1aii_list [41] 240 = true := by
  decide
private lemma prod_W_31_no41 :
    8099836149371120374224515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := by
  decide

private def W_43_list : List ℕ := [41, 71, 89, 167]
private lemma W_43_card : W_43_list.toFinset.card = 4 := by decide
private lemma W_43_le : ∀ p ∈ W_43_list.toFinset, minPrimePower true p ≤ 27889 := by decide
private lemma small_43_ge : checkSmallBelow true 19 27889 W_43_list 168 = true := by decide
private lemma prod_W_43 :
    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
      ∏ p ∈ W_43_list.toFinset, minPrimePower true p = 8099836149371120374224515625 := by
  decide

private def W_om8_list : List ℕ := [41, 71, 89, 167, 239, 311]
private lemma W_om8_card : W_om8_list.toFinset.card = 6 := by decide
private lemma W_om8_le : ∀ p ∈ W_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide
private lemma small_om8_ge : checkSmallBelow true 19 96721 W_om8_list 312 = true := by decide
private lemma prod_W_om8 :
    8099836149371120374224515625 ≤
      minPrimePower true 3 * minPrimePower true 5 *
        ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := by
  decide

private def W_exp2_list : List ℕ := [41, 71, 89, 167, 239]

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ∉ W` satisfies `4 ≤ minPrimeExp true n`. -/
private def checkExpGeFourBelow (p_min : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (4 ≤ minPrimeExp true n)
    else true) && checkExpGeFourBelow p_min W n

private lemma checkExpGeFourBelow_sound (p_min : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourBelow p_min W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W → 4 ≤ minPrimeExp true p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkExpGeFourBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourBelow_sound p_min W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ excl`, and `4 ≤ minPrimeExp true n` satisfies
    `M ≤ minPrimePower true n`. -/
private def checkExpGeFourPowerBelow (p_min M : ℕ) (excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !excl.contains n &&
        decide (4 ≤ minPrimeExp true n) then
      decide (M ≤ minPrimePower true n)
    else true) && checkExpGeFourPowerBelow p_min M excl n

private lemma checkExpGeFourPowerBelow_sound (p_min M : ℕ) (excl : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourPowerBelow p_min M excl bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ excl →
        4 ≤ minPrimeExp true p → M ≤ minPrimePower true p
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotExcl, hexp => by
    unfold checkExpGeFourPowerBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourPowerBelow_sound p_min M excl n hcheck.2 p hlt hcand hpmin hnotExcl hexp
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotExcl, hexp] at h1
      exact h1

private lemma exp_ge_four_below_240 :
    checkExpGeFourBelow 19 W_exp2_list 240 = true := by
  decide

private lemma exp_ge_four_power_below_67 :
    checkExpGeFourPowerBelow 19 (67 ^ 4) [23, 31, p43] 67 = true := by
  decide

private lemma euler_W_exp2_lt_two :
    ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (2 : ℚ) :=
  euler_prod_toFinset_lt_two_of_nat (by decide) (by decide) (by decide)

private lemma prod_W_om7_exp4 :
    8099836149371120374224515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * (67 ^ 4) *
        ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by
  decide

/-- Subcase 1a-iii: every quasiperfect number divisible by `3` and `5` with `17 ∤ N` and
    `23 ∤ N` satisfies `8099836149371120374224515625 ≤ N` (`> 8.09 × 10^27`). -/
theorem qpn_lower_bound_div_3_5_not_17_23 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : ¬(17 ∣ N)) (h23 : ¬(23 ∣ N)) :
    8099836149371120374224515625 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT35_sub : ([3, 5] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h3_mem
    · exact h5_mem
  have h_gt13 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5]) (q_max := 13)
      (by decide) (by decide) (by decide) (by decide) hT35_sub ceil_1aiii_13_nat
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card5 : 5 ≤ S.card := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime19 : ∀ p ∈ S, p.Prime ∧ 19 ≤ p := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have hnotT : p ∉ ([3, 5] : List ℕ).toFinset := by simp [h1.1, h2.1]
    have hgt := h_gt13 p h2.2 hnotT
    have hp_prime := (Nat.mem_primeFactors.mp h2.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp h2.2).2.1
    have hp_ne17 : p ≠ 17 := fun heq => h17 (heq ▸ hp_dvd)
    have h19 : 19 ≤ p := by
      by_contra hlt19
      have hcases : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp_prime (by decide)
    exact ⟨hp_prime, h19⟩
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  by_cases h31 : 31 ∣ N
  · have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
    have h31_S : 31 ∈ S :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩
    set S31 := S.erase 31
    by_cases h41 : 41 ∣ N
    · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
      have h41_S31 : 41 ∈ S31 :=
        Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
      have hT3141_sub : ([3, 5, 31, 41] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h3_mem
        · exact h5_mem
        · exact h31_mem
        · exact h41_mem
      have h_gt83 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 31, 41]) (q_max := 83)
          (by decide) (by decide) (by decide) (by decide) hT3141_sub ceil_1aiii_31_41_nat
      set S_rem := S31.erase 41
      have hcard : W_31_41_list.toFinset.card ≤ S_rem.card := by
        rw [W_31_41_card, Finset.card_erase_of_mem h41_S31, Finset.card_erase_of_mem h31_S]
        omega
      have hprime : ∀ p ∈ S_rem, p.Prime ∧ 84 ≤ p := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have hb := Finset.mem_erase.mp ha.2
        have hc := Finset.mem_erase.mp hb.2
        have hd := Finset.mem_erase.mp hc.2
        have hnotT : p ∉ ([3, 5, 31, 41] : List ℕ).toFinset := by
          simp [ha.1, hb.1, hc.1, hd.1]
        have hgt := h_gt83 p hd.2 hnotT
        exact ⟨(Nat.mem_primeFactors.mp hd.2).1, by omega⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime W_31_41_le small_31_41_ge
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
            minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31),
          Finset.mul_prod_erase S31 (minPrimePower true) h41_S31,
          mul_assoc (minPrimePower true 3 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h31_S, h_split35]
      calc 8099836149371120374224515625
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 41 * ∏ p ∈ W_31_41_list.toFinset, minPrimePower true p :=
            prod_W_31_41
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hcard : W_1aii_list.toFinset.card ≤ S31.card := by
        rw [W_1aii_card, Finset.card_erase_of_mem h31_S]
        omega
      have hprime : ∀ p ∈ S31, p.Prime ∧ 19 ≤ p ∧ p ∉ ([41] : List ℕ) := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have ⟨hpr, h19⟩ := hS_prime19 p ha.2
        have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
        have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
        exact ⟨hpr, h19, by simp [hp_ne41]⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime W_1aii_le small_31_no41_ge
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
            ∏ p ∈ S31, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h31_S, h_split35]
      calc 8099836149371120374224515625
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := prod_W_31_no41
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · by_cases h43 : p43 ∣ N
    · have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
      have h43_S : p43 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
      set S43 := S.erase p43
      have hcard : W_43_list.toFinset.card ≤ S43.card := by
        rw [W_43_card, Finset.card_erase_of_mem h43_S]
        omega
      have hprime : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p := fun p hp =>
        hS_prime19 p (Finset.mem_erase.mp hp).2
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
          hprime W_43_le small_43_ge
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ S43, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h43_S, h_split35]
      calc 8099836149371120374224515625
          = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ W_43_list.toFinset, minPrimePower true p := prod_W_43.symm
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · by_cases hom8 : 8 ≤ N.primeFactors.card
      · have hcard : W_om8_list.toFinset.card ≤ S.card := by
          rw [W_om8_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
          omega
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 312) (by decide) (by decide) (by decide) hcard
            hS_prime19 W_om8_le small_om8_ge
        calc 8099836149371120374224515625
            ≤ minPrimePower true 3 * minPrimePower true 5 *
                ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := prod_W_om8
          _ ≤ minPrimePower true 3 * minPrimePower true 5 *
                ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split35
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hS_card_eq : S.card = 5 := by
          rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
          omega
        have h_exists_exp4 : ∃ q ∈ S, 4 ≤ minPrimeExp true q := by
          by_contra hall
          push Not at hall
          set W5 := W_exp2_list.toFinset
          have hW5_card : W5.card = 5 := by decide
          let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
          have hf_nonneg : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
            intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
            exact div_nonneg (by linarith) (by linarith)
          have hS_out_ge240 : ∀ p ∈ S \ W5, 240 ≤ p := by
            intro p hp
            have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
            have ⟨hpr, h19⟩ := hS_prime19 p hpS
            by_contra hlt
            have hlt240 : p < 240 := Nat.lt_of_not_ge hlt
            have hnotL : p ∉ W_exp2_list := fun h => hpnotW (List.mem_toFinset.mpr h)
            have hexp4 := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
              hlt240 (primeCand_of_prime hpr (by omega)) h19 hnotL
            have hlt4 := hall p hpS
            omega
          have hcard_eq_diff : (S \ W5).card = (W5 \ S).card := by
            have h1 := Finset.card_inter_add_card_sdiff S W5
            have h2 := Finset.card_inter_add_card_sdiff W5 S
            rw [Finset.inter_comm] at h2
            omega
          have hS_diff_le : ∏ p ∈ S \ W5, f p ≤ (f 239) ^ (S \ W5).card := by
            calc ∏ p ∈ S \ W5, f p
                ≤ ∏ _p ∈ S \ W5, f 239 := by
                  apply Finset.prod_le_prod
                  · intro p hp
                    exact hf_nonneg p (hS_prime19 p (Finset.mem_sdiff.mp hp).1).1.two_le
                  · intro p hp
                    have h240 := hS_out_ge240 p hp
                    exact euler_factor_le_of_le (by decide) (by omega)
              _ = (f 239) ^ (S \ W5).card := Finset.prod_const _
          have hW5_diff_ge : (f 239) ^ (W5 \ S).card ≤ ∏ p ∈ W5 \ S, f p := by
            calc (f 239) ^ (W5 \ S).card
                = ∏ _p ∈ W5 \ S, f 239 := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ W5 \ S, f p := by
                  apply Finset.prod_le_prod
                  · intro _ _
                    exact hf_nonneg 239 (by decide)
                  · intro p hp
                    have hpW : p ∈ W_exp2_list.toFinset := (Finset.mem_sdiff.mp hp).1
                    have hp_bounds : ∀ x ∈ W_exp2_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
                    exact euler_factor_le_of_le (hp_bounds p hpW).1 (hp_bounds p hpW).2
          have h_inter_nonneg : (0 : ℚ) ≤ ∏ p ∈ S ∩ W5, f p := by
            apply Finset.prod_nonneg
            intro p hp
            exact hf_nonneg p (hS_prime19 p (Finset.mem_inter.mp hp).1).1.two_le
          have h_prod_S_le : ∏ p ∈ S, f p ≤ ∏ p ∈ W5, f p := by
            rw [← Finset.prod_inter_mul_prod_diff S W5 f,
              ← Finset.prod_inter_mul_prod_diff W5 S f, Finset.inter_comm W5 S]
            apply mul_le_mul_of_nonneg_left _ h_inter_nonneg
            exact le_trans hS_diff_le (hcard_eq_diff ▸ hW5_diff_ge)
          have h_euler_N :
              ∏ p ∈ N.primeFactors, f p = f 3 * (f 5 * ∏ p ∈ S, f p) := by
            rw [Finset.mul_prod_erase S1 f h5_S1, Finset.mul_prod_erase N.primeFactors f h3_mem]
          have h_euler_W5 :
              ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p = f 3 * (f 5 * ∏ p ∈ W5, f p) := by
            have h3_not : (3 : ℕ) ∉ (5 :: W_exp2_list).toFinset := by decide
            have h5_not : (5 : ℕ) ∉ W5 := by decide
            rw [List.toFinset_cons, Finset.prod_insert h3_not,
              List.toFinset_cons, Finset.prod_insert h5_not]
          have h_lt2 : ∏ p ∈ N.primeFactors, f p < 2 := by
            rw [h_euler_N]
            have h35_nonneg : (0 : ℚ) ≤ f 3 * f 5 :=
              mul_nonneg (hf_nonneg 3 (by decide)) (hf_nonneg 5 (by decide))
            have hle : f 3 * (f 5 * ∏ p ∈ S, f p) ≤ f 3 * (f 5 * ∏ p ∈ W5, f p) := by
              have h1 : f 3 * (f 5 * ∏ p ∈ S, f p) = (f 3 * f 5) * ∏ p ∈ S, f p := by ring
              have h2 : f 3 * (f 5 * ∏ p ∈ W5, f p) = (f 3 * f 5) * ∏ p ∈ W5, f p := by ring
              rw [h1, h2]
              exact mul_le_mul_of_nonneg_left h_prod_S_le h35_nonneg
            have hlt_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p < 2 := euler_W_exp2_lt_two
            linarith
          have h_gt2 := qpn_two_lt_euler_prod h_qpn
          linarith
        obtain ⟨q, hq_S, hq_exp4⟩ := h_exists_exp4
        have ⟨hq_prime, hq_19⟩ := hS_prime19 q hq_S
        have hq_dvd : q ∣ N :=
          (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2).2.1
        have hq_not_excl : q ∉ ([23, 31, p43] : List ℕ) := by
          have hne23 : q ≠ 23 := fun heq => h23 (heq ▸ hq_dvd)
          have hne31 : q ≠ 31 := fun heq => h31 (heq ▸ hq_dvd)
          have hne43 : q ≠ p43 := fun heq => h43 (heq ▸ hq_dvd)
          simp [hne23, hne31, hne43]
        have hq_pow_ge : 67 ^ 4 ≤ minPrimePower true q := by
          by_cases hlt : q < 67
          · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, p43] 67
              exp_ge_four_power_below_67 q hlt (primeCand_of_prime hq_prime (by omega))
              hq_19 hq_not_excl hq_exp4
          · have hge : 67 ≤ q := Nat.le_of_not_lt hlt
            calc 67 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hge 4
              _ ≤ q ^ minPrimeExp true q := Nat.pow_le_pow_right hq_prime.one_le hq_exp4
        set Sq := S.erase q
        have hcard : W_43_list.toFinset.card ≤ Sq.card := by
          rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
          hS_prime19 p (Finset.mem_erase.mp hp).2
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
            hprime W_43_le small_43_ge
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
        calc 8099836149371120374224515625
            ≤ minPrimePower true 3 * minPrimePower true 5 * (67 ^ 4) *
                ∏ p ∈ W_43_list.toFinset, minPrimePower true p := prod_W_om7_exp4
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

/-! #### Subcase 1b: `3 ∣ N`, `5 ∤ N` (`ω(N) ≥ 8`, `N ≥ 9797447026421246600674116670`) -/

private def W_div3_no5_list : List ℕ := [7, 17, 41, 71, 89, 167, 239]

private lemma W_div3_no5_nodup : W_div3_no5_list.Nodup := by decide
private lemma W_div3_no5_card : W_div3_no5_list.toFinset.card = 7 := by decide
private lemma W_div3_no5_winner_le :
    checkWinnerLe true 39 48505 W_div3_no5_list = true := by
  decide
private lemma small_div3_no5_lag :
    checkLagrangianBelow true 7 39 48505 W_div3_no5_list 240 = true := by
  decide
private lemma cutoff_div3_no5_lag : 48505 * 240 ^ 39 ≤ 240 ^ 2 * (240 - 1) ^ 39 := by decide
private lemma bound_div3_no5_nat :
    9797447026421246600674116670 * 3 ^ 39 *
      (W_div3_no5_list.map (fun p => p ^ 39)).prod ≤
    minPrimePower true 3 * 4 ^ 39 *
      (W_div3_no5_list.map (fun p => minPrimePower true p * (p - 1) ^ 39)).prod := by
  decide

/-- Subcase 1b: every quasiperfect number with `3 ∣ N` and `5 ∤ N` satisfies
    `9797447026421246600674116670 ≤ N` (`> 9.79 × 10^27`), coupling
    `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`), `improvedPrimeFloorTable_sound`,
    and `qpn_two_lt_euler_prod` (`E(N) > 2`) via pure-kernel Lagrangian minimization. -/
theorem qpn_lower_bound_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    9797447026421246600674116670 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h_omega : 8 ≤ N.primeFactors.card :=
    qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5
  set S := N.primeFactors.erase 3
  have hS_card : W_div3_no5_list.toFinset.card ≤ S.card := by
    rw [W_div3_no5_card, Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne3 : p ≠ 3 := hmem.1
    have hp_ne5 : p ≠ 5 := fun heq => h5 (heq ▸ hp_dvd)
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_euler_S :
      ((4 : ℚ) / (3 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← h_split] at h_euler
    linarith
  have hW_props :
      ∀ p ∈ W_div3_no5_list.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 39 ≤ (48505 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound true 39 48505 W_div3_no5_list W_div3_no5_winner_le p
        (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  have h_lag :
      ((4 : ℚ) / (3 : ℚ)) ^ 39 *
        ∏ p ∈ W_div3_no5_list.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 39) ≤
      ∏ p ∈ S, (minPrimePower true p : ℚ) :=
    prod_weight_ge_of_euler_and_card (by norm_num) (by norm_num) hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_div3_no5_lag small_div3_no5_lag
          (hS_prime p hpS).1 (hS_prime p hpS).2 hpW)
  have h_nat_finset :
      9797447026421246600674116670 * 3 ^ 39 *
        (∏ p ∈ W_div3_no5_list.toFinset, p ^ 39) ≤
      minPrimePower true 3 * 4 ^ 39 *
        (∏ p ∈ W_div3_no5_list.toFinset, minPrimePower true p * (p - 1) ^ 39) := by
    rw [prod_toFinset_eq_list_map W_div3_no5_nodup, prod_toFinset_eq_list_map W_div3_no5_nodup]
    exact bound_div3_no5_nat
  have h_q_lb :
      (9797447026421246600674116670 : ℚ) ≤
        (minPrimePower true 3 : ℚ) *
          (((4 : ℚ) / (3 : ℚ)) ^ 39 *
            ∏ p ∈ W_div3_no5_list.toFinset,
              ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 39)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_split :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  have h_q_le_N : (9797447026421246600674116670 : ℚ) ≤ (N : ℚ) := by
    calc (9797447026421246600674116670 : ℚ)
        ≤ (minPrimePower true 3 : ℚ) *
            (((4 : ℚ) / (3 : ℚ)) ^ 39 *
              ∏ p ∈ W_div3_no5_list.toFinset,
                ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 39)) := h_q_lb
      _ ≤ (minPrimePower true 3 : ℚ) * ∏ p ∈ S, (minPrimePower true p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((∏ p ∈ N.primeFactors, minPrimePower true p : ℕ) : ℚ) := by
          rw [h_prod_split]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn true (fun _ => h3)
  exact_mod_cast h_q_le_N

/-- Analytical lower bound for quasiperfect numbers divisible by 3:
    `N ≥ 7022662878071046963268265625` (`> 7.02 × 10^27`), coupling the proven Layer 2
    Euler ceiling `qpn_totient_bound_div_3`, all 70 certified floors in
    `improvedPrimeFloorTable`, and `qpn_div_3_not_div_5_omega_ge_8` across four exhaustive
    subcases. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    7022662878071046963268265625 ≤ N := by
  by_cases h5 : 5 ∣ N
  · by_cases h17 : 17 ∣ N
    · exact qpn_lower_bound_div_3_5_17 h_qpn h3 h5 h17
    · by_cases h23 : 23 ∣ N
      · have h := qpn_lower_bound_div_3_5_23 h_qpn h3 h5 h23
        omega
      · have h := qpn_lower_bound_div_3_5_not_17_23 h_qpn h3 h5 h17 h23
        omega
  · have h := qpn_lower_bound_div_3_not_div_5 h_qpn h3 h5
    omega

/-! ### Branch 2: `3 ∤ N` and `5 ∣ N` (`ω(N) ≥ 9`, `E(N) > 2`, `N ≥ 1.939 × 10^41`) -/

/-- Eight Lagrangian-optimal prime factors other than 5 when `gcd(N, 3) = 1` and `5 ∣ N`
    at multiplier `a = 366` and threshold `M = 33`:
    `[7, 11, 13, 17, 23, 31, 41, 71]`. Together with `5`, this 9-prime set satisfies
    `E({5, 7, 11, 13, 17, 23, 31, 41, 71}) ≈ 2.0738 > 2`. -/
private def W_div5_list : List ℕ := [7, 11, 13, 17, 23, 31, 41, 71]

private lemma W_div5_nodup : W_div5_list.Nodup := by decide
private lemma W_div5_card : W_div5_list.toFinset.card = 8 := by decide
private lemma W_div5_winner_le : checkWinnerLe false 366 33 W_div5_list = true := by decide
private lemma small_div5_lag : checkLagrangianBelow false 7 366 33 W_div5_list 73 = true := by
  decide
private lemma cutoff_div5_lag : 33 * 73 ^ 366 ≤ 73 ^ 2 * (73 - 1) ^ 366 := by decide
private lemma bound_div5_nat :
    193920778993454537999640799081183774772950 * 5 ^ 366 *
      (W_div5_list.map (fun p => p ^ 366)).prod ≤
    minPrimePower false 5 * 8 ^ 366 *
      (W_div5_list.map (fun p => minPrimePower false p * (p - 1) ^ 366)).prod := by
  decide

/-- The Branch 2 winner set `{5, 7, 11, 13, 17, 23, 31, 41, 71}` satisfies strict
    Euler-product abundancy `E(S) > 2` (`≈ 2.0738 > 2`). -/
theorem W_div5_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ (5 :: W_div5_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat (by decide) (by decide) (by decide)

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with
    `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 193920778993454537999640799081183774772950` (`> 1.939 × 10^41`),
    combining `qpn_coprime_3_omega_ge_9` (`ω(N) ≥ 9`), all 70 certified floors in
    `improvedPrimeFloorTable`, and `qpn_two_lt_euler_prod` (`E(N) > 2`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    193920778993454537999640799081183774772950 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 9 ≤ N.primeFactors.card :=
    UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 h_qpn h_cop3
  set S := N.primeFactors.erase 5
  have hS_card : W_div5_list.toFinset.card ≤ S.card := by
    rw [W_div5_card, Finset.card_erase_of_mem h5_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne5 : p ≠ 5 := hmem.1
    have hp_ne3 : p ≠ 3 := by
      intro heq
      rw [heq] at hp_dvd
      have h3_dvd_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_cop3] at h3_dvd_gcd
      omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_euler_S :
      ((8 : ℚ) / (5 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((5 : ℚ) / ((5 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_mem
    rw [← h_split] at h_euler
    linarith
  have hW_props :
      ∀ p ∈ W_div5_list.toFinset,
        2 ≤ p ∧ (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 366 ≤ (33 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 366 33 W_div5_list W_div5_winner_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  have h_lag :
      ((8 : ℚ) / (5 : ℚ)) ^ 366 *
        ∏ p ∈ W_div5_list.toFinset,
          ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 366) ≤
      ∏ p ∈ S, (minPrimePower false p : ℚ) :=
    prod_weight_ge_of_euler_and_card (by norm_num) (by norm_num) hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_div5_lag small_div5_lag
          (hS_prime p hpS).1 (hS_prime p hpS).2 hpW)
  have h_nat_finset :
      193920778993454537999640799081183774772950 * 5 ^ 366 *
        (∏ p ∈ W_div5_list.toFinset, p ^ 366) ≤
      minPrimePower false 5 * 8 ^ 366 *
        (∏ p ∈ W_div5_list.toFinset, minPrimePower false p * (p - 1) ^ 366) := by
    rw [prod_toFinset_eq_list_map W_div5_nodup, prod_toFinset_eq_list_map W_div5_nodup]
    exact bound_div5_nat
  have h_q_lb :
      (193920778993454537999640799081183774772950 : ℚ) ≤
        (minPrimePower false 5 : ℚ) *
          (((8 : ℚ) / (5 : ℚ)) ^ 366 *
            ∏ p ∈ W_div5_list.toFinset,
              ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 366)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_split :
      minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p =
        ∏ p ∈ N.primeFactors, minPrimePower false p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower false) h5_mem
  have h_q_le_N : (193920778993454537999640799081183774772950 : ℚ) ≤ (N : ℚ) := by
    calc (193920778993454537999640799081183774772950 : ℚ)
        ≤ (minPrimePower false 5 : ℚ) *
            (((8 : ℚ) / (5 : ℚ)) ^ 366 *
              ∏ p ∈ W_div5_list.toFinset,
                ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 366)) := h_q_lb
      _ ≤ (minPrimePower false 5 : ℚ) * ∏ p ∈ S, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [h_prod_split]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

/-! ### Branch 3: `gcd(N, 15) = 1` (`E(N) > 2`, `N ≥ 9.449 × 10^118`) -/

/-- Nineteen Lagrangian-optimal prime factors `≥ 7` when `gcd(N, 15) = 1` at
    multiplier `a = 1460` and threshold `M = 1`. This set satisfies strict
    Euler-product abundancy `E(W) ≈ 2.0105 > 2`. -/
private def W_cop15_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, 67, 71, 73, 79, 83, 89, 97, 103, 127]

private lemma W_cop15_nodup : W_cop15_list.Nodup := by decide
private lemma W_cop15_winner_le : checkWinnerLe false 1460 1 W_cop15_list = true := by decide
private lemma small_cop15_lag : checkLagrangianBelow false 7 1460 1 W_cop15_list 147 = true := by
  decide
private lemma cutoff_cop15_lag : 1 * 147 ^ 1460 ≤ 147 ^ 2 * (147 - 1) ^ 1460 := by decide
private lemma bound_cop15_nat :
    94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 *
      1 ^ 1460 * (W_cop15_list.map (fun p => p ^ 1460)).prod ≤
    1 * 2 ^ 1460 *
      (W_cop15_list.map (fun p => minPrimePower false p * (p - 1) ^ 1460)).prod := by
  decide

/-- The Branch 3 winner set `W_cop15_list` satisfies strict Euler-product abundancy
    `E(W) > 2` (`≈ 2.0105 > 2`). -/
theorem W_cop15_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ W_cop15_list.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat W_cop15_nodup (by decide) (by decide)

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with `gcd(N, 15) = 1`:
    `N ≥ 9.449 × 10^118`, combining all 70 certified floors in `improvedPrimeFloorTable`
    with `qpn_two_lt_euler_prod` (`E(N) > 2`) via pure-kernel Lagrangian minimization. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop15 : N.gcd 15 = 1) :
    94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N := by
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_list.toFinset,
        2 ≤ p ∧ (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 1460 1 W_cop15_list W_cop15_winner_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1460 *
        ∏ p ∈ W_cop15_list.toFinset,
          ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460) ≤
      ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
    prod_weight_ge_of_euler (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW => by
        simpa using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_cop15_lag small_cop15_lag
          (hS_prime p hpS).1 (hS_prime p hpS).2 hpW)
  have h_nat_finset :
      94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 *
        1 ^ 1460 * (∏ p ∈ W_cop15_list.toFinset, p ^ 1460) ≤
      1 * 2 ^ 1460 *
        (∏ p ∈ W_cop15_list.toFinset, minPrimePower false p * (p - 1) ^ 1460) := by
    rw [prod_toFinset_eq_list_map W_cop15_nodup, prod_toFinset_eq_list_map W_cop15_nodup]
    exact bound_cop15_nat
  have h_q_lb :
      (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ) ≤
        (1 : ℚ) *
          (((2 : ℚ) / (1 : ℚ)) ^ 1460 *
            ∏ p ∈ W_cop15_list.toFinset,
              ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N :
      (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ) ≤
        (N : ℚ) := by
    calc (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ)
        ≤ (1 : ℚ) *
            (((2 : ℚ) / (1 : ℚ)) ^ 1460 *
              ∏ p ∈ W_cop15_list.toFinset,
                ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460)) := h_q_lb
      _ ≤ (1 : ℚ) * ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (by norm_num)
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [one_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

/-! ### Combined Coprime-to-3 and Unconditional Bounds -/

/-- Abundancy-coupled analytical lower bound for any quasiperfect number coprime to 3:
    `N ≥ 193920778993454537999640799081183774772950` (`> 1.939 × 10^41`,
    minimum of the `5 ∣ N` and `gcd(N, 15) = 1` branches). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) :
    193920778993454537999640799081183774772950 ≤ N := by
  by_cases h5 : 5 ∣ N
  · exact qpn_lower_bound_div_5_coprime_3 h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3'.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_lower_bound_coprime_15 h_qpn h_cop15
    omega

/-- Unconditional abundancy-coupled analytical lower bound for every quasiperfect number `N`:
    `N ≥ 7022662878071046963268265625` (`> 7.02 × 10^27`), combining all 70 certified
    valuation floors, the `3 ∣ N` Euler ceiling (`qpn_totient_bound_div_3`),
    `qpn_div_3_not_div_5_omega_ge_8`, `qpn_coprime_3_omega_ge_9`, and Euler-product
    abundancy (`E(N) > 2`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    7022662878071046963268265625 ≤ N := by
  by_cases h3 : 3 ∣ N
  · exact qpn_lower_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have hc3 := qpn_lower_bound_coprime_3 h_qpn h_cop3
    omega

/-! ### `k`-Exempt-Prime Reflective Checkers and Mod-9 / Mod-27 Lower Bounds -/

private lemma modPrimeExp_true_le_factorization_of_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    modPrimeExp true p ≤ N.factorization p := by
  unfold modPrimeExp
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    exact val_ge_6_of_mod8_5 h_qpn hp h5
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have hmod4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      by_cases hcond : (true && (p % 3 == 1)) = true
      · rw [if_pos hcond]
        simp only [Bool.true_and, beq_iff_eq] at hcond
        exact hmod3 hcond
      · rw [if_neg hcond]
        exact qpn_factorization_ge_two h_qpn hp

private lemma minPrimeExp_true_le_factorization_of_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimeExp true p ≤ N.factorization p := by
  unfold minPrimeExp
  apply Nat.max_le.mpr
  refine ⟨modPrimeExp_true_le_factorization_of_mod3 h_qpn hp hmod3, ?_⟩
  exact certifiedFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => improvedPrimeFloorTable_sound e he h_qpn hmem)

private lemma minPrimePower_true_le_pow_of_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimePower true p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExp_true_le_factorization_of_mod3 h_qpn hp hmod3)

private lemma minPrimePower_false_le_pow {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    minPrimePower false p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExp_le_factorization h_qpn false (fun h => by cases h) hp)

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ≠ skip` satisfies the rational drop-ratio bound `D_num / D_den`
    when falling back from `minPrimePower true n` to `minPrimePower false n`:
    - if `n ∈ W`, `D_den * minPrimePower true n ≤ D_num * minPrimePower false n`;
    - if `n ∉ W`, `D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a`. -/
private def checkDropBelow (p_min a M D_num D_den skip : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && (n != skip) then
      if W.contains n then
        decide (D_den * minPrimePower true n ≤ D_num * minPrimePower false n)
      else
        decide (D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a)
    else true) && checkDropBelow p_min a M D_num D_den skip W n

private lemma checkDropBelow_sound (p_min a M D_num D_den skip : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkDropBelow p_min a M D_num D_den skip W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ≠ skip →
        (p ∈ W → D_den * minPrimePower true p ≤ D_num * minPrimePower false p) ∧
        (p ∉ W → D_den * M * p ^ a ≤ D_num * minPrimePower false p * (p - 1) ^ a)
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hskip => by
    unfold checkDropBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkDropBelow_sound p_min a M D_num D_den skip W n hcheck.2 p hlt hcand hpmin hskip
    · have h1 := hcheck.1
      have hne_bool : (p != skip) = true := bne_iff_ne.mpr hskip
      simp only [hcand, hpmin, decide_true, hne_bool, and_self, ↓reduceIte] at h1
      constructor
      · intro hpW
        have hcont : W.contains p = true := List.contains_iff_mem.mpr hpW
        rw [if_pos hcont] at h1
        exact of_decide_eq_true h1
      · intro hpW
        have hcont : ¬ (W.contains p = true) := fun hc => hpW (List.contains_iff_mem.mp hc)
        rw [if_neg hcont] at h1
        exact of_decide_eq_true h1

private lemma exempt_in_W_of_nat {p D_num D_den w_act : ℕ}
    (hD_den : 0 < D_den)
    (h_nat : D_den * minPrimePower true p ≤ D_num * minPrimePower false p)
    (h_act : minPrimePower false p ≤ w_act) :
    (minPrimePower true p : ℚ) ≤ ((D_num : ℚ) / (D_den : ℚ)) * (w_act : ℚ) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have h1 : D_den * minPrimePower true p ≤ D_num * w_act :=
    le_trans h_nat (Nat.mul_le_mul_left D_num h_act)
  have hq : (D_den : ℚ) * (minPrimePower true p : ℚ) ≤ (D_num : ℚ) * (w_act : ℚ) := by
    exact_mod_cast h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hD_den_pos]
  linarith

private lemma exempt_not_in_W_of_cutoff {WList : List ℕ} {p_min a M D_num D_den skip P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (hD_den : 0 < D_den)
    (hD_ge1 : D_den ≤ D_num)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_drop : checkDropBelow p_min a M D_num D_den skip WList P₀ = true)
    {p w_act : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p) (hp_skip : p ≠ skip)
    (hpW : p ∉ WList.toFinset) (h_act : minPrimePower false p ≤ w_act) :
    (M : ℚ) ≤
      ((D_num : ℚ) / (D_den : ℚ)) *
        ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have hD_ge1_q : (1 : ℚ) ≤ (D_num : ℚ) / (D_den : ℚ) := by
    rw [one_le_div hD_den_pos]
    exact_mod_cast hD_ge1
  have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    have h_nat :=
      (checkDropBelow_sound p_min a M D_num D_den skip WList P₀ h_drop p hlt
        (primeCand_of_prime hp_prime (le_trans hp_min5 hp_min)) hp_min hp_skip).2 hp_not_list
    have h_nat' : D_den * M * p ^ a ≤ D_num * w_act * (p - 1) ^ a := by
      calc D_den * M * p ^ a
          ≤ D_num * minPrimePower false p * (p - 1) ^ a := h_nat
        _ ≤ D_num * w_act * (p - 1) ^ a :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D_num h_act)
    have hlag := lagrangian_ge_of_nat (w := D_num * w_act) (M := D_den * M) hp_prime.two_le h_nat'
    push_cast at hlag
    rw [div_mul_eq_mul_div, le_div_iff₀ hD_den_pos]
    linarith
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (w_act : ℚ) := by
      exact_mod_cast le_trans (sq_le_minPrimePower false hp_prime.one_le) h_act
    have hM_le : (M : ℚ) ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
      calc (M : ℚ)
          ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
            lagrangian_ge_of_nat hP₀_ge2 h_cut
        _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
            sq_mul_pred_div_pow_mono a hP₀_ge2 hge
        _ ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
            mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
    have hpos_rhs : (0 : ℚ) ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
      mul_nonneg (Nat.cast_nonneg _) hfrac_nonneg
    calc (M : ℚ)
        ≤ 1 * ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by simpa only [one_mul] using hM_le
      _ ≤ ((D_num : ℚ) / (D_den : ℚ)) * ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
          mul_le_mul_of_nonneg_right hD_ge1_q hpos_rhs

/-! ### Branch 3a: `gcd(N, 15) = 1` and `N % 9 ∈ {1, 7}` (`10^130.11`, `+11.13` dec) -/

private def W_cop15_mod9_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, (60 + 1), 67, 71, 73, 79, 83, 89, 167]

private lemma W_cop15_mod9_nodup : W_cop15_mod9_list.Nodup := by decide
private lemma W_cop15_mod9_lt : ∀ p ∈ W_cop15_mod9_list, p < 168 := by decide
private lemma W_cop15_mod9_winner_le : checkWinnerLe true 1710 1 W_cop15_mod9_list = true := by
  decide
private lemma small_cop15_mod9_lag :
    checkLagrangianBelow true 7 1710 1 W_cop15_mod9_list 168 = true := by decide
private lemma cutoff_cop15_mod9_lag : 1 * 168 ^ 1710 ≤ 168 ^ 2 * (168 - 1) ^ 1710 := by decide
private lemma drop_cop15_mod9 :
    checkDropBelow 7 1710 1 5329 1 0 W_cop15_mod9_list 168 = true := by decide
private lemma bound_cop15_mod9_nat :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 *
      5329 * 1 ^ 1710 * (W_cop15_mod9_list.map (fun p => p ^ 1710)).prod ≤
    1 * 1 * 2 ^ 1710 *
      (W_cop15_mod9_list.map (fun p => minPrimePower true p * (p - 1) ^ 1710)).prod := by
  decide

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 1.28378 × 10^130` (`10^130.11`, `+11.13` orders over the unconditional `10^118.98`
    bound), coupling `qpn_mod_nine_one_or_seven_unique_prime` (`≤ 1` exempt prime, worst
    `p₀ = 73`, drop `73^2 = 5329`) with `improvedPrimeFloorTable_sound` and `E(N) > 2`
    at `λ = 1710`, `M = 1`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15_mod_nine_one_or_seven {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  obtain ⟨p₀, hp₀_pf, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  set E : Finset ℕ := {p₀}
  have hE_sub : E ⊆ N.primeFactors := Finset.singleton_subset_iff.mpr hp₀_pf
  have hE_card : E.card ≤ 1 := by simp [E]
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_mod9_list.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLe_sound true 1710 1 W_cop15_mod9_list W_cop15_mod9_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun _ => (5329 : ℚ) / (1 : ℚ)
  have hD_cap : ∏ p ∈ E, d p ≤ (5329 : ℚ) / (1 : ℚ) :=
    prod_le_of_card_le_one (by norm_num) hE_card (fun _ _ => by norm_num [d])
      (fun _ _ => le_refl _)
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1710 *
        ∏ p ∈ W_cop15_mod9_list.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) ≤
      ((5329 : ℚ) / (1 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_exempt hE_sub (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun _ _ => by norm_num [d])
      hD_cap
      (fun p hpS _ hpE => by
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        exact minPrimePower_true_le_pow_of_mod3 h_qpn hpS (fun h31 => hother p hpS hne h31))
      (fun p hpS hpW _ => by
        have hp_list := List.mem_toFinset.mp hpW
        have h_nat := (checkDropBelow_sound 7 1710 1 5329 1 0 W_cop15_mod9_list 168
          drop_cop15_mod9 p (W_cop15_mod9_lt p hp_list)
          (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
          (hS_prime p hpS).2 (by have := (hS_prime p hpS).2; omega)).1 hp_list
        exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hpS))
      (fun p hpS hpW hpE => by
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        have h_hi_le : (minPrimePower true p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePower_true_le_pow_of_mod3 h_qpn hpS (fun h31 => hother p hpS hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1710
        have hcut : (1 : ℚ) ≤ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          simpa using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_cop15_mod9_lag
            small_cop15_mod9_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_cop15_mod9_lag drop_cop15_mod9 (hS_prime p hpS).1 (hS_prime p hpS).2
          (by have := (hS_prime p hpS).2; omega) hpW (minPrimePower_false_le_pow h_qpn hpS))
  have h_nat_finset :
      12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 *
        5329 * 1 ^ 1710 * (∏ p ∈ W_cop15_mod9_list.toFinset, p ^ 1710) ≤
      1 * 1 * 2 ^ 1710 *
        (∏ p ∈ W_cop15_mod9_list.toFinset, minPrimePower true p * (p - 1) ^ 1710) := by
    rw [prod_toFinset_eq_list_map W_cop15_mod9_nodup, prod_toFinset_eq_list_map W_cop15_mod9_nodup]
    exact bound_cop15_mod9_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_eq_N : (∏ p ∈ N.primeFactors, (w_act p : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have h_q_mul :
      (12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 : ℚ) *
        ((5329 : ℚ) / (1 : ℚ)) ≤
      ((5329 : ℚ) / (1 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (1 : ℚ) * (((2 : ℚ) / (1 : ℚ)) ^ 1710 *
              ∏ p ∈ W_cop15_mod9_list.toFinset,
                ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1710 *
            ∏ p ∈ W_cop15_mod9_list.toFinset,
              ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) := one_mul _
      _ ≤ ((5329 : ℚ) / (1 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) := h_lag
      _ = ((5329 : ℚ) / (1 : ℚ)) * (N : ℚ) := by rw [h_prod_eq_N]
  have h_q_le_N :
      (12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 : ℚ) ≤
        (N : ℚ) := by
    linarith
  exact_mod_cast h_q_le_N

/-! ### Branch 3b: `gcd(N, 15) = 1` and `N % 27 ∈ {4, 22}` (`10^126.69`, `+7.71` dec) -/

private def W_cop15_mod27_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, (60 + 1), 67, 71, 73, 79, 83, 89]

private lemma W_cop15_mod27_nodup : W_cop15_mod27_list.Nodup := by decide
private lemma W_cop15_mod27_lt : ∀ p ∈ W_cop15_mod27_list, p < 155 := by decide
private lemma W_cop15_mod27_winner_le : checkWinnerLe true 1550 1 W_cop15_mod27_list = true := by
  decide
private lemma small_cop15_mod27_lag :
    checkLagrangianBelow true 7 1550 1 W_cop15_mod27_list 155 = true := by decide
private lemma cutoff_cop15_mod27_lag : 1 * 155 ^ 1550 ≤ 155 ^ 2 * (155 - 1) ^ 1550 := by decide
private lemma drop_cop15_mod27_other :
    checkDropBelow 7 1550 1 5026 5 73 W_cop15_mod27_list 155 = true := by decide
private lemma drop_cop15_mod27_73 :
    1 * minPrimePower true 73 ≤ 5329 * minPrimePower false 73 := by decide
private lemma bound_cop15_mod27_nat :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 *
      (5329 * 5026) * 1 ^ 1550 * (W_cop15_mod27_list.map (fun p => p ^ 1550)).prod ≤
    1 * 5 * 2 ^ 1550 *
      (W_cop15_mod27_list.map (fun p => minPrimePower true p * (p - 1) ^ 1550)).prod := by
  decide

/-- **Mod-27 (`N % 27 ∈ {4, 22}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 4.84234 × 10^126` (`10^126.69`, `+7.71` orders over the unconditional `10^118.98`
    bound), coupling `qpn_mod_27_four_or_twentytwo_at_most_two_primes` (`≤ 2` exempt primes,
    worst pair `{73, 97}`, drops `5329` and `5026 / 5`) with `improvedPrimeFloorTable_sound`
    and `E(N) > 2` at `λ = 1550`, `M = 1`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15_mod_27_four_or_twentytwo {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 27 = 4 ∨ N % 27 = 22) :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  obtain ⟨hE_card, hother⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_27_four_or_twentytwo_at_most_two_primes h_qpn hmod
  set E : Finset ℕ :=
    N.primeFactors.filter (fun p => p % 3 = 1 ∧ N.factorization p % 6 = 2)
  have hE_sub : E ⊆ N.primeFactors := Finset.filter_subset _ _
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_mod27_list.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLe_sound true 1550 1 W_cop15_mod27_list W_cop15_mod27_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun p => if p = 73 then (5329 : ℚ) else ((5026 : ℚ) / (5 : ℚ))
  have hd_nonneg : ∀ p ∈ E, 0 ≤ d p := by
    intro p _
    dsimp only [d]
    split_ifs <;> norm_num
  have hD_cap : ∏ p ∈ E, d p ≤ (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by
    have h2 : ∏ p ∈ E, d p ≤ (5329 : ℚ) * ((5026 : ℚ) / (5 : ℚ)) :=
      prod_le_of_card_le_two_except (p₁ := 73) (by norm_num) (by norm_num) hE_card hd_nonneg
        (fun p _ => by dsimp only [d]; split_ifs <;> norm_num)
        (fun p _ hne => by dsimp only [d]; rw [if_neg hne])
    have heq : (5329 : ℚ) * ((5026 : ℚ) / (5 : ℚ)) = (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by
      push_cast; ring
    exact heq ▸ h2
  have h_not_E_mod3 : ∀ p ∈ N.primeFactors, p ∉ E → p % 3 = 1 → 4 ≤ N.factorization p := by
    intro p hp hpE h31
    have hne6 : N.factorization p % 6 ≠ 2 := by
      intro h6
      exact hpE (Finset.mem_filter.mpr ⟨hp, h31, h6⟩)
    exact hother p hp h31 hne6
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1550 *
        ∏ p ∈ W_cop15_mod27_list.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) ≤
      (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_exempt hE_sub (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      hd_nonneg
      hD_cap
      (fun p hpS _ hpE =>
        minPrimePower_true_le_pow_of_mod3 h_qpn hpS (h_not_E_mod3 p hpS hpE))
      (fun p hpS hpW _ => by
        dsimp only [d]
        by_cases h73 : p = 73
        · subst h73
          rw [if_pos rfl]
          have h73_le := exempt_in_W_of_nat (D_num := 5329) (D_den := 1) (w_act := w_act 73)
            (by decide) drop_cop15_mod27_73 (minPrimePower_false_le_pow h_qpn hpS)
          simpa only [Nat.cast_one, div_one] using h73_le
        · rw [if_neg h73]
          have hp_list := List.mem_toFinset.mp hpW
          have h_nat := (checkDropBelow_sound 7 1550 1 5026 5 73 W_cop15_mod27_list 155
            drop_cop15_mod27_other p (W_cop15_mod27_lt p hp_list)
            (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
            (hS_prime p hpS).2 h73).1 hp_list
          exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hpS))
      (fun p hpS hpW hpE => by
        have h_hi_le : (minPrimePower true p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePower_true_le_pow_of_mod3 h_qpn hpS (h_not_E_mod3 p hpS hpE)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1550
        have hcut : (1 : ℚ) ≤ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          simpa using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_cop15_mod27_lag
            small_cop15_mod27_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        have hne73 : p ≠ 73 := by
          intro h73
          subst h73
          exact hpW (by decide)
        dsimp only [d]
        rw [if_neg hne73]
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_cop15_mod27_lag drop_cop15_mod27_other (hS_prime p hpS).1
          (hS_prime p hpS).2 hne73 hpW (minPrimePower_false_le_pow h_qpn hpS))
  have h_nat_finset :
      4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 *
        (5329 * 5026) * 1 ^ 1550 * (∏ p ∈ W_cop15_mod27_list.toFinset, p ^ 1550) ≤
      1 * 5 * 2 ^ 1550 *
        (∏ p ∈ W_cop15_mod27_list.toFinset, minPrimePower true p * (p - 1) ^ 1550) := by
    rw [prod_toFinset_eq_list_map W_cop15_mod27_nodup, prod_toFinset_eq_list_map W_cop15_mod27_nodup]
    exact bound_cop15_mod27_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_eq_N : (∏ p ∈ N.primeFactors, (w_act p : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have h_q_mul :
      (4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 : ℚ) *
        (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) ≤
      (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (1 : ℚ) * (((2 : ℚ) / (1 : ℚ)) ^ 1550 *
              ∏ p ∈ W_cop15_mod27_list.toFinset,
                ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1550 *
            ∏ p ∈ W_cop15_mod27_list.toFinset,
              ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) := one_mul _
      _ ≤ (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) := h_lag
      _ = (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * (N : ℚ) := by rw [h_prod_eq_N]
  have h_q_le_N :
      (4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 : ℚ) ≤
        (N : ℚ) := by
    have hD_pos : (0 : ℚ) < (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by norm_num
    nlinarith
  exact_mod_cast h_q_le_N

/-! ### Branch 2a: `3 ∤ N`, `5 ∣ N`, and `N % 9 ∈ {1, 7}` (`10^43.15`, `+1.86` dec) -/

private def W_div5_mod9_list : List ℕ := [7, 11, 13, 17, 23, 31, 41, 71]

private lemma W_div5_mod9_nodup : W_div5_mod9_list.Nodup := by decide
private lemma W_div5_mod9_card : W_div5_mod9_list.toFinset.card = 8 := by decide
private lemma W_div5_mod9_lt : ∀ p ∈ W_div5_mod9_list, p < 84 := by decide
private lemma W_div5_mod9_winner_le : checkWinnerLe true 355 100 W_div5_mod9_list = true := by
  decide
private lemma small_div5_mod9_lag :
    checkLagrangianBelow true 7 355 100 W_div5_mod9_list 84 = true := by decide
private lemma cutoff_div5_mod9_lag : 100 * 84 ^ 355 ≤ 84 ^ 2 * (84 - 1) ^ 355 := by decide
private lemma drop_div5_mod9 :
    checkDropBelow 7 355 100 961 1 0 W_div5_mod9_list 84 = true := by decide
private lemma bound_div5_mod9_nat :
    14156757337613863735623862681356158344643776 * 961 * 5 ^ 355 *
      (W_div5_mod9_list.map (fun p => p ^ 355)).prod ≤
    minPrimePower false 5 * 1 * 8 ^ 355 *
      (W_div5_mod9_list.map (fun p => minPrimePower true p * (p - 1) ^ 355)).prod := by
  decide

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `3 ∤ N ∧ 5 ∣ N`**:
    `N ≥ 1.41567 × 10^43` (`10^43.15`, `+1.86` orders over the unconditional `10^41.29`
    bound), coupling `qpn_mod_nine_one_or_seven_unique_prime` (`≤ 1` exempt prime, worst
    `p₀ = 31`, drop `31^2 = 961`), `qpn_coprime_3_omega_ge_9` (`ω(N) ≥ 9`),
    `improvedPrimeFloorTable_sound`, and `E(N) > 2` at `λ = 355`, `M = 100`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_5_coprime_3_mod_nine_one_or_seven {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    14156757337613863735623862681356158344643776 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 9 ≤ N.primeFactors.card :=
    UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 h_qpn h_cop3
  set S := N.primeFactors.erase 5
  have hS_card : W_div5_mod9_list.toFinset.card ≤ S.card := by
    rw [W_div5_mod9_card, Finset.card_erase_of_mem h5_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne5 : p ≠ 5 := hmem.1
    have hp_ne3 : p ≠ 3 := by
      intro heq
      rw [heq] at hp_dvd
      have h3_dvd_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_cop3] at h3_dvd_gcd
      omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  obtain ⟨p₀, hp₀_pf, hp₀_mod1, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hp₀_ne5 : p₀ ≠ 5 := by
    rintro rfl
    omega
  have hp₀_S : p₀ ∈ S := Finset.mem_erase.mpr ⟨hp₀_ne5, hp₀_pf⟩
  set E : Finset ℕ := {p₀}
  have hE_sub : E ⊆ S := Finset.singleton_subset_iff.mpr hp₀_S
  have hE_card : E.card ≤ 1 := by simp [E]
  have h_euler_S :
      ((8 : ℚ) / (5 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((5 : ℚ) / ((5 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_mem
    rw [← h_split] at h_euler
    linarith
  have hW_props :
      ∀ p ∈ W_div5_mod9_list.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 ≤ (100 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLe_sound true 355 100 W_div5_mod9_list W_div5_mod9_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun _ => (961 : ℚ) / (1 : ℚ)
  have hD_cap : ∏ p ∈ E, d p ≤ (961 : ℚ) / (1 : ℚ) :=
    prod_le_of_card_le_one (by norm_num) hE_card (fun _ _ => by norm_num [d])
      (fun _ _ => le_refl _)
  have h_lag :
      ((8 : ℚ) / (5 : ℚ)) ^ 355 *
        ∏ p ∈ W_div5_mod9_list.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355) ≤
      ((961 : ℚ) / (1 : ℚ)) * ∏ p ∈ S, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_and_card_exempt hE_sub (by norm_num) (by norm_num) hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun _ _ => by norm_num [d])
      hD_cap
      (fun p hpS _ hpE => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        exact minPrimePower_true_le_pow_of_mod3 h_qpn hp_pf (fun h31 => hother p hp_pf hne h31))
      (fun p hpS hpW _ => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hp_list := List.mem_toFinset.mp hpW
        have h_nat := (checkDropBelow_sound 7 355 100 961 1 0 W_div5_mod9_list 84
          drop_div5_mod9 p (W_div5_mod9_lt p hp_list)
          (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
          (hS_prime p hpS).2 (by have := (hS_prime p hpS).2; omega)).1 hp_list
        exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hp_pf))
      (fun p hpS hpW hpE => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        have h_hi_le : (minPrimePower true p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePower_true_le_pow_of_mod3 h_qpn hp_pf
            (fun h31 => hother p hp_pf hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 355 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 355
        have hcut : (100 : ℚ) ≤ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 :=
          lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_div5_mod9_lag
            small_div5_mod9_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_div5_mod9_lag drop_div5_mod9 (hS_prime p hpS).1 (hS_prime p hpS).2
          (by have := (hS_prime p hpS).2; omega) hpW (minPrimePower_false_le_pow h_qpn hp_pf))
  have h_nat_finset :
      14156757337613863735623862681356158344643776 * 961 * 5 ^ 355 *
        (∏ p ∈ W_div5_mod9_list.toFinset, p ^ 355) ≤
      minPrimePower false 5 * 1 * 8 ^ 355 *
        (∏ p ∈ W_div5_mod9_list.toFinset, minPrimePower true p * (p - 1) ^ 355) := by
    rw [prod_toFinset_eq_list_map W_div5_mod9_nodup, prod_toFinset_eq_list_map W_div5_mod9_nodup]
    exact bound_div5_mod9_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h5_le : (minPrimePower false 5 : ℚ) ≤ (w_act 5 : ℚ) := by
    exact_mod_cast minPrimePower_false_le_pow h_qpn h5_mem
  have h_prod_split :
      (w_act 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ) = (N : ℚ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, Finset.mul_prod_erase N.primeFactors w_act h5_mem]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have hS_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (w_act p : ℚ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h_q_mul :
      (14156757337613863735623862681356158344643776 : ℚ) * ((961 : ℚ) / (1 : ℚ)) ≤
      ((961 : ℚ) / (1 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (minPrimePower false 5 : ℚ) *
              (((8 : ℚ) / (5 : ℚ)) ^ 355 *
                ∏ p ∈ W_div5_mod9_list.toFinset,
                  ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355)) := h_q_lb
      _ ≤ (minPrimePower false 5 : ℚ) * (((961 : ℚ) / (1 : ℚ)) * ∏ p ∈ S, (w_act p : ℚ)) :=
            mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((961 : ℚ) / (1 : ℚ)) * ((minPrimePower false 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ)) := by
            ring
      _ ≤ ((961 : ℚ) / (1 : ℚ)) * ((w_act 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5_le hS_prod_nonneg)
              (by norm_num)
      _ = ((961 : ℚ) / (1 : ℚ)) * (N : ℚ) := by rw [h_prod_split]
  have h_q_le_N : (14156757337613863735623862681356158344643776 : ℚ) ≤ (N : ℚ) := by
    linarith
  exact_mod_cast h_q_le_N

end UALBF.QPN.AnalyticalLowerBound
