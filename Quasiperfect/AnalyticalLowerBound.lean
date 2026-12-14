import Quasiperfect.Basic
import NumberTheory.ProductMinimization
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.ValuationOrderCert
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.AbundancyBound
import Quasiperfect.Coprime3Omega9Cert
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
- `qpn_lower_bound_div_3`: `3 ∣ N → 58946696576293112015625 ≤ N` (`> 5.89 × 10^22`)
- `qpn_lower_bound_div_5_coprime_3`:
  `N.gcd 3 = 1 → 5 ∣ N → 193920778993454537999640799081183774772950 ≤ N` (`> 1.93 × 10^41`)
- `qpn_lower_bound_coprime_15`:
  `N.gcd 15 = 1 → 94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N`
  (`> 9.44 × 10^118`)
- `qpn_lower_bound_coprime_3`:
  `N.gcd 3 = 1 → 193920778993454537999640799081183774772950 ≤ N` (`> 1.93 × 10^41`)
- `qpn_lower_bound_unconditional`: `58946696576293112015625 ≤ N` (`> 5.89 × 10^22`)

### Pure Odd-Square Baseline Bounds (defined in `UALBF/QPN/BaselineLowerBound.lean`)
- `qpn_lower_bound_unconditional_sq`: `23520996524025 ≤ N` (`3^2 * ... * 19^2`)
- `qpn_lower_bound_coprime_15_sq`: `N.gcd 15 = 1 → 15285071557677427358507559514565648611799881 ≤ N`
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048

open UALBF
open UALBF.Pure.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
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

/-! ### Branch 1: `3 ∣ N` (`ω(N) ≥ 7`, `N ≥ 58946696576293112015625`) -/

/-- Six smallest-weighted prime factors other than 3 when `3 ∣ N` under the modular rules
    and all 70 certified floors in `improvedPrimeFloorTable`:
    `17^2, 41^2, 7^4, 71^2, 89^2, 5^6` (maximum weight `5^6 = 15625`).
    Together with `3`, this set already satisfies `E({3, 5, 7, 17, 41, 71, 89}) ≈ 2.4438 > 2`. -/
private def W_div3_list : List ℕ := [5, 7, 17, 41, 71, 89]

private lemma W_div3_card : W_div3_list.toFinset.card = 6 := by decide
private lemma W_div3_le : ∀ p ∈ W_div3_list.toFinset, minPrimePower true p ≤ 15625 := by decide
private lemma small_div3_ge : checkSmallBelow true 5 15625 W_div3_list 131 = true := by decide
private lemma prod_W_div3 :
    minPrimePower true 3 * ∏ p ∈ W_div3_list.toFinset, minPrimePower true p =
      58946696576293112015625 := by
  decide

/-- The Branch 1 extremal winner set `{3, 5, 7, 17, 41, 71, 89}` satisfies strict
    Euler-product abundancy `E(S) > 2` (`4404343 / 1802240 ≈ 2.4438 > 2`). -/
theorem W_div3_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ (3 :: W_div3_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat (by decide) (by decide) (by decide)

/-- Analytical lower bound for quasiperfect numbers divisible by 3:
    `N ≥ 3^4 * 5^6 * 7^4 * 17^2 * 41^2 * 71^2 * 89^2 = 58946696576293112015625`
    (`> 5.89 × 10^22`), enforcing all 70 certified floors in `improvedPrimeFloorTable`
    with an abundancy-feasible winner set (`E > 2`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    58946696576293112015625 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  set S := N.primeFactors.erase 3
  have hS_card : W_div3_list.toFinset.card ≤ S.card := by
    rw [W_div3_card, Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne3 : p ≠ 3 := hmem.1
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_sub :
      ∏ p ∈ W_div3_list.toFinset, minPrimePower true p ≤ ∏ p ∈ S, minPrimePower true p :=
    prod_minPrimePower_ge_of_cutoff (P₀ := 131) (by decide) (by decide) (by decide) hS_card
      hS_prime W_div3_le small_div3_ge
  have h_prod_split :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  calc 58946696576293112015625
      = minPrimePower true 3 * ∏ p ∈ W_div3_list.toFinset, minPrimePower true p :=
          prod_W_div3.symm
    _ ≤ minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_split
    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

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
    `N ≥ 58946696576293112015625` (`> 5.89 × 10^22`), combining all 70 certified
    valuation floors, `qpn_coprime_3_omega_ge_9`, and Euler-product abundancy (`E(N) > 2`)
    with zero computational search certificates. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    58946696576293112015625 ≤ N := by
  by_cases h3 : 3 ∣ N
  · exact qpn_lower_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have hc3 := qpn_lower_bound_coprime_3 h_qpn h_cop3
    omega

end UALBF.QPN.AnalyticalLowerBound
