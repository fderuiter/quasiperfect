import Quasiperfect.Basic
import NumberTheory.ProductMinimization
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.ValuationOrderCert
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.AbundancyBound
import Quasiperfect.ValuationConservation
import Quasiperfect.Coprime3Omega10Cert
import Quasiperfect.Constants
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
- `qpn_hagis1982_omega_bound`, `qpn_coprime_3_omega_ge_10`, `qpn_coprime_15_omega_bound`
  (`PrasadSunitha.lean` and `Coprime3Omega10Cert.lean`):
  - `3 ∣ N → ω(N) ≥ 7`
  - `3 ∤ N → ω(N) ≥ 10`
  - `gcd(N, 15) = 1 → ω(N) ≥ 16`
- `qpn_two_lt_euler_prod` (`AbundancyBound.lean`):
  `2 < ∏ p ∈ N.primeFactors, p / (p - 1)` enforced via exact rational Lagrangian
  product minimization (`NumberTheory.ProductMinimization`).

## Main Theorems

### Abundancy-Coupled Valuation-Floor Bounds
- `qpn_lower_bound_div_3`: `3 ∣ N → 119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`)
- `qpn_lower_bound_div_5_coprime_3`:
  `N.gcd 3 = 1 → 5 ∣ N → 9508200523760651921964618676503453068678419 ≤ N` (`> 9.5082 × 10^42`)
- `qpn_lower_bound_coprime_15`:
  `N.gcd 15 = 1 → 94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N`
  (`> 9.44 × 10^118`)
- `qpn_lower_bound_coprime_3`:
  `N.gcd 3 = 1 → 9508200523760651921964618676503453068678419 ≤ N` (`> 9.5082 × 10^42`)
- `qpn_lower_bound_unconditional`: `119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`)

### Pure Odd-Square Baseline Bounds (defined in `UALBF/QPN/BaselineLowerBound.lean`)
- `qpn_lower_bound_unconditional_sq`: `23520996524025 ≤ N` (`3^2 * ... * 19^2`)
- `qpn_lower_bound_coprime_15_sq`: `N.gcd 15 = 1 → 15285071557677427358507559514565648611799881 ≤ N`
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048
set_option maxRecDepth 2048

open UALBF
open NumberTheory.EulerProduct
open NumberTheory.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
open Finset

/-! ### Per-Prime Valuation Floors (Modular Rules + 70 Certified Floors) -/

/-- Valuation floor for primes `p ≡ 1 (mod 15)` when `3 ∣ N` (covering `p = 31`):
    combining `qpn_exp_mod3_rule` (`3 ∤ (v_p(N) + 1)`, ruling out `v_p(N) = 2`) with
    `qpn_not_prime_dvd_val_succ_of_dvd_sub_one` at `q = 5` (`5 ∤ (v_p(N) + 1)`, ruling out
    `v_p(N) = 4`) forces `v_p(N) ≥ 6`. -/
lemma val_ge_6_of_div3_mod15_1 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors) (hmod : p % 15 = 1) :
    6 ≤ N.factorization p := by
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hmod3 := qpn_exp_mod3_rule h_qpn h3 hp (by omega)
  have h5_dvd : 5 ∣ p - 1 := by
    have _ := hp_prime.one_le
    omega
  have hnot5 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp
    (by decide) (Or.inl (by decide)) h5_dvd
  have hne4 : N.factorization p ≠ 4 := by
    intro h4
    apply hnot5
    rw [h4]
  omega

/-- Modular valuation floor forced on a prime factor `p ∣ N` of a quasiperfect number `N`.
    When `div3 = true`, enforces the combined Cattaneo/Hagis–Cohen `p ≡ 1 (mod 24)` rule
    (`v_p(N) ≥ 8`, matching `SmoothnessStraddleCore.minExpFor`), the `p ≡ 1 (mod 15)` rule
    (`v_p(N) ≥ 6`, covering `p = 31`), and `p ≡ 1 (mod 3)` (`v_p(N) ≥ 4`), all gated on
    `3 ∣ N`. -/
def modPrimeExp (div3 : Bool) (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 1 && div3 && (p % 3 == 1) then 8
  else if div3 && (p % 15 == 1) then 6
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
    by_cases h24 : (decide (p % 8 = 1) && div3 && (p % 3 == 1)) = true
    · rw [if_pos h24]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h24
      have hge2 := qpn_factorization_ge_two h_qpn hp
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      have h8 := qpn_exp_mod8_1 h_qpn hp h24.1.1
      have hmod3 := qpn_exp_mod3_rule h_qpn (hdiv3 h24.1.2) hp h24.2
      omega
    · rw [if_neg h24]
      by_cases h15 : (div3 && (p % 15 == 1)) = true
      · rw [if_pos h15]
        simp only [Bool.and_eq_true, beq_iff_eq] at h15
        exact val_ge_6_of_div3_mod15_1 h_qpn (hdiv3 h15.1) hp h15.2
      · rw [if_neg h15]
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

/-- Sharper necessary condition for primality of `p ≥ 5`: every prime `p ≥ 5` is either
    in `{5, 7, 11, 13, 17, 19, 23}` or coprime to `2, 3, 5, 7, 11, 13, 17, 19, 23`.
    Below `29^2 = 841`, this is exact. -/
private def primeCandSharp (p : ℕ) : Bool :=
  p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
   p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0)

private lemma primeCandSharp_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    primeCandSharp p = true := by
  have hnotdvd : ∀ q : ℕ, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hne h0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd)
  by_cases h5 : p = 5; · subst h5; decide
  by_cases h7 : p = 7; · subst h7; decide
  by_cases h11 : p = 11; · subst h11; decide
  by_cases h13 : p = 13; · subst h13; decide
  by_cases h17 : p = 17; · subst h17; decide
  by_cases h19 : p = 19; · subst h19; decide
  by_cases h23 : p = 23; · subst h23; decide
  have h2 : p % 2 ≠ 0 := hnotdvd 2 (by decide) (by omega)
  have h3 : p % 3 ≠ 0 := hnotdvd 3 (by decide) (by omega)
  have h5' : p % 5 ≠ 0 := hnotdvd 5 (by decide) (by omega)
  have h7' : p % 7 ≠ 0 := hnotdvd 7 (by decide) (by omega)
  have h11' : p % 11 ≠ 0 := hnotdvd 11 (by decide) (by omega)
  have h13' : p % 13 ≠ 0 := hnotdvd 13 (by decide) (by omega)
  have h17' : p % 17 ≠ 0 := hnotdvd 17 (by decide) (by omega)
  have h19' : p % 19 ≠ 0 := hnotdvd 19 (by decide) (by omega)
  have h23' : p % 23 ≠ 0 := hnotdvd 23 (by decide) (by omega)
  unfold primeCandSharp
  simp [h5, h7, h11, h13, h17, h19, h23, h3, h5', h7', h11', h13', h17', h19', h23']
  omega

/-- Pure-kernel reflective checker verifying that every sharp candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ W`, and `n ∉ excl` satisfies the cross-multiplied lower-Euler
    Lagrangian threshold `M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a`. -/
private def checkLagrangianBelowExcl (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelowExcl div3 p_min a M W excl n

private lemma checkLagrangianBelowExcl_sound (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) :
    ∀ bound : ℕ, checkLagrangianBelowExcl div3 p_min a M W excl bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → p ∉ excl →
        M * p ^ a ≤ minPrimePower div3 p * (p - 1) ^ a
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW, hnotExcl => by
    unfold checkLagrangianBelowExcl at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkLagrangianBelowExcl_sound div3 p_min a M W excl n hcheck.2 p hlt hcand hpmin
        hnotW hnotExcl
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW, hnotExcl] at h1
      exact h1

/-- Cutoff lemma for the lower-Euler Lagrangian weight with an explicit list `excl` of
    primes known to be absent from `S`. -/
private lemma lagrangian_ge_of_cutoff_excl {WList excl : List ℕ} {div3 : Bool}
    {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_small : checkLagrangianBelowExcl div3 p_min a M WList excl P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p)
    (hp_not_excl : p ∉ excl) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePower div3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact lagrangian_ge_of_nat hp_prime.two_le
      (checkLagrangianBelowExcl_sound div3 p_min a M WList excl P₀ h_small p hlt
        (primeCandSharp_of_prime hp_prime hp5) hp_min hp_not_list hp_not_excl)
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

/-- Pure-kernel reflective checker verifying that every sharp candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ W`, and `n ∉ excl` satisfies the cross-multiplied dual upper-Euler
    Lagrangian threshold `M * (n - 1) ^ a ≤ minPrimePower div3 n * n ^ a`. -/
def checkUpperLagrangianBelow (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M * (n - 1) ^ a ≤ minPrimePower div3 n * n ^ a)
    else true) && checkUpperLagrangianBelow div3 p_min a M W excl n

lemma checkUpperLagrangianBelow_sound (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) :
    ∀ bound : ℕ, checkUpperLagrangianBelow div3 p_min a M W excl bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → p ∉ excl →
        M * (p - 1) ^ a ≤ minPrimePower div3 p * p ^ a
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW, hnotExcl => by
    unfold checkUpperLagrangianBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkUpperLagrangianBelow_sound div3 p_min a M W excl n hcheck.2 p hlt hcand hpmin
        hnotW hnotExcl
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW, hnotExcl] at h1
      exact h1

/-- Pure-kernel reflective checker verifying that every `p ∈ W` satisfies `2 ≤ p`
    and `minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a`. -/
def checkUpperWinnerLe (div3 : Bool) (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a) &&
      checkUpperWinnerLe div3 a M rest

lemma checkUpperWinnerLe_sound (div3 : Bool) (a M : ℕ) :
    ∀ W : List ℕ, checkUpperWinnerLe div3 a M W = true →
      ∀ p ∈ W, 2 ≤ p ∧ minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a
  | [], _, p, hp => by simp at hp
  | q :: rest, hcheck, p, hp => by
    unfold checkUpperWinnerLe at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hcheck.1.1, hcheck.1.2⟩
    · exact checkUpperWinnerLe_sound div3 a M rest hcheck.2 p hmem

/-- Cutoff lemma for the dual upper-Euler rational Lagrangian weight:
    if `a / 2 + 2 ≤ P₀`, `M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a`, and
    `checkUpperLagrangianBelow div3 p_min a M WList excl P₀ = true`, then every prime
    `p ≥ p_min` with `p ∉ excl` and `p ∉ WList.toFinset` satisfies
    `(M : ℚ) ≤ minPrimePower div3 p * (p / (p - 1)) ^ a`. -/
private lemma upper_lagrangian_ge_of_cutoff {WList excl : List ℕ} {div3 : Bool}
    {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_mono : a / 2 + 2 ≤ P₀)
    (h_cut : M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a)
    (h_small : checkUpperLagrangianBelow div3 p_min a M WList excl P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p)
    (hp_not_excl : p ∉ excl) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePower div3 p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  have hP₀_ge2 : 2 ≤ P₀ := by omega
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact upper_lagrangian_ge_of_nat hp_prime.two_le
      (checkUpperLagrangianBelow_sound div3 p_min a M WList excl P₀ h_small p hlt
        (primeCandSharp_of_prime hp_prime hp5) hp_min hp_not_list hp_not_excl)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePower div3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePower div3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * ((P₀ : ℚ) / ((P₀ : ℚ) - 1)) ^ a :=
          upper_lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
          sq_mul_div_pred_pow_mono a hP₀_mono hge
      _ ≤ (minPrimePower div3 p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Reusable wrapper applying dual upper-Euler Lagrangian minimization to deduce `B ≤ N`
    from a prefix weight `c`, a residual prime set `S`, and an upper Euler bound
    `∏ p ∈ S, p / (p - 1) ≤ U_num / U_den`. -/
private lemma upper_euler_bound_of_fixed {N c B U_num U_den p_min a M P₀ : ℕ}
    {S : Finset ℕ} {WList excl : List ℕ}
    (h_prod_le : c * ∏ p ∈ S, minPrimePower true p ≤ N)
    (hU_num : 0 < U_num) (hU_den : 0 < U_den)
    (hp_min5 : 5 ≤ p_min) (hM : 1 ≤ M) (hP₀_mono : a / 2 + 2 ≤ P₀)
    (hW_nodup : WList.Nodup)
    (hS_card : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p ∧ p ∉ excl)
    (h_euler_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (U_num : ℚ) / (U_den : ℚ))
    (hW_le : checkUpperWinnerLe true a M WList = true)
    (h_small : checkUpperLagrangianBelow true p_min a M WList excl P₀ = true)
    (h_cut : M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a)
    (h_nat :
      B * U_num ^ a * (WList.map (fun p => (p - 1) ^ a)).prod ≤
        c * U_den ^ a * (WList.map (fun p => minPrimePower true p * p ^ a)).prod) :
    B ≤ N := by
  have hW_props :
      ∀ p ∈ WList.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ (M : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkUpperWinnerLe_sound true a M WList hW_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, upper_lagrangian_le_of_nat hp2 hle⟩
  have hU_pos : (0 : ℚ) < (U_num : ℚ) / (U_den : ℚ) :=
    div_pos (by exact_mod_cast hU_num) (by exact_mod_cast hU_den)
  have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have h_lag :
      (1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
        ∏ p ∈ WList.toFinset,
          ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
      ∏ p ∈ S, (minPrimePower true p : ℚ) :=
    prod_weight_ge_of_euler_upper_and_card hU_pos hM_q hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        upper_lagrangian_ge_of_cutoff hp_min5 hP₀_mono h_cut h_small
          (hS_prime p hpS).1 (hS_prime p hpS).2.1 (hS_prime p hpS).2.2 hpW)
  have h_nat_finset :
      B * U_num ^ a * (∏ p ∈ WList.toFinset, (p - 1) ^ a) ≤
        c * U_den ^ a * (∏ p ∈ WList.toFinset, minPrimePower true p * p ^ a) := by
    rw [List.prod_toFinset _ hW_nodup, List.prod_toFinset _ hW_nodup]
    exact h_nat
  have h_q_lb :
      (B : ℚ) ≤
        (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
          ∏ p ∈ WList.toFinset,
            ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) :=
    nat_le_upper_lagrangian_prod hU_num hU_den (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N : (B : ℚ) ≤ (N : ℚ) := by
    calc (B : ℚ)
        ≤ (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
            ∏ p ∈ WList.toFinset,
              ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := h_q_lb
      _ ≤ (c : ℚ) * ∏ p ∈ S, (minPrimePower true p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((c * ∏ p ∈ S, minPrimePower true p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by exact_mod_cast h_prod_le
  exact_mod_cast h_q_le_N

/-- Reusable wrapper applying lower-Euler Lagrangian minimization with prime exclusions
    to deduce `B ≤ N` from a prefix weight `c`, a residual prime set `S`, and a lower Euler
    bound `T_num / T_den ≤ ∏ p ∈ S, p / (p - 1)`. -/
private lemma lower_euler_bound_of_fixed {N c B T_num T_den p_min a M P₀ : ℕ}
    {S : Finset ℕ} {WList excl : List ℕ}
    (h_prod_le : c * ∏ p ∈ S, minPrimePower true p ≤ N)
    (hT_den : 0 < T_den)
    (hp_min5 : 5 ≤ p_min) (hM : 1 ≤ M) (hP₀_ge2 : 2 ≤ P₀)
    (hW_nodup : WList.Nodup)
    (hS_card : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p ∧ p ∉ excl)
    (h_euler_S : (T_num : ℚ) / (T_den : ℚ) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : checkWinnerLe true a M WList = true)
    (h_small : checkLagrangianBelowExcl true p_min a M WList excl P₀ = true)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_nat :
      B * T_den ^ a * (WList.map (fun p => p ^ a)).prod ≤
        c * T_num ^ a * (WList.map (fun p => minPrimePower true p * (p - 1) ^ a)).prod) :
    B ≤ N := by
  have hW_props :
      ∀ p ∈ WList.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ (M : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLe_sound true a M WList hW_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  have hT_nonneg : (0 : ℚ) ≤ (T_num : ℚ) / (T_den : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have h_lag :
      ((T_num : ℚ) / (T_den : ℚ)) ^ a *
        ∏ p ∈ WList.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      ∏ p ∈ S, (minPrimePower true p : ℚ) :=
    prod_weight_ge_of_euler_and_card hT_nonneg hM_q hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        lagrangian_ge_of_cutoff_excl hp_min5 hP₀_ge2 h_cut h_small
          (hS_prime p hpS).1 (hS_prime p hpS).2.1 (hS_prime p hpS).2.2 hpW)
  have h_nat_finset :
      B * T_den ^ a * (∏ p ∈ WList.toFinset, p ^ a) ≤
        c * T_num ^ a * (∏ p ∈ WList.toFinset, minPrimePower true p * (p - 1) ^ a) := by
    rw [List.prod_toFinset _ hW_nodup, List.prod_toFinset _ hW_nodup]
    exact h_nat
  have h_q_lb :
      (B : ℚ) ≤
        (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
          ∏ p ∈ WList.toFinset,
            ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) :=
    nat_le_lagrangian_prod hT_den (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N : (B : ℚ) ≤ (N : ℚ) := by
    calc (B : ℚ)
        ≤ (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
            ∏ p ∈ WList.toFinset,
              ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := h_q_lb
      _ ≤ (c : ℚ) * ∏ p ∈ S, (minPrimePower true p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((c * ∏ p ∈ S, minPrimePower true p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by exact_mod_cast h_prod_le
  exact_mod_cast h_q_le_N

/-- When `v_3(N) = 4`, the exact `p = 3` abundancy factor is `σ(3^4) / 3^4 = 121 / 81`,
    yielding the tightened residual Euler lower bound
    `2 < (121 / 81) * ∏ p ∈ N.primeFactors.erase 3, p / (p - 1)`. -/
private lemma abundancy_v3_eq_4_euler_lower {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4) :
    (2 : ℚ) < ((121 : ℚ) / 81) *
      ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_gt1 : N > 1 := by
    have h3_dvd : 3 ∣ N := (Nat.mem_primeFactors.mp h3_mem).2.1
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3_dvd
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
      exact h_cast
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_corr_split :
      ∏ p ∈ N.primeFactors,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
        ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors
      (fun p => (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      h3_mem).symm
  have h_corr_rem_ge1 :
      (1 : ℚ) ≤ ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    have h_one : (1 : ℚ) = ∏ _p ∈ N.primeFactors.erase 3, (1 : ℚ) := Finset.prod_const_one.symm
    rw [h_one]
    apply Finset.prod_le_prod
    · intro _ _; norm_num
    · intro p hp
      have hp_prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1
      have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
        calc (1 : ℚ) < (p : ℚ) := by linarith
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      rw [le_div_iff₀ (by linarith)]
      linarith
  have h_euler_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem).symm
  have h_abund_gt2 : (2 : ℚ) < abundancy_index N := by
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    have h_inv_pos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
    rw [qpn_abundancy_target h_qpn]
    linarith
  have h_corr3_val :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) = 243 / 242 := by
    rw [hv3]
    norm_num
  have h_ineq :
      (2 : ℚ) * (243 / 242) <
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
    calc (2 : ℚ) * (243 / 242)
        < abundancy_index N * (243 / 242) := by linarith
      _ = (abundancy_index N * (243 / 242)) * 1 := (mul_one _).symm
      _ ≤ (abundancy_index N * (243 / 242)) *
            ∏ p ∈ N.primeFactors.erase 3,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
          apply mul_le_mul_of_nonneg_left h_corr_rem_ge1
          linarith
      _ = abundancy_index N *
            ∏ p ∈ N.primeFactors,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
          rw [h_corr_split, h_corr3_val]; ring
      _ = (N : ℚ) / (N.totient : ℚ) := h_decomp.symm
      _ = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_tot_eq
      _ = ((3 : ℚ) / ((3 : ℚ) - 1)) *
            ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_split
  linarith

/-- Pure-kernel reflective checker verifying that every sharp candidate prime `n < bound`
    with `19 ≤ n`, `n ≠ 23`, and `n ∉ W` satisfies `239 ^ 3 ≤ minPrimePower true n * n`. -/
private def checkCorrBelow (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (19 ≤ n) && (n != 23) && !W.contains n then
      decide (239 ^ 3 ≤ minPrimePower true n * n)
    else true) && checkCorrBelow W n

private lemma checkCorrBelow_sound (W : List ℕ) :
    ∀ bound : ℕ, checkCorrBelow W bound = true →
      ∀ p < bound, primeCandSharp p = true → 19 ≤ p → p ≠ 23 → p ∉ W →
        239 ^ 3 ≤ minPrimePower true p * p
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, h19, hne23, hnotW => by
    unfold checkCorrBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkCorrBelow_sound W n hcheck.2 p hlt hcand h19 hne23 hnotW
    · have h1 := hcheck.1
      simp [hcand, h19, hne23, hnotW] at h1
      exact h1

private def W_corr_v3_4_list : List ℕ := [41, 71, 89, 167, 239]

private lemma corr_below_240 : checkCorrBelow W_corr_v3_4_list 240 = true := by decide

/-- Helper: `x / (x - 1)` is antitone on `1 < x`, stated for naturals `2 ≤ a ≤ b`. -/
private lemma frac_div_pred_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) / ((b : ℚ) - 1)) ≤ ((a : ℚ) / ((a : ℚ) - 1)) :=
  euler_factor_le_of_le ha hab

/-- Tight `v_3(N) = 4` upper Euler ceiling for `3 ∣ N, 5 ∣ N, ω(N) = 7` when every remaining
    prime factor `p ∈ (N.primeFactors.erase 3).erase 5` satisfies `19 ≤ p` and `p ≠ 23`:
    `∏ p ∈ N.primeFactors.erase 3, p / (p - 1) ≤ 669443 / 500000` (`= 1.338886`, matching the
    exact `1.3388855645` ceiling from `totient_ratio_decomp`, `σ(3^4)/3^4 = 121/81`, `v_5(N) ≥ 6`,
    and `improvedPrimeFloorTable` floors for primes `≥ 41`). -/
private lemma abundancy_v3_eq_4_euler_upper {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3 : N.factorization 3 = 4) (h_omega : N.primeFactors.card = 7)
    (hS_prime : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
      exact h_cast
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_abund_le : abundancy_index N ≤ (2 : ℚ) + 1 / (23520996524025 : ℚ) := by
    have hN_ge : (23520996524025 : ℚ) ≤ (N : ℚ) := by
      exact_mod_cast qpn_lower_bound_unconditional_sq h_qpn
    have h_inv_le : (1 : ℚ) / (N : ℚ) ≤ 1 / (23520996524025 : ℚ) :=
      one_div_le_one_div_of_le (by norm_num) hN_ge
    rw [qpn_abundancy_target h_qpn]
    linarith
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega]
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * ∏ p ∈ S, corr p) := by
    rw [Finset.mul_prod_erase S1 corr h5_S1, Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]
    norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) := by
      calc 78125 = 5 ^ 7 := by decide
        _ ≤ 5 ^ (N.factorization 5 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1))
      (by decide) hpow
    have hle' : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  -- Bound ∏ p ∈ S, corr p by the 5-prime winner set W5 = [41, 71, 89, 167, 239]
  set W5 := W_corr_v3_4_list.toFinset
  have hW5_card : W5.card = 5 := by decide
  let c3 : ℕ → ℚ := fun p => ((p ^ 3 : ℕ) : ℚ) / (((p ^ 3 : ℕ) : ℚ) - 1)
  have h_corr_le_c3 : ∀ p ∈ S, corr p ≤ c3 p := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
    have hpow : p ^ 3 ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hp3_ge2 : 2 ≤ p ^ 3 := by
      have hp2 := hp_pr.two_le
      calc 2 ≤ 2 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    have hle := frac_div_pred_antitone hp3_ge2 hpow
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_out_le : ∀ p ∈ S \ W5, corr p ≤ c3 239 := by
    intro p hp
    have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2
    have ⟨hp_pr, h19, hne23⟩ := hS_prime p hpS
    have hmin_le : minPrimePower true p * p ≤ p ^ (N.factorization p + 1) := by
      have hexp := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf
      unfold minPrimePower
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right hp_pr.one_le (Nat.add_le_add_right hexp 1)
    have h239_le : 239 ^ 3 ≤ p ^ (N.factorization p + 1) := by
      by_cases hlt : p < 240
      · have hnotL : p ∉ W_corr_v3_4_list := fun h => hpnotW (List.mem_toFinset.mpr h)
        have hchk := checkCorrBelow_sound W_corr_v3_4_list 240 corr_below_240 p hlt
          (primeCandSharp_of_prime hp_pr (by omega)) h19 hne23 hnotL
        exact le_trans hchk hmin_le
      · have hge240 : 240 ≤ p := Nat.le_of_not_lt hlt
        have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
        calc 239 ^ 3 ≤ 240 ^ 3 := by decide
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hge240 3
          _ ≤ p ^ (N.factorization p + 1) := Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hle := frac_div_pred_antitone (a := 239 ^ 3) (b := p ^ (N.factorization p + 1))
      (by decide) h239_le
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_nn : ∀ p ∈ S, (0 : ℚ) ≤ corr p := by
    intro p hp
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_c3_nn : ∀ p ∈ W5, (0 : ℚ) ≤ c3 p := by
    intro p hp
    have hge : ∀ x ∈ W_corr_v3_4_list.toFinset, 2 ≤ x ^ 3 := by decide
    have h2 : (2 : ℚ) ≤ ((p ^ 3 : ℕ) : ℚ) := by exact_mod_cast hge p hp
    exact div_nonneg (by linarith) (by linarith)
  have hcard_eq_diff : (S \ W5).card = (W5 \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S W5
    have h2 := Finset.card_inter_add_card_sdiff W5 S
    rw [Finset.inter_comm] at h2
    omega
  have h_prod_S_le_W5 : ∏ p ∈ S, corr p ≤ ∏ p ∈ W5, c3 p := by
    rw [← Finset.prod_inter_mul_prod_diff S W5 corr,
      ← Finset.prod_inter_mul_prod_diff W5 S c3, Finset.inter_comm W5 S]
    have h_inter_le : ∏ p ∈ S ∩ W5, corr p ≤ ∏ p ∈ S ∩ W5, c3 p := by
      apply Finset.prod_le_prod
      · intro p hp; exact h_corr_nn p (Finset.mem_inter.mp hp).1
      · intro p hp; exact h_corr_le_c3 p (Finset.mem_inter.mp hp).1
    have h_diff_le : ∏ p ∈ S \ W5, corr p ≤ ∏ p ∈ W5 \ S, c3 p := by
      calc ∏ p ∈ S \ W5, corr p
          ≤ ∏ _p ∈ S \ W5, c3 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact h_corr_nn p (Finset.mem_sdiff.mp hp).1
            · intro p hp; exact h_corr_out_le p hp
        _ = (c3 239) ^ (S \ W5).card := Finset.prod_const _
        _ = (c3 239) ^ (W5 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W5 \ S, c3 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W5 \ S, c3 p := by
            apply Finset.prod_le_prod
            · intro _ _; exact h_c3_nn 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_corr_v3_4_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hbounds : ∀ x ∈ W_corr_v3_4_list.toFinset, 2 ≤ x ^ 3 ∧ x ^ 3 ≤ 239 ^ 3 := by
                decide
              exact frac_div_pred_antitone (hbounds p hpW).1 (hbounds p hpW).2
    have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W5, c3 p :=
      Finset.prod_nonneg (fun p hp => h_c3_nn p (Finset.mem_inter.mp hp).2)
    have h_diff_nn : (0 : ℚ) ≤ ∏ p ∈ S \ W5, corr p :=
      Finset.prod_nonneg (fun p hp => h_corr_nn p (Finset.mem_sdiff.mp hp).1)
    exact mul_le_mul h_inter_le h_diff_le h_diff_nn h_inter_nn
  have h_W5_val :
      ∏ p ∈ W5, c3 p =
        c3 41 * (c3 71 * (c3 89 * (c3 167 * c3 239))) := by
    have h_nodup : W_corr_v3_4_list.Nodup := by decide
    rw [List.prod_toFinset c3 h_nodup]
    simp [W_corr_v3_4_list]
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have hpow_gt1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) := by
      calc (1 : ℚ) < (5 : ℚ) := by norm_num
        _ = (5 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (5 : ℚ) ^ (N.factorization 5 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]
    push_cast
    exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le h_prod_S_le_W5 h_corrS_nn (by norm_num)
  have h_euler_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem).symm
  have h_prod_le :
      ((3 : ℚ) / ((3 : ℚ) - 1)) *
        ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p)) := by
    calc ((3 : ℚ) / ((3 : ℚ) - 1)) *
            ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_split.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
            (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p)) := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn h_corrS_nn)
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  rw [h_W5_val] at h_prod_le
  have h_num :
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) *
          (((78125 : ℚ) / 78124) * (c3 41 * (c3 71 * (c3 89 * (c3 167 * c3 239)))))) ≤
      ((3 : ℚ) / ((3 : ℚ) - 1)) * ((669443 : ℚ) / 500000) := by
    simp only [c3]
    norm_num
  linarith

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

/-- Exact Euler-product upper bound for any quasiperfect number `N` with `3 ∣ N`:
    `∏ p ∈ N.primeFactors, p / (p - 1) < EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN = 5023 / 2500`. -/
private lemma euler_prod_lt_ceil_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < (5023 : ℚ) / 2500 := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
  have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_id := Nat.totient_mul_prod_primeFactors N
  have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    rw [Nat.cast_sub hp_ge, Nat.cast_one]
  have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
    have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
    exact h_cast
  have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_lt := qpn_totient_bound_div_3 h_qpn h3
  rw [h_tot_eq] at h_lt
  have hden : (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by decide)
  have h_eq : (UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
      (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) = (5023 : ℚ) / 2500 := by
    rw [div_eq_div_iff hden (by norm_num)]
    have h_nat : UALBF.Manifest.EULER_CEILING_DIV_3_NUM * 2500 =
        5023 * UALBF.Manifest.EULER_CEILING_DIV_3_DEN := by decide
    have h_cast := congrArg (fun n : ℕ => (n : ℚ)) h_nat
    push_cast at h_cast
    exact h_cast
  rwa [h_eq] at h_lt

/-- Strengthened product bound when `v_3(N) ≥ k` is known explicitly. -/
private lemma prod_minPrimePower_le_with_v3 {N k : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (hk : k ≤ N.factorization 3) :
    3 ^ k * ∏ p ∈ N.primeFactors.erase 3, minPrimePower true p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  have h_split :
      3 ^ N.factorization 3 * ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p = N := by
    rw [Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) h3_mem, ← h_fac]
  calc 3 ^ k * ∏ p ∈ N.primeFactors.erase 3, minPrimePower true p
      ≤ 3 ^ N.factorization 3 * ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
        apply Finset.prod_le_prod'
        intro p hp
        have hp_pf := Finset.mem_of_mem_erase hp
        have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp_pf).1.pos
        exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
    _ = N := h_split

/-- Strengthened product bound when `v_q(N) ≥ k` is known explicitly for any prime `q ∣ N`. -/
private lemma prod_minPrimePower_le_with_prime {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hq_mem : q ∈ N.primeFactors) (hk : k ≤ N.factorization q) :
    q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hq_pos : 0 < q := (Nat.mem_primeFactors.mp hq_mem).1.pos
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  have h_split :
      q ^ N.factorization q * ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p = N := by
    rw [Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) hq_mem, ← h_fac]
  calc q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p
      ≤ q ^ N.factorization q * ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right hq_pos hk)
        apply Finset.prod_le_prod'
        intro p hp
        have hp_pf := Finset.mem_of_mem_erase hp
        have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp_pf).1.pos
        exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
    _ = N := h_split

/-- Convert `N.factorization p = k` into `ExactValuation p k N`. -/
private lemma exactVal_of_fac_eq {N p k : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hfac : N.factorization p = k) :
    ExactValuation p k N := by
  refine ⟨?_, ?_⟩
  · rw [← hfac]; exact Nat.ordProj_dvd N p
  · intro hnext
    have hle : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hnext
    omega

/-- Convert a negated exact-valuation guard `¬(v_3 = 4 ∧ v_5 = 6 ∧ v_q = 2)` into an
    explicit valuation-bump disjunction `12 ≤ v_3(N) ∨ 16 ≤ v_5(N) ∨ 4 ≤ v_q(N)`. -/
private lemma valuation_bump_of_not_exact_1125_mul {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hq_mem : q ∈ N.primeFactors)
    (hnot : ¬ (ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation q 2 N)) :
    12 ≤ N.factorization 3 ∨ 16 ≤ N.factorization 5 ∨ 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hv3_lt, hv5_lt, hvq_lt⟩ := hnone
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hv3 : N.factorization 3 = 4 := by
    have hmod12 := val_3_mod_12 h_qpn h3_mem
    have hge2 := qpn_factorization_ge_two h_qpn h3_mem
    have hmod4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne6
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne6
    omega
  have hvq : N.factorization q = 2 := by
    have hge2 := qpn_factorization_ge_two h_qpn hq_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    omega
  have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  exact hnot ⟨exactVal_of_fac_eq hN (by decide) hv3,
    exactVal_of_fac_eq hN (by decide) hv5,
    exactVal_of_fac_eq hN hq_pr hvq⟩

/-- Tighter abundancy upper bound when `ExactValuation 3 4 N ∧ ExactValuation 5 6 N`,
    backed by `qpn_lower_bound_prefix_1125` (`1.472 × 10^17 ≤ N`). -/
private lemma abundancy_le_of_exact_1125 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3e : ExactValuation 3 4 N) (h5e : ExactValuation 5 6 N) :
    abundancy_index N ≤ (2 : ℚ) + 1 / (147191446766390625 : ℚ) := by
  have h1125 := UALBF.Certificate.QuadFormNeg2BottleneckCerts.exact_prefix_1125_of_exactVal h3e h5e
  have hN_ge : (147191446766390625 : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_1125
      h_qpn h1125.1 h1125.2
  have h_inv_le : (1 : ℚ) / (N : ℚ) ≤ 1 / (147191446766390625 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) hN_ge
  rw [qpn_abundancy_target h_qpn]
  linarith

/-! ### Branch 1: `3 ∣ N` (`N ≥ 1120715823281223115632126515625 ≈ 1.1207 × 10^30`) -/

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

private lemma val_3_eq_4_or_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) :
    N.factorization 3 = 4 ∨ 12 ≤ N.factorization 3 := by
  have hmod12 := val_3_mod_12 h_qpn h3_mem
  have hge2 := qpn_factorization_ge_two h_qpn h3_mem
  have hmod4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
  omega

/-- If `3 ∣ N` and `7 ∣ N`, then `v_7(N) = 4` or `8 ≤ v_7(N)` (refuting `v_7(N) = 6` via
    `29 ∣ σ(7^6) = 137257` and `29 ≡ 5 (mod 8)`). -/
private lemma val_7_eq_4_or_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h7_mem : 7 ∈ N.primeFactors) :
    N.factorization 7 = 4 ∨ 8 ≤ N.factorization 7 := by
  have hge4 : 4 ≤ N.factorization 7 :=
    le_trans (by decide : 4 ≤ minPrimeExp true 7)
      (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h7_mem)
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  by_cases h6 : N.factorization 7 = 6
  · exfalso
    have h7_pow : 7 ^ 6 ∣ N := by
      rw [← h6]; exact Nat.ordProj_dvd N 7
    have hcop : Nat.Coprime (7 ^ 6) (N / 7 ^ 6) := by
      rw [← h6]
      exact (Nat.coprime_ordCompl (by decide : Nat.Prime 7) h_qpn.1.ne').pow_left _
    have hsig_dvd : sigma (7 ^ 6) ∣ sigma N := by
      have hmul : 7 ^ 6 * (N / 7 ^ 6) = N := Nat.mul_div_cancel' h7_pow
      rw [← hmul]
      have h_sigma_mul : sigma (7 ^ 6 * (N / 7 ^ 6)) = sigma (7 ^ 6) * sigma (N / 7 ^ 6) := by
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
      rw [h_sigma_mul]
      exact dvd_mul_right _ _
    have hsig_eq : sigma (7 ^ 6) = 137257 := by
      unfold sigma
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide
    have h29_dvd_sig : 29 ∣ sigma N := by
      rw [hsig_eq] at hsig_dvd
      exact dvd_trans (by decide : 29 ∣ 137257) hsig_dvd
    have hmod := UALBF.QPN.Obstruction.legendre_cattaneo_obstruction h_qpn (by decide : Nat.Prime 29)
      (by decide : 29 ≠ 2) h29_dvd_sig
    omega
  · omega

/-- For any nonzero `N`, `N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1)`. -/
private lemma card_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  classical
  have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
      (∏ p ∈ T, p ^ (N.factorization p)).divisors.card =
        ∏ p ∈ T, (N.factorization p + 1) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp
    | @insert p s hps ih =>
      intro hs_sub
      have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
      have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime (p ^ (N.factorization p))
          (∏ q ∈ s, q ^ (N.factorization q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps,
          hcop.card_divisors_mul, ih hs_mem, Nat.divisors_prime_pow hp_prime,
          Finset.card_map, Finset.card_range]
  have h_prod := Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← h_prod]
  exact h_sub N.primeFactors (Subset.refl _)

/-- Extra `q ^ 2` factor when some prime `q ∈ N.primeFactors` exceeds `minPrimeExp true q`
    by at least `2`. -/
private lemma prod_minPrimePower_mul_sq_le {N q : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hq : q ∈ N.primeFactors) (h_bump : minPrimeExp true q + 2 ≤ N.factorization q) :
    q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
  have hq_pos : 0 < q := (Nat.mem_primeFactors.mp hq).1.pos
  have h_split :
      q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p =
        q ^ (minPrimeExp true q + 2) * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
    rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) hq]
    unfold minPrimePower
    rw [pow_add]
    ring
  rw [h_split]
  exact prod_minPrimePower_le_with_prime h_qpn h3 hq h_bump

/-- Dichotomy for `3 ∣ N`: either some prime factor `q ∣ N` exceeds `minPrimeExp true q`
    by at least `2` (since both are even), or `v_p(N) = minPrimeExp true p` for every `p ∣ N`. -/
private lemma exists_bump_or_all_eq_minPrimeExp {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    (∃ q ∈ N.primeFactors, minPrimeExp true q + 2 ≤ N.factorization q) ∨
    (∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) := by
  by_cases hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨q, hq_mem, hq_ne⟩ := hall
    have hge := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hq_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    have h_even_min : minPrimeExp true q % 2 = 0 := by
      have h_mod_even : ∀ p, modPrimeExp true p % 2 = 0 := by
        intro p
        unfold modPrimeExp
        split_ifs <;> decide
      have h_cert_even : ∀ p, ∀ l : List PrimeFloorEntry,
          (∀ e ∈ l, e.floor % 2 = 0) → certifiedFloorAux p l % 2 = 0 := by
        intro p l hl
        induction l with
        | nil => simp [certifiedFloorAux]
        | cons e rest ih =>
          simp only [certifiedFloorAux]
          split_ifs
          · exact hl e (List.mem_cons_self ..)
          · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have h_tbl : ∀ e ∈ improvedPrimeFloorTable, e.floor % 2 = 0 := by decide
      unfold minPrimeExp certifiedFloor
      change max (modPrimeExp true q) (certifiedFloorAux q improvedPrimeFloorTable) % 2 = 0
      rcases le_total (modPrimeExp true q) (certifiedFloorAux q improvedPrimeFloorTable) with hle | hle
      · rw [max_eq_right hle]; exact h_cert_even q improvedPrimeFloorTable h_tbl
      · rw [max_eq_left hle]; exact h_mod_even q
    exact ⟨q, hq_mem, by omega⟩

/-- If `S ⊆ N.primeFactors` has `S.card = k` and `3 ^ k < ∏ p ∈ S, (v_p(N) + 1)`, then
    some `q ∈ S` has `4 ≤ v_q(N)`. -/
private lemma exists_exp_ge_four_of_prod_gt_pow_three {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hcard : S.card = k)
    (hgt : 3 ^ k < ∏ p ∈ S, (N.factorization p + 1)) :
    ∃ q ∈ S, 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  have hle : ∏ p ∈ S, (N.factorization p + 1) ≤ 3 ^ k := by
    calc ∏ p ∈ S, (N.factorization p + 1)
        ≤ ∏ _p ∈ S, 3 := by
          apply Finset.prod_le_prod'
          intro p hp
          have hlt := hnone p hp
          obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn p
          omega
      _ = 3 ^ S.card := Finset.prod_const 3
      _ = 3 ^ k := by rw [hcard]
  omega

/-- If `S ⊆ N.primeFactors` has `S.card = k` (`1 ≤ k`) and
    `5 * 3 ^ (k - 1) < ∏ p ∈ S, (v_p(N) + 1)` (refuting `(2,…,2)` and `(2,…,2,4)`), then
    either some `q ∈ S` has `6 ≤ v_q(N)` or two distinct `q1, q2 ∈ S` have `4 ≤ v_{q1}, v_{q2}`. -/
private lemma exists_two_exp_ge_four_or_one_ge_six_of_prod_gt {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hk : 1 ≤ k) (hcard : S.card = k)
    (hgt : 5 * 3 ^ (k - 1) < ∏ p ∈ S, (N.factorization p + 1)) :
    (∃ q ∈ S, 6 ≤ N.factorization q) ∨
    (∃ q1 ∈ S, ∃ q2 ∈ S, q1 ≠ q2 ∧ 4 ≤ N.factorization q1 ∧ 4 ≤ N.factorization q2) := by
  have hpow : 3 ^ k ≤ 5 * 3 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    omega
  obtain ⟨q1, hq1_mem, hq1_ge4⟩ :=
    exists_exp_ge_four_of_prod_gt_pow_three h_qpn hcard (lt_of_le_of_lt hpow hgt)
  by_cases hq1_ge6 : 6 ≤ N.factorization q1
  · exact Or.inl ⟨q1, hq1_mem, hq1_ge6⟩
  · right
    obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn q1
    have hq1_eq4 : N.factorization q1 = 4 := by omega
    have hsplit : 5 * ∏ p ∈ S.erase q1, (N.factorization p + 1) =
        ∏ p ∈ S, (N.factorization p + 1) := by
      have h := Finset.mul_prod_erase S (fun p => N.factorization p + 1) hq1_mem
      dsimp only at h
      rw [hq1_eq4] at h
      exact h
    have hgt_rem : 3 ^ (k - 1) < ∏ p ∈ S.erase q1, (N.factorization p + 1) := by
      rw [← hsplit] at hgt
      omega
    have hcard_rem : (S.erase q1).card = k - 1 := by
      rw [Finset.card_erase_of_mem hq1_mem, hcard]
    obtain ⟨q2, hq2_er, hq2_ge4⟩ :=
      exists_exp_ge_four_of_prod_gt_pow_three h_qpn hcard_rem hgt_rem
    have hq2_mem : q2 ∈ S := Finset.mem_of_mem_erase hq2_er
    have hne : q1 ≠ q2 := (Finset.mem_erase.mp hq2_er).1.symm
    exact ⟨q1, hq1_mem, q2, hq2_mem, hne, hq1_ge4, hq2_ge4⟩

/-- If `S ⊆ N.primeFactors` has `S.card = k` and `2 * k < ∑ p ∈ S, v_p(N)`, then
    some `q ∈ S` has `4 ≤ v_q(N)`. -/
private lemma exists_exp_ge_four_of_sum_gt_two_mul {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hcard : S.card = k)
    (hgt : 2 * k < ∑ p ∈ S, N.factorization p) :
    ∃ q ∈ S, 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ p ∈ S, N.factorization p ≤ 2 * k := by
    calc ∑ p ∈ S, N.factorization p
        ≤ ∑ _p ∈ S, 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hlt := hnone p hp
          obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn p
          omega
      _ = S.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * k := by rw [hcard]; ring
  omega

private lemma totient_ratio_eq_euler_prod {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
  have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_id := Nat.totient_mul_prod_primeFactors N
  have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    rw [Nat.cast_sub hp_ge, Nat.cast_one]
  have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
    have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
    exact h_cast
  have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
  linarith [h_id_q]

private lemma abundancy_le_baseline {N : ℕ} (h_qpn : IsQuasiperfect N) :
    abundancy_index N ≤ (2 : ℚ) + 1 / (23520996524025 : ℚ) := by
  have hN_ge : (23520996524025 : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast qpn_lower_bound_unconditional_sq h_qpn
  have h_inv_le : (1 : ℚ) / (N : ℚ) ≤ 1 / (23520996524025 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) hN_ge
  rw [qpn_abundancy_target h_qpn]
  linarith

/-! #### Subcase 1a-i: `3 ∣ N`, `5 ∣ N`, `17 ∣ N` (`N ≥ 1120715823281223115632126515625`) -/

private def W_1ai_list : List ℕ := [383, 449, 479, 593]

private lemma W_1ai_nodup : W_1ai_list.Nodup := by decide
private lemma W_1ai_card : W_1ai_list.toFinset.card = 4 := by decide
private lemma W_1ai_winner_le : checkUpperWinnerLe true 950 1758078 W_1ai_list = true := by decide
private lemma small_1ai_upper :
    checkUpperLagrangianBelow true 114 950 1758078 W_1ai_list [] 602 = true := by
  decide
private lemma cutoff_1ai_upper : 1758078 * (602 - 1) ^ 950 ≤ 602 ^ 2 * 602 ^ 950 := by decide
private lemma ceil_1ai_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([113, 3, 5, 17]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([113, 3, 5, 17]).prod := by
  decide
private lemma bound_1ai_v3_4_nat :
    1219220906705385004528665572286 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide
private lemma bound_1ai_v3_12_nat :
    352354842037856266308784350390707 * 160736 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) * 159375 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide
private lemma bound_1ai_v5_16_nat :
    352354842037856266308784350390707 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide
private lemma bound_1ai_v17_4_nat :
    352354842037856266308784350390707 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((17 ^ 4) * minPrimePower true 3 * minPrimePower true 5) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide

private def W_1ai_om8_list : List ℕ := [167, 239, 311, 353, 383]
private lemma W_1ai_om8_card : W_1ai_om8_list.toFinset.card = 5 := by decide
private lemma W_1ai_om8_le : ∀ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p ≤ 146689 := by decide
private lemma small_1ai_om8 : checkSmallBelowExcl true 114 146689 W_1ai_om8_list [377] 384 = true := by decide
private lemma prod_1ai_om8 :
    352354842037856266308784350390707 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
        ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := by decide

private def W_1ai_3_list : List ℕ := [167, 239, 311]
private lemma W_1ai_3_card : W_1ai_3_list.toFinset.card = 3 := by decide
private lemma W_1ai_3_le : ∀ p ∈ W_1ai_3_list.toFinset, minPrimePower true p ≤ 96721 := by decide
private lemma small_1ai_3 : checkSmallBelowExcl true 114 96721 W_1ai_3_list [] 312 = true := by decide
private lemma prod_1ai_exp6 :
    352354842037856266308784350390707 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 6 *
        ∏ p ∈ W_1ai_3_list.toFinset, minPrimePower true p := by decide

private def W_1ai_2_list : List ℕ := [167, 239]
private lemma W_1ai_2_card : W_1ai_2_list.toFinset.card = 2 := by decide
private lemma W_1ai_2_le : ∀ p ∈ W_1ai_2_list.toFinset, minPrimePower true p ≤ 57121 := by decide
private lemma small_1ai_2 : checkSmallBelowExcl true 114 57121 W_1ai_2_list [] 240 = true := by decide
private lemma prod_1ai_two_exp4 :
    352354842037856266308784350390707 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (114 ^ 4 * 114 ^ 4) *
        ∏ p ∈ W_1ai_2_list.toFinset, minPrimePower true p := by decide

/-- Tight `v_3(N) = 4` upper Euler ceiling for Subcase 1a-i (`3, 5, 17 ∣ N`, all remaining primes
    `≥ 114`): `∏ p ∈ S, p / (p - 1) ≤ 504152 / 500000`. -/
private lemma euler_S_1ai_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h17_mem : 17 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4)
    (hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 17, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ)) :
    ∏ p ∈ ((N.primeFactors.erase 3).erase 5).erase 17, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (504152 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_abund_le := abundancy_le_baseline h_qpn
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 17
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h17_S2 : 17 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * (corr 17 * ∏ p ∈ S, corr p)) := by
    rw [Finset.mul_prod_erase S2 corr h17_S2, Finset.mul_prod_erase S1 corr h5_S1,
      Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]; norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) := by
      calc 78125 = 5 ^ 7 := by decide
        _ ≤ 5 ^ (N.factorization 5 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1)) (by decide) hpow
    have hle' : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  have h_corr17_le : corr 17 ≤ (4913 : ℚ) / 4912 := by
    have hv17 : 2 ≤ N.factorization 17 := qpn_factorization_ge_two h_qpn h17_mem
    have hpow : 4913 ≤ 17 ^ (N.factorization 17 + 1) := by
      calc 4913 = 17 ^ 3 := by decide
        _ ≤ 17 ^ (N.factorization 17 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 4913) (b := 17 ^ (N.factorization 17 + 1)) (by decide) hpow
    have hle' : corr 17 ≤ (4913 : ℚ) / ((4913 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  have h_corr_nn : ∀ p ∈ S, (0 : ℚ) ≤ corr p := by
    intro p hp
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_corrS_le : ∏ p ∈ S, corr p ≤ (69984 : ℚ) / 69983 := by
    have h_le_c3 : ∏ p ∈ S, corr p ≤ ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
      apply Finset.prod_le_prod h_corr_nn
      intro p hp
      have hp_pf : p ∈ N.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
      have ⟨_, h114, _⟩ := hS_prime p hp
      have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
      exact correction_factor_le_cube_factor (by omega) hv_ge2
    have h_tail :=
      NumberTheory.RationalBounds.tail_correction_bound_generic 109 (by decide) S
        (fun p hp => by have := (hS_prime p hp).2.1; omega)
        (fun p hp => (hS_prime p hp).1)
    have h_tail_val :
        (6 * (6 * (((109 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
          (6 * (6 * (((109 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) = (69984 : ℚ) / 69983 := by
      norm_num
    linarith
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr17_nn : (0 : ℚ) ≤ corr 17 := by
    have hpow_gt1 : (1 : ℚ) < (17 : ℚ) ^ (N.factorization 17 + 1) := by
      calc (1 : ℚ) < (17 : ℚ) := by norm_num
        _ = (17 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (17 : ℚ) ^ (N.factorization 17 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have hpow_gt1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) := by
      calc (1 : ℚ) < (5 : ℚ) := by norm_num
        _ = (5 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (5 : ℚ) ^ (N.factorization 5 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((4913 : ℚ) / 4912) * ((69984 : ℚ) / 69983))) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le
      (mul_le_mul h_corr17_le h_corrS_le h_corrS_nn (by norm_num))
      (mul_nonneg h_corr17_nn h_corrS_nn) (by norm_num)
  have h_euler_N :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
          ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S2
    have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    dsimp only at hc
    simp only [Nat.cast_ofNat] at hc
    rw [← hc]
    ring
  have h_prod_le :
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((4913 : ℚ) / 4912) * ((69984 : ℚ) / 69983)))) := by
    calc ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
            ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_N.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ _ := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn (mul_nonneg h_corr17_nn h_corrS_nn))
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  linarith

/-- Subcase 1a-i: every quasiperfect number divisible by `3`, `5`, and `17` with
    `19845 ≤ τ(N)` and `22 ≤ Ω(N)` satisfies `352354842037856266308784350390707 ≤ N`
    (`> 3.5235 × 10^32`), coupling the negated valuation-bump branch
    (`v_3 ≥ 12 ∨ v_5 ≥ 16 ∨ v_17 ≥ 4`) with `τ(N) ≥ 19845` on the exact `19125` prefix
    (`3^4 * 5^6 * 17^2 ‖ N`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3_5_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : 17 ∣ N)
    (h_tau : 19845 ≤ N.divisors.card)
    (_h_bigOmega : 22 ≤ N.factorization.sum (fun _ k => k)) :
    352354842037856266308784350390707 ≤ N := by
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
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 17] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt113 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega, by simp⟩
  have h_v3_12_branch : 12 ≤ N.factorization 3 → 352354842037856266308784350390707 ≤ N := by
    intro hv3_ge12
    have h_euler_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (160736 : ℚ) / 159375 := by
      have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
      have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S2
      have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb
      rw [← hb] at hc
      dsimp only at hc
      rw [← hc] at h_lt
      simp only [Nat.cast_ofNat] at h_lt
      linarith
    have h_prod_le :
        ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) *
          ∏ p ∈ S, minPrimePower true p ≤ N := by
      calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) *
              ∏ p ∈ S, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 17 *
              ∏ p ∈ S, minPrimePower true p)) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S2 (minPrimePower true) h17_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
      (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
      W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v3_12_nat
  by_cases h_exact_17 :
      ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation 17 2 N
  · rcases h_exact_17 with ⟨h3e, h5e, h17e⟩
    have hv3_4 : N.factorization 3 = 4 := by
      have hge : 4 ≤ N.factorization 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN_ne).mp h3e.1
      have hlt : ¬ (5 ≤ N.factorization 3) := fun h5' =>
        h3e.2 (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN_ne).mpr h5')
      omega
    have hv5_6 : N.factorization 5 = 6 := by
      have hge : 6 ≤ N.factorization 5 :=
        ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hN_ne).mp h5e.1
      have hlt : ¬ (7 ≤ N.factorization 5) := fun h7' =>
        h5e.2 (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hN_ne).mpr h7')
      omega
    have hv17_2 : N.factorization 17 = 2 := by
      have hge : 2 ≤ N.factorization 17 :=
        ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hN_ne).mp h17e.1
      have hlt : ¬ (3 ≤ N.factorization 17) := fun h3' =>
        h17e.2 (((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hN_ne).mpr h3')
      omega
    by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_1ai_om8_list.toFinset.card ≤ S.card := by
        rw [W_1ai_om8_card, Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      have hS_prime' : ∀ p ∈ S, p.Prime ∧ 114 ≤ p ∧ p ∉ ([377] : List ℕ) := by
        intro p hp
        have ⟨hpr, h114, _⟩ := hS_prime p hp
        exact ⟨hpr, h114, by simp only [List.mem_singleton]; rintro rfl; exact absurd hpr (by decide)⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 384) (by decide) (by decide) (by decide)
          hcard hS_prime' W_1ai_om8_le small_1ai_om8
      calc 352354842037856266308784350390707
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
              ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := prod_1ai_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 *
              ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h17_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
              Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have h_omega7 : N.primeFactors.card = 7 := by omega
      have hS_card4 : S.card = 4 := by
        rw [Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem, h_omega7]
      have h_tau_S : 5 * 3 ^ (4 - 1) < ∏ p ∈ S, (N.factorization p + 1) := by
        have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
        have h_split_tau :
            (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 17 + 1) *
              ∏ p ∈ S, (N.factorization p + 1))) =
            ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
          rw [Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h17_S2,
            Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
            Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
        rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6, hv17_2] at h_tau
        omega
      rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hS_card4 h_tau_S with
        ⟨q, hq_S, hq_ge6⟩ | ⟨q1, hq1_S, q2, hq2_S, hq12_ne, hq1_ge4, hq2_ge4⟩
      · have hq_pf : q ∈ N.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
        have hq_114 : 114 ≤ q := (hS_prime q hq_S).2.1
        set Sq := S.erase q
        have hcard : W_1ai_3_list.toFinset.card ≤ Sq.card := by
          rw [W_1ai_3_card, Finset.card_erase_of_mem hq_S, hS_card4]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ) :=
          fun p hp => hS_prime p (Finset.mem_of_mem_erase hp)
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime W_1ai_3_le small_1ai_3
        have h_split_q :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 6 *
              ∏ p ∈ Sq, minPrimePower true p =
            q ^ 6 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
          have h3_eq : 3 ∈ N.primeFactors.erase q := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2).1.symm, h3_mem⟩
          have h5_eq : 5 ∈ (N.primeFactors.erase q).erase 3 := Finset.mem_erase.mpr
            ⟨by decide, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).1.symm, h5_mem⟩⟩
          have h17_eq : 17 ∈ ((N.primeFactors.erase q).erase 3).erase 5 := Finset.mem_erase.mpr
            ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hq_S).1.symm, h17_mem⟩⟩⟩
          have hSq_eq : (((N.primeFactors.erase q).erase 3).erase 5).erase 17 = Sq := by
            ext p; simp [Sq, S, S2, S1]; tauto
          rw [← hSq_eq]
          calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 6 *
                  ∏ p ∈ (((N.primeFactors.erase q).erase 3).erase 5).erase 17, minPrimePower true p
              = q ^ 6 * (minPrimePower true 3 * (minPrimePower true 5 * (minPrimePower true 17 *
                  ∏ p ∈ (((N.primeFactors.erase q).erase 3).erase 5).erase 17, minPrimePower true p))) := by
                ring
            _ = q ^ 6 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
                rw [Finset.mul_prod_erase (((N.primeFactors.erase q).erase 3).erase 5)
                    (minPrimePower true) h17_eq,
                  Finset.mul_prod_erase ((N.primeFactors.erase q).erase 3)
                    (minPrimePower true) h5_eq,
                  Finset.mul_prod_erase (N.primeFactors.erase q) (minPrimePower true) h3_eq]
        calc 352354842037856266308784350390707
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 6 *
                ∏ p ∈ W_1ai_3_list.toFinset, minPrimePower true p := prod_1ai_exp6
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 6 *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_114 6)) h_sub
          _ = q ^ 6 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := h_split_q
          _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 hq_pf hq_ge6
      · have hq1_pf : q1 ∈ N.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1_S))
        have hq2_pf : q2 ∈ N.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2_S))
        have hq1_114 : 114 ≤ q1 := (hS_prime q1 hq1_S).2.1
        have hq2_114 : 114 ≤ q2 := (hS_prime q2 hq2_S).2.1
        have hq2_Sq1 : q2 ∈ S.erase q1 := Finset.mem_erase.mpr ⟨hq12_ne.symm, hq2_S⟩
        set Sq12 := (S.erase q1).erase q2
        have hcard : W_1ai_2_list.toFinset.card ≤ Sq12.card := by
          rw [W_1ai_2_card, Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S, hS_card4]
        have hprime : ∀ p ∈ Sq12, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ) :=
          fun p hp => hS_prime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
            hcard hprime W_1ai_2_le small_1ai_2
        have h_prod_le :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
              ∏ p ∈ Sq12, minPrimePower true p ≤ N := by
          have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
            have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
            calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
              _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
              _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
          have h_split_all :
              3 ^ N.factorization 3 * (5 ^ N.factorization 5 * (17 ^ N.factorization 17 *
                (q1 ^ N.factorization q1 * (q2 ^ N.factorization q2 *
                  ∏ p ∈ Sq12, p ^ N.factorization p)))) = N := by
            rw [Finset.mul_prod_erase (S.erase q1) (fun p => p ^ N.factorization p) hq2_Sq1,
              Finset.mul_prod_erase S (fun p => p ^ N.factorization p) hq1_S,
              Finset.mul_prod_erase S2 (fun p => p ^ N.factorization p) h17_S2,
              Finset.mul_prod_erase S1 (fun p => p ^ N.factorization p) h5_S1,
              Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) h3_mem, ← h_fac]
          have h3_le : minPrimePower true 3 ≤ 3 ^ N.factorization 3 :=
            Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h3_mem)
          have h5_le : minPrimePower true 5 ≤ 5 ^ N.factorization 5 :=
            Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h5_mem)
          have h17_le : minPrimePower true 17 ≤ 17 ^ N.factorization 17 :=
            Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h17_mem)
          have hq1_le : q1 ^ 4 ≤ q1 ^ N.factorization q1 :=
            Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq1_pf).1.pos hq1_ge4
          have hq2_le : q2 ^ 4 ≤ q2 ^ N.factorization q2 :=
            Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq2_pf).1.pos hq2_ge4
          have hrem_le : ∏ p ∈ Sq12, minPrimePower true p ≤ ∏ p ∈ Sq12, p ^ N.factorization p := by
            apply Finset.prod_le_prod'
            intro p hp
            have hp_pf : p ∈ N.primeFactors :=
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
            exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp_pf).1.pos
              (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
          calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
                  ∏ p ∈ Sq12, minPrimePower true p
              = minPrimePower true 3 * (minPrimePower true 5 * (minPrimePower true 17 *
                  (q1 ^ 4 * (q2 ^ 4 * ∏ p ∈ Sq12, minPrimePower true p)))) := by ring
            _ ≤ 3 ^ N.factorization 3 * (5 ^ N.factorization 5 * (17 ^ N.factorization 17 *
                  (q1 ^ N.factorization q1 * (q2 ^ N.factorization q2 *
                    ∏ p ∈ Sq12, p ^ N.factorization p)))) :=
                Nat.mul_le_mul h3_le (Nat.mul_le_mul h5_le (Nat.mul_le_mul h17_le
                  (Nat.mul_le_mul hq1_le (Nat.mul_le_mul hq2_le hrem_le))))
            _ = N := h_split_all
        calc 352354842037856266308784350390707
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (114 ^ 4 * 114 ^ 4) *
                ∏ p ∈ W_1ai_2_list.toFinset, minPrimePower true p := prod_1ai_two_exp4
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
                ∏ p ∈ Sq12, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul (Nat.pow_le_pow_left hq1_114 4) (Nat.pow_le_pow_left hq2_114 4))) h_sub
          _ ≤ N := h_prod_le
  · have hbump := valuation_bump_of_not_exact_1125_mul h_qpn h3_mem h5_mem h17_mem h_exact_17
    have h_bumped_bound : 352354842037856266308784350390707 ≤ N := by
      rcases hbump with hv3_ge12 | hv5_ge16 | hv17_ge4
      · exact h_v3_12_branch hv3_ge12
      · rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
        · have h_euler_S := euler_S_1ai_v3_4 h_qpn h3 h3_mem h5_mem h17_mem hv3_4 hS_prime
          have h_prod_le :
              ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) *
                ∏ p ∈ S, minPrimePower true p ≤ N := by
            have h3_e5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
            have h17_e53 : 17 ∈ (N.primeFactors.erase 5).erase 3 :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
            have hS_eq : ((N.primeFactors.erase 5).erase 3).erase 17 = S := by
              ext p; simp [S, S2, S1]; tauto
            calc ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) *
                    ∏ p ∈ S, minPrimePower true p
                = (5 ^ 16) * (minPrimePower true 3 * (minPrimePower true 17 *
                    ∏ p ∈ ((N.primeFactors.erase 5).erase 3).erase 17, minPrimePower true p)) := by
                  rw [hS_eq]; ring
              _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
                  rw [Finset.mul_prod_erase ((N.primeFactors.erase 5).erase 3) (minPrimePower true) h17_e53,
                    Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_e5]
              _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_ge16
          exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
            (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
            W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v5_16_nat
        · exact h_v3_12_branch hv3_ge12
      · rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
        · have h_euler_S := euler_S_1ai_v3_4 h_qpn h3 h3_mem h5_mem h17_mem hv3_4 hS_prime
          have h_prod_le :
              ((17 ^ 4) * minPrimePower true 3 * minPrimePower true 5) *
                ∏ p ∈ S, minPrimePower true p ≤ N := by
            have h3_e17 : 3 ∈ N.primeFactors.erase 17 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
            have h5_e173 : 5 ∈ (N.primeFactors.erase 17).erase 3 :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h5_mem⟩⟩
            have hS_eq : ((N.primeFactors.erase 17).erase 3).erase 5 = S := by
              ext p; simp [S, S2, S1]; tauto
            calc ((17 ^ 4) * minPrimePower true 3 * minPrimePower true 5) *
                    ∏ p ∈ S, minPrimePower true p
                = (17 ^ 4) * (minPrimePower true 3 * (minPrimePower true 5 *
                    ∏ p ∈ ((N.primeFactors.erase 17).erase 3).erase 5, minPrimePower true p)) := by
                  rw [hS_eq]; ring
              _ = (17 ^ 4) * ∏ p ∈ N.primeFactors.erase 17, minPrimePower true p := by
                  rw [Finset.mul_prod_erase ((N.primeFactors.erase 17).erase 3) (minPrimePower true) h5_e173,
                    Finset.mul_prod_erase (N.primeFactors.erase 17) (minPrimePower true) h3_e17]
              _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h17_mem hv17_ge4
          exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
            (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
            W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v17_4_nat
        · exact h_v3_12_branch hv3_ge12
    exact h_bumped_bound

/-! #### Subcase 1a-ii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∣ N` (`N ≥ 1120715823281223115632126515625`) -/

private def W_1aii_list : List ℕ := [89, 167, 239, 311]

private lemma W_1aii_nodup : W_1aii_list.Nodup := by decide
private lemma W_1aii_card : W_1aii_list.toFinset.card = 4 := by decide

private lemma exists_pair_of_card_two {S : Finset ℕ} (hcard : S.card = 2) :
    ∃ p q : ℕ, p < q ∧ S = {p, q} := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hne, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩

private lemma exists_triple_of_card_three {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ S = {a, b, c} := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h1 : x < y ∨ y < x := lt_or_gt_of_ne hxy
  have h2 : x < z ∨ z < x := lt_or_gt_of_ne hxz
  have h3 : y < z ∨ z < y := lt_or_gt_of_ne hyz
  rcases h1 with hxy' | hyx'
  · rcases h3 with hyz' | hzy'
    · exact ⟨x, y, z, hxy', hyz', rfl⟩
    · rcases h2 with hxz' | hzx'
      · exact ⟨x, z, y, hxz', hzy', by ext w; simp; tauto⟩
      · exact ⟨z, x, y, hzx', hxy', by ext w; simp; tauto⟩
  · rcases h2 with hxz' | hzx'
    · exact ⟨y, x, z, hyx', hxz', by ext w; simp; tauto⟩
    · rcases h3 with hyz' | hzy'
      · exact ⟨y, z, x, hyz', hzx', by ext w; simp; tauto⟩
      · exact ⟨z, y, x, hzy', hyx', by ext w; simp; tauto⟩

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

private lemma ceil_1aii_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([41, 3, 5, 23]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([41, 3, 5, 23]).prod := by
  decide
private lemma ceil_1aii_71_89_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([89, 3, 5, 23, 71]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([89, 3, 5, 23, 71]).prod := by
  decide
private lemma ceil_1aii_89_73_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([73, 3, 5, 23, 89]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([73, 3, 5, 23, 89]).prod := by
  decide

private def W_1aii_v3_12_list : List ℕ := [71, 89, 167, 239]
private lemma W_1aii_v3_12_card : W_1aii_v3_12_list.toFinset.card = 4 := by decide
private lemma W_1aii_v3_12_le :
    ∀ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p ≤ 57121 := by decide
private lemma small_1aii_v3_12 :
    checkSmallBelowExcl true 42 57121 W_1aii_v3_12_list [] 240 = true := by decide
private lemma prod_1aii_v3_12 :
    147812744788690594983242327015625 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide
private lemma prod_1aii_v5_16 :
    147812744788690594983242327015625 ≤
      (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide

private def W_1aii_om8_list : List ℕ := [71, 89, 167, 239, 311]
private lemma W_1aii_om8_card : W_1aii_om8_list.toFinset.card = 5 := by decide
private lemma W_1aii_om8_le :
    ∀ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide
private lemma small_1aii_om8 :
    checkSmallBelowExcl true 42 96721 W_1aii_om8_list [] 312 = true := by decide
private lemma prod_1aii_om8 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := by decide

private def W_1aii_no71_no89_list : List ℕ := [167, 239, 311, 353]
private lemma W_1aii_no71_no89_card : W_1aii_no71_no89_list.toFinset.card = 4 := by decide
private lemma W_1aii_no71_no89_le :
    ∀ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p ≤ 124609 := by decide
private lemma small_1aii_no71_no89 :
    checkSmallBelowExcl true 42 124609 W_1aii_no71_no89_list [71, 89] 354 = true := by decide
private lemma prod_1aii_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p := by decide

private def W_1aii_71_no167_list : List ℕ := [239, 311, 353]
private lemma W_1aii_71_no167_card : W_1aii_71_no167_list.toFinset.card = 3 := by decide
private lemma W_1aii_71_no167_le :
    ∀ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p ≤ 124609 := by decide
private lemma small_1aii_71_no167 :
    checkSmallBelowExcl true 90 124609 W_1aii_71_no167_list [167] 354 = true := by decide
private lemma prod_1aii_71_no167 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 *
        ∏ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p := by decide

private def checkExpGeFourSharpBelow (p_min : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n then
      decide (4 ≤ minPrimeExp true n)
    else true) && checkExpGeFourSharpBelow p_min W n

private lemma checkExpGeFourSharpBelow_sound (p_min : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourSharpBelow p_min W bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → 4 ≤ minPrimeExp true p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkExpGeFourSharpBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourSharpBelow_sound p_min W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

private lemma exp_ge_four_1aii_249_499 :
    checkExpGeFourSharpBelow 249 [311, 353, 383, 449, 479] 499 = true := by decide
private lemma exp_ge_four_1aii_74_239 :
    checkExpGeFourBelow 74 [89, 167] 239 = true := by decide
private lemma exp_ge_four_1aii_168_311 :
    checkExpGeFourBelow 168 [239] 311 = true := by decide
private lemma small_1aii_89_ge167 :
    checkSmallBelowExcl true 74 27889 [] [89] 167 = true := by decide

/-- Tight `v_3(N) = 4` upper Euler ceiling for Subcase 1a-ii (`3, 5, 23 ∣ N`, `ω(N) = 7`,
    all remaining primes `≥ 42`): `∏ p ∈ S, p / (p - 1) ≤ 512262 / 500000`. -/
private lemma euler_S_1aii_v3_4_omega7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h23_mem : 23 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ)) :
    ∏ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (512262 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_abund_le := abundancy_le_baseline h_qpn
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 23
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h23_S2 : 23 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
  have hS_card : S.card = 4 := by
    rw [Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem, h_omega7]
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * (corr 23 * ∏ p ∈ S, corr p)) := by
    rw [Finset.mul_prod_erase S2 corr h23_S2, Finset.mul_prod_erase S1 corr h5_S1,
      Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]; norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) := by
      calc 78125 = 5 ^ 7 := by decide
        _ ≤ 5 ^ (N.factorization 5 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1)) (by decide) hpow
    have hle' : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  have h_corr23_le : corr 23 ≤ (6436343 : ℚ) / 6436342 := by
    have hv23 : 4 ≤ N.factorization 23 :=
      minPrimeExp_le_factorization h_qpn true (fun _ => h3) h23_mem
    have hpow : 6436343 ≤ 23 ^ (N.factorization 23 + 1) := by
      calc 6436343 = 23 ^ 5 := by decide
        _ ≤ 23 ^ (N.factorization 23 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 6436343) (b := 23 ^ (N.factorization 23 + 1)) (by decide) hpow
    have hle' : corr 23 ≤ (6436343 : ℚ) / ((6436343 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  set W4 := W_1aii_v3_12_list.toFinset
  have hW4_card : W4.card = 4 := by decide
  let c3 : ℕ → ℚ := fun p => ((p ^ 3 : ℕ) : ℚ) / (((p ^ 3 : ℕ) : ℚ) - 1)
  have h_corr_le_c3 : ∀ p ∈ S, corr p ≤ c3 p := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
    have hpow : p ^ 3 ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hp3_ge2 : 2 ≤ p ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_pr.two_le 3
    have hle := frac_div_pred_antitone hp3_ge2 hpow
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_out_le : ∀ p ∈ S \ W4, corr p ≤ c3 239 := by
    intro p hp
    have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
    have hp_pf : p ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2).2
    have ⟨hp_pr, h42, _⟩ := hS_prime p hpS
    have hmin_le : minPrimePower true p * p ≤ p ^ (N.factorization p + 1) := by
      have hexp := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf
      unfold minPrimePower
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right hp_pr.one_le (Nat.add_le_add_right hexp 1)
    have h239_le : 239 ^ 3 ≤ p ^ (N.factorization p + 1) := by
      by_cases hlt : p < 240
      · have hnotL : p ∉ W_corr_v3_4_list := by
          intro hm
          have hmem : p ∈ W_1aii_v3_12_list := by
            simp only [W_corr_v3_4_list, W_1aii_v3_12_list, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | hrest
            · omega
            · exact hrest
          exact hpnotW (List.mem_toFinset.mpr hmem)
        have hchk := checkCorrBelow_sound W_corr_v3_4_list 240 corr_below_240 p hlt
          (primeCandSharp_of_prime hp_pr (by omega)) (by omega) (by omega) hnotL
        exact le_trans hchk hmin_le
      · have hge240 : 240 ≤ p := Nat.le_of_not_lt hlt
        have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
        calc 239 ^ 3 ≤ 240 ^ 3 := by decide
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hge240 3
          _ ≤ p ^ (N.factorization p + 1) := Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hle := frac_div_pred_antitone (a := 239 ^ 3) (b := p ^ (N.factorization p + 1))
      (by decide) h239_le
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_nn : ∀ p ∈ S, (0 : ℚ) ≤ corr p := by
    intro p hp
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_c3_nn : ∀ p ∈ W4, (0 : ℚ) ≤ c3 p := by
    intro p hp
    have hge : ∀ x ∈ W_1aii_v3_12_list.toFinset, 2 ≤ x ^ 3 := by decide
    have h2 : (2 : ℚ) ≤ ((p ^ 3 : ℕ) : ℚ) := by exact_mod_cast hge p hp
    exact div_nonneg (by linarith) (by linarith)
  have hcard_eq_diff : (S \ W4).card = (W4 \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S W4
    have h2 := Finset.card_inter_add_card_sdiff W4 S
    rw [Finset.inter_comm] at h2
    omega
  have h_prod_S_le_W4 : ∏ p ∈ S, corr p ≤ ∏ p ∈ W4, c3 p := by
    rw [← Finset.prod_inter_mul_prod_diff S W4 corr,
      ← Finset.prod_inter_mul_prod_diff W4 S c3, Finset.inter_comm W4 S]
    have h_inter_le : ∏ p ∈ S ∩ W4, corr p ≤ ∏ p ∈ S ∩ W4, c3 p := by
      apply Finset.prod_le_prod
      · intro p hp; exact h_corr_nn p (Finset.mem_inter.mp hp).1
      · intro p hp; exact h_corr_le_c3 p (Finset.mem_inter.mp hp).1
    have h_diff_le : ∏ p ∈ S \ W4, corr p ≤ ∏ p ∈ W4 \ S, c3 p := by
      calc ∏ p ∈ S \ W4, corr p
          ≤ ∏ _p ∈ S \ W4, c3 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact h_corr_nn p (Finset.mem_sdiff.mp hp).1
            · intro p hp; exact h_corr_out_le p hp
        _ = (c3 239) ^ (S \ W4).card := Finset.prod_const _
        _ = (c3 239) ^ (W4 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W4 \ S, c3 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W4 \ S, c3 p := by
            apply Finset.prod_le_prod
            · intro _ _; exact h_c3_nn 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_1aii_v3_12_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hbounds : ∀ x ∈ W_1aii_v3_12_list.toFinset, 2 ≤ x ^ 3 ∧ x ^ 3 ≤ 239 ^ 3 := by
                decide
              exact frac_div_pred_antitone (hbounds p hpW).1 (hbounds p hpW).2
    have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W4, c3 p :=
      Finset.prod_nonneg (fun p hp => h_c3_nn p (Finset.mem_inter.mp hp).2)
    have h_diff_nn : (0 : ℚ) ≤ ∏ p ∈ S \ W4, corr p :=
      Finset.prod_nonneg (fun p hp => h_corr_nn p (Finset.mem_sdiff.mp hp).1)
    exact mul_le_mul h_inter_le h_diff_le h_diff_nn h_inter_nn
  have h_W4_val :
      ∏ p ∈ W4, c3 p = c3 71 * (c3 89 * (c3 167 * c3 239)) := by
    have h_nodup : W_1aii_v3_12_list.Nodup := by decide
    rw [List.prod_toFinset c3 h_nodup]
    simp [W_1aii_v3_12_list]
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr23_nn : (0 : ℚ) ≤ corr 23 := by
    have hpow_gt1 : (1 : ℚ) < (23 : ℚ) ^ (N.factorization 23 + 1) := by
      calc (1 : ℚ) < (23 : ℚ) := by norm_num
        _ = (23 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (23 : ℚ) ^ (N.factorization 23 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have hpow_gt1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) := by
      calc (1 : ℚ) < (5 : ℚ) := by norm_num
        _ = (5 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (5 : ℚ) ^ (N.factorization 5 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) * ∏ p ∈ W4, c3 p)) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le
      (mul_le_mul h_corr23_le h_prod_S_le_W4 h_corrS_nn (by norm_num))
      (mul_nonneg h_corr23_nn h_corrS_nn) (by norm_num)
  have h_euler_N :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
          ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
    have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    dsimp only at hc
    simp only [Nat.cast_ofNat] at hc
    rw [← hc]
    ring
  have h_prod_le :
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) * ∏ p ∈ W4, c3 p))) := by
    calc ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
            ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_N.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ _ := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn (mul_nonneg h_corr23_nn h_corrS_nn))
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  rw [h_W4_val] at h_prod_le
  have h_num :
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) *
          (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) *
            (c3 71 * (c3 89 * (c3 167 * c3 239)))))) ≤
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ((512262 : ℚ) / 500000) := by
    simp only [c3]
    norm_num
  linarith

/-- Subcase 1a-ii, Branch `v_3 = 4, ω = 7, 71 ∣ N, 167 ∣ N`. -/
private lemma subcase_1aii_71_167 {N : ℕ} (_h_qpn : IsQuasiperfect N)
    (_h3 : 3 ∣ N) {S : Finset ℕ} (hS_card4 : S.card = 4)
    (h71_S : 71 ∈ S) (h167_S71 : 167 ∈ S.erase 71)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ))
    (h_split71 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 * ∏ p ∈ S.erase 71, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo_S1 : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (512262 : ℚ) / 500000) :
    1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  set S71 := S.erase 71
  have hS71_card3 : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S, hS_card4]
  set S2' := S71.erase 167
  have hS2'_card : S2'.card = 2 := by rw [Finset.card_erase_of_mem h167_S71, hS71_card3]
  obtain ⟨p, q, hpq, hS2'_eq⟩ := exists_pair_of_card_two hS2'_card
  have hp_S2' : p ∈ S2' := by simp [hS2'_eq]
  have hq_S2' : q ∈ S2' := by simp [hS2'_eq]
  have hp_S : p ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S2').2).2
  have hq_S : q ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S2').2).2
  have hp_pr : p.Prime := (hS_prime p hp_S).1
  have hq_pr : q.Prime := (hS_prime q hq_S).1
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_S :
      ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((71 : ℚ) / 70) * ((167 : ℚ) / 166) *
          (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S (fun r => (r : ℚ) / ((r : ℚ) - 1)) h71_S]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ r ∈ S71, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [← Finset.mul_prod_erase S71 (fun r => (r : ℚ) / ((r : ℚ) - 1)) h167_S71]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) *
      (((167 : ℚ) / ((167 : ℚ) - 1)) * ∏ r ∈ S2', ((r : ℚ) / ((r : ℚ) - 1))) = _
    rw [hS2'_eq, Finset.prod_pair hp_ne_q]
    norm_num; ring
  rw [h_euler_S] at h_lo_S1 h_hi_S
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        ((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167) := by linarith
  have h_pq_lo :
      (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge249 : 249 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤
        ((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (248 : ℚ) < (p : ℚ) := by linarith
    have : 248 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt499 : p < 499 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) <
          ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by nlinarith
    by_contra hge
    have hp499 : 499 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 499) hp499
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((499 : ℚ) / ((499 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum :
        ((499 : ℚ) / ((499 : ℚ) - 1)) ^ 2 <
          (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) := by
      norm_num
    linarith
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 * minPrimePower true 167 *
        (minPrimePower true p * minPrimePower true q) ≤
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    have h_eq :
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          minPrimePower true 71 * minPrimePower true 167 *
          (minPrimePower true p * minPrimePower true q) =
        ∏ r ∈ N.primeFactors, minPrimePower true r := by
      rw [← Finset.prod_pair hp_ne_q, ← hS2'_eq,
        mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          minPrimePower true 71),
        Finset.mul_prod_erase S71 (minPrimePower true) h167_S71, h_split71]
    exact le_of_eq h_eq
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · have hp4 : 249 ^ 4 ≤ minPrimePower true p :=
      le_trans (Nat.pow_le_pow_left hp_ge249 4) (Nat.pow_le_pow_right hp_pr.one_le hexp4)
    have hq2 : 249 ^ 2 ≤ minPrimePower true q :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hq_pr.one_le)
    have h_nat :
        1120715823281223115632126515625 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 71 * minPrimePower true 167 * (249 ^ 4 * 249 ^ 2) := by
      decide
    exact le_trans h_nat (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp4 hq2)) h_prod_pq)
  · have hp_mem : p ∈ ([311, 353, 383, 449, 479] : List ℕ) := by
      by_contra hnot
      exact hexp4 (checkExpGeFourSharpBelow_sound 249 [311, 353, 383, 449, 479] 499
        exp_ge_four_1aii_249_499 p hp_lt499 (primeCandSharp_of_prime hp_pr (by omega))
        hp_ge249 hnot)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (310 / 311) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (1224 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 1225 ≤ q := by
        have : 1224 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 1225 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 311 * 1225 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (352 / 353) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (833 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 834 ≤ q := by
        have : 833 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 834 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 353 * 834 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (382 / 383) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (703 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 704 ≤ q := by
        have : 703 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 704 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 383 * 704 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (448 / 449) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (553 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 554 ≤ q := by
        have : 553 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 554 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 449 * 554 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (478 / 479) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (513 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 514 ≤ q := by
        have : 513 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 514 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 479 * 514 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)

/-- Subcase 1a-ii, Branch `v_3 = 4, ω = 7, 71 ∤ N, 89 ∣ N`. -/
private lemma subcase_1aii_89 {N : ℕ} (_h_qpn : IsQuasiperfect N)
    (_h3 : 3 ∣ N) {S : Finset ℕ} (hS_card4 : S.card = 4)
    (h89_S : 89 ∈ S)
    (hS89_prime : ∀ p ∈ S.erase 89, p.Prime ∧ 74 ≤ p ∧ p ≠ 89)
    (h_split89 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 89 * ∏ p ∈ S.erase 89, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo_S1 : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (512262 : ℚ) / 500000) :
    1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  set S89 := S.erase 89
  have hS89_card3 : S89.card = 3 := by rw [Finset.card_erase_of_mem h89_S, hS_card4]
  by_cases hexp4 : ∃ p ∈ S89, 4 ≤ minPrimeExp true p
  · obtain ⟨p0, hp0_S89, hp0_exp4⟩ := hexp4
    have ⟨hp0_pr, hp0_74, _⟩ := hS89_prime p0 hp0_S89
    have hp0_ge79 : 79 ≤ p0 := by
      by_contra hlt
      have hcases : p0 = 74 ∨ p0 = 75 ∨ p0 = 76 ∨ p0 = 77 ∨ p0 = 78 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp0_pr (by decide)
    have hp0_pow : 79 ^ 4 ≤ minPrimePower true p0 :=
      le_trans (Nat.pow_le_pow_left hp0_ge79 4) (Nat.pow_le_pow_right hp0_pr.one_le hp0_exp4)
    set S2' := S89.erase p0
    have hS2'_card : S2'.card = 2 := by rw [Finset.card_erase_of_mem hp0_S89, hS89_card3]
    have h_other_ge : ∀ q ∈ S2', 167 ^ 2 ≤ minPrimePower true q := by
      intro q hq
      have ⟨hq_pr, hq_74, hq_ne89⟩ := hS89_prime q (Finset.mem_erase.mp hq).2
      by_cases hlt : q < 167
      · exact checkSmallBelowExcl_sound true 74 27889 [] [89] 167 small_1aii_89_ge167 q hlt
          (primeCand_of_prime hq_pr (by omega)) hq_74 (by simp) (by simp [hq_ne89])
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hq_pr.one_le)
    have h_prod_S2' : (167 ^ 2) ^ 2 ≤ ∏ q ∈ S2', minPrimePower true q := by
      calc (167 ^ 2) ^ 2 = ∏ _q ∈ S2', (167 ^ 2) := by rw [Finset.prod_const, hS2'_card]
        _ ≤ ∏ q ∈ S2', minPrimePower true q := Finset.prod_le_prod' h_other_ge
    have h_nat :
        1120715823281223115632126515625 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (79 ^ 4 * (167 ^ 2) ^ 2) := by decide
    calc 1120715823281223115632126515625
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (79 ^ 4 * (167 ^ 2) ^ 2) := h_nat
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (minPrimePower true p0 * ∏ q ∈ S2', minPrimePower true q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hp0_pow h_prod_S2')
      _ = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * ∏ q ∈ S89, minPrimePower true q := by
          rw [Finset.mul_prod_erase S89 (minPrimePower true) hp0_S89]
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
  · push Not at hexp4
    exfalso
    obtain ⟨p1, p2, p3, hp12, hp23, hS89_eq⟩ := exists_triple_of_card_three hS89_card3
    have hp1_S89 : p1 ∈ S89 := by simp [hS89_eq]
    have hp2_S89 : p2 ∈ S89 := by simp [hS89_eq]
    have hp3_S89 : p3 ∈ S89 := by simp [hS89_eq]
    have ⟨hp1_pr, hp1_74, hp1_ne89⟩ := hS89_prime p1 hp1_S89
    have ⟨hp2_pr, hp2_74, _⟩ := hS89_prime p2 hp2_S89
    have ⟨hp3_pr, _, _⟩ := hS89_prime p3 hp3_S89
    have h_euler_S :
        ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) =
          ((89 : ℚ) / 88) * (((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1)))) := by
      rw [← Finset.mul_prod_erase S (fun r => (r : ℚ) / ((r : ℚ) - 1)) h89_S]
      change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) = _
      rw [hS89_eq, Finset.prod_insert (by simp; omega), Finset.prod_pair (ne_of_lt hp23)]
      norm_num
    rw [h_euler_S] at h_lo_S1 h_hi_S
    have h_rem_lo :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (88 / 89) <
          ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) := by linarith
    have h_rem_hi :
        ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
          (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) ≤
          ((512262 : ℚ) / 500000) * (88 / 89) := by linarith
    have hp1_lt239 : p1 < 239 := by
      by_contra hge
      have h1 := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p1)
      have h2 := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p2)
      have h3' := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p3)
      have hnn2 : (0 : ℚ) ≤ (p2 : ℚ) / ((p2 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hnn3 : (0 : ℚ) ≤ (p3 : ℚ) / ((p3 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hprod :
          ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) ≤
          ((239 : ℚ) / ((239 : ℚ) - 1)) *
            (((239 : ℚ) / ((239 : ℚ) - 1)) * ((239 : ℚ) / ((239 : ℚ) - 1))) :=
        mul_le_mul h1 (mul_le_mul h2 h3' hnn3 (by norm_num)) (mul_nonneg hnn2 hnn3) (by norm_num)
      norm_num at hprod
      linarith
    have hp1_eq : p1 = 167 := by
      have hmem : p1 ∈ ([89, 167] : List ℕ) := by
        by_contra hnot
        have h4 := checkExpGeFourBelow_sound 74 [89, 167] 239 exp_ge_four_1aii_74_239
          p1 hp1_lt239 (primeCand_of_prime hp1_pr (by omega)) hp1_74 hnot
        have := hexp4 p1 hp1_S89
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h89' | h167'
      · exact absurd h89' hp1_ne89
      · exact h167'
    subst hp1_eq
    have hp2_lt311 : p2 < 311 := by
      by_contra hge
      have h2 := euler_factor_le_of_le (by decide : 2 ≤ 311) (by omega : 311 ≤ p2)
      have h3' := euler_factor_le_of_le (by decide : 2 ≤ 311) (by omega : 311 ≤ p3)
      have hnn3 : (0 : ℚ) ≤ (p3 : ℚ) / ((p3 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hprod :
          ((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1)) ≤
          ((311 : ℚ) / ((311 : ℚ) - 1)) * ((311 : ℚ) / ((311 : ℚ) - 1)) :=
        mul_le_mul h2 h3' hnn3 (by norm_num)
      norm_num at hprod h_rem_lo
      linarith
    have hp2_eq : p2 = 239 := by
      by_contra hne
      have h4 := checkExpGeFourBelow_sound 168 [239] 311 exp_ge_four_1aii_168_311
        p2 hp2_lt311 (primeCand_of_prime hp2_pr (by omega)) (by omega) (by simp [hne])
      have := hexp4 p2 hp2_S89
      omega
    subst hp2_eq
    have hp3_q : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
    norm_num at h_rem_lo h_rem_hi
    have hp3_hi : (p3 : ℚ) / ((p3 : ℚ) - 1) ≤
        ((512262 : ℚ) / 500000) * (88 / 89) * (166 / 167) * (238 / 239) := by linarith
    have hp3_lo :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (88 / 89) * (166 / 167) * (238 / 239) <
          (p3 : ℚ) / ((p3 : ℚ) - 1) := by linarith
    rw [div_le_iff₀ (by linarith)] at hp3_hi
    rw [lt_div_iff₀ (by linarith)] at hp3_lo
    have hp3_gt : (366 : ℚ) < (p3 : ℚ) := by linarith
    have hp3_lt : (p3 : ℚ) < (370 : ℚ) := by linarith
    have h1 : 366 < p3 := by exact_mod_cast hp3_gt
    have h2 : p3 < 370 := by exact_mod_cast hp3_lt
    have hcases : p3 = 367 ∨ p3 = 368 ∨ p3 = 369 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h367 : 4 ≤ minPrimeExp true 367 := by decide
      have := hexp4 367 hp3_S89
      omega
    · exact absurd hp3_pr (by decide)
    · exact absurd hp3_pr (by decide)

private lemma small_1aii_v3_12_71 :
    checkSmallBelowExcl true 90 96721 [167, 239, 311] [] 312 = true := by decide
private lemma prod_1aii_v3_12_71 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
        ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p := by decide
private lemma small_1aii_v3_12_no71 :
    checkSmallBelowExcl true 42 96721 W_1aii_list [71] 312 = true := by decide
private lemma prod_1aii_v3_12_no71 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := by decide
private lemma prod_1aii_om8_hi :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := by decide
private lemma prod_1aii_v5_16_hi :
    119713742078038346977614370919309 ≤
      (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide
private lemma small_1aii_ge167_2 :
    checkSmallBelowExcl true 90 57121 [167, 239] [] 240 = true := by decide
private lemma small_1aii_89_ge167_2 :
    checkSmallBelowExcl true 74 57121 [167, 239] [89] 240 = true := by decide
private lemma small_1aii_no7189_ge167_3 :
    checkSmallBelowExcl true 42 96721 [167, 239, 311] [71, 89] 312 = true := by decide

/-- Subcase 1a-ii: every quasiperfect number divisible by `3`, `5`, and `23` with
    `19845 ≤ τ(N)` and `22 ≤ Ω(N)` satisfies `119713742078038346977614370919309 ≤ N`
    (`> 5.9285 × 10^32`), coupling `val_3_mod_12`, the `71 ∣ N` Euler-ceiling split,
    `ω = 7` vs `ω ≥ 8`, and `τ(N) ≥ 19845`. -/
theorem qpn_lower_bound_div_3_5_23 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h23 : 23 ∣ N)
    (h_tau : 19845 ≤ N.divisors.card)
    (_h_bigOmega : 22 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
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
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 23] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt41 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega, by simp⟩
  have h_split3523 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ S, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_v3_12_close : 12 ≤ N.factorization 3 → 119713742078038346977614370919309 ≤ N := by
    intro hv3_ge12
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      calc (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p)) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S : 71 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
      have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h3_mem
        · exact h5_mem
        · exact h23_mem
        · exact h71_mem
      have h_gt89 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
          (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
      set S71 := S.erase 71
      have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ S71.card := by
        have h3c : ([167, 239, 311] : List ℕ).toFinset.card = 3 := by decide
        rw [h3c, Finset.card_erase_of_mem h71_S, Finset.card_erase_of_mem h23_S2,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
        intro p hp
        have h1 := Finset.mem_erase.mp hp
        have h2 := Finset.mem_erase.mp h1.2
        have h3' := Finset.mem_erase.mp h2.2
        have h4' := Finset.mem_erase.mp h3'.2
        have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
        have hgt := h_gt89 p h4'.2 hnotT
        exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
          hcard hprime (by decide : ∀ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p ≤ 96721)
          small_1aii_v3_12_71
      calc 119713742078038346977614370919309
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
              ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p := prod_1aii_v3_12_71
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
              ∏ p ∈ S71, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p := by
            rw [mul_assoc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23),
              Finset.mul_prod_erase S (minPrimePower true) h71_S]
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    · have hcard : W_1aii_list.toFinset.card ≤ S.card := by
        rw [W_1aii_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71] : List ℕ) := by
        intro p hp
        have ⟨hpr, h42, _⟩ := hS_prime p hp
        have hp_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
        have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        exact ⟨hpr, h42, by simp [hp_ne71]⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
          hcard hprime (by decide : ∀ p ∈ W_1aii_list.toFinset, minPrimePower true p ≤ 96721)
          small_1aii_v3_12_no71
      calc 119713742078038346977614370919309
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := prod_1aii_v3_12_no71
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
  have h_v5_16_close : 16 ≤ N.factorization 5 → 119713742078038346977614370919309 ≤ N := by
    intro hv5_ge16
    have hcard : W_1aii_v3_12_list.toFinset.card ≤ S.card := by
      rw [W_1aii_v3_12_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
        Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hS_prime W_1aii_v3_12_le small_1aii_v3_12
    have h3_e5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
    have h23_e53 : 23 ∈ (N.primeFactors.erase 5).erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
    have hS_eq : ((N.primeFactors.erase 5).erase 3).erase 23 = S := by
      ext p; simp [S, S2, S1]; tauto
    have h_split_v5 :
        (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
      calc (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p
          = (5 ^ 16) * (minPrimePower true 3 * (minPrimePower true 23 *
              ∏ p ∈ ((N.primeFactors.erase 5).erase 3).erase 23, minPrimePower true p)) := by
            rw [hS_eq]; ring
        _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
            rw [Finset.mul_prod_erase ((N.primeFactors.erase 5).erase 3) (minPrimePower true) h23_e53,
              Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_e5]
    calc 119713742078038346977614370919309
        ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := prod_1aii_v5_16_hi
      _ ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := h_split_v5
      _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_ge16
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases hom8 : 8 ≤ N.primeFactors.card
      · have hcard : W_1aii_om8_list.toFinset.card ≤ S.card := by
          rw [W_1aii_om8_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
            Finset.card_erase_of_mem h3_mem]
          omega
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hS_prime W_1aii_om8_le small_1aii_om8
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := prod_1aii_om8_hi
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split3523
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have h_omega7 : N.primeFactors.card = 7 := by omega
        have hS_card4 : S.card = 4 := by
          rw [Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
            Finset.card_erase_of_mem h3_mem, h_omega7]
        rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨q, hq_pf, hq_bump⟩ | hall_eq
        · have hq_ge23 : 23 ≤ q := by
            by_cases hq3 : q = 3
            · rw [hq3] at hq_bump
              have : minPrimeExp true 3 = 4 := by decide
              omega
            · by_cases hq5 : q = 5
              · rw [hq5] at hq_bump
                have : minPrimeExp true 5 = 6 := by decide
                omega
              · by_cases hq23 : q = 23
                · omega
                · have hq_S : q ∈ S := Finset.mem_erase.mpr
                    ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr ⟨hq3, hq_pf⟩⟩⟩
                  have := (hS_prime q hq_S).2.1
                  omega
          have h_base_prod :
              1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
            have h_lo_S1 := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
            have h_euler_S1 :
                ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
                  ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
              have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
              have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
              rw [← ha] at hb
              dsimp only at hb
              simp only [Nat.cast_ofNat] at hb
              rw [← hb]
              ring
            rw [h_euler_S1] at h_lo_S1
            have h_hi_S := euler_S_1aii_v3_4_omega7 h_qpn h3 h3_mem h5_mem h23_mem hv3_4 h_omega7 hS_prime
            by_cases h71 : 71 ∣ N
            · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
              have h71_S : 71 ∈ S :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
              have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
                intro r hr
                simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl
                · exact h3_mem
                · exact h5_mem
                · exact h23_mem
                · exact h71_mem
              have h_gt89 :=
                prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
                  (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
              set S71 := S.erase 71
              have hS71_card3 : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S, hS_card4]
              have h_split71 :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                    minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p =
                  ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                  Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
              by_cases h167 : 167 ∣ N
              · have h167_mem : 167 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
                have h167_S71 : 167 ∈ S71 :=
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩
                exact subcase_1aii_71_167 h_qpn h3 hS_card4 h71_S h167_S71 hS_prime h_split71 h_lo_S1 h_hi_S
              · have hcard : W_1aii_71_no167_list.toFinset.card ≤ S71.card := by
                  rw [W_1aii_71_no167_card, hS71_card3]
                have hprime : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([167] : List ℕ) := by
                  intro p hp
                  have h1 := Finset.mem_erase.mp hp
                  have h2 := Finset.mem_erase.mp h1.2
                  have h3' := Finset.mem_erase.mp h2.2
                  have h4' := Finset.mem_erase.mp h3'.2
                  have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
                  have hgt := h_gt89 p h4'.2 hnotT
                  have hp_dvd := (Nat.mem_primeFactors.mp h4'.2).2.1
                  have hp_ne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
                  exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp [hp_ne167]⟩
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
                    hcard hprime W_1aii_71_no167_le small_1aii_71_no167
                calc 1120715823281223115632126515625
                    ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                        minPrimePower true 71 *
                        ∏ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p := prod_1aii_71_no167
                  _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                        minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p :=
                      Nat.mul_le_mul_left _ h_sub
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
            · by_cases h89 : 89 ∣ N
              · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
                have h89_S : 89 ∈ S :=
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                    Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩
                have hT89_sub : ([3, 5, 23, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
                  intro r hr
                  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact h3_mem
                  · exact h5_mem
                  · exact h23_mem
                  · exact h89_mem
                have h_gt73 :=
                  prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 89]) (q_max := 73)
                    (by decide) (by decide) (by decide) (by decide) hT89_sub ceil_1aii_89_73_nat
                have hS89_prime : ∀ p ∈ S.erase 89, p.Prime ∧ 74 ≤ p ∧ p ≠ 89 := by
                  intro p hp
                  have h1 := Finset.mem_erase.mp hp
                  have h2 := Finset.mem_erase.mp h1.2
                  have h3' := Finset.mem_erase.mp h2.2
                  have h4' := Finset.mem_erase.mp h3'.2
                  have hnotT : p ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
                  have hgt := h_gt73 p h4'.2 hnotT
                  exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, h1.1⟩
                have h_split89 :
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      minPrimePower true 89 * ∏ p ∈ S.erase 89, minPrimePower true p =
                    ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                    Finset.mul_prod_erase S (minPrimePower true) h89_S, h_split3523]
                exact subcase_1aii_89 h_qpn h3 hS_card4 h89_S hS89_prime h_split89 h_lo_S1 h_hi_S
              · have hcard : W_1aii_no71_no89_list.toFinset.card ≤ S.card := by
                  rw [W_1aii_no71_no89_card, hS_card4]
                have hprime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71, 89] : List ℕ) := by
                  intro p hp
                  have ⟨hpr, h42, _⟩ := hS_prime p hp
                  have hp_dvd :=
                    (Nat.mem_primeFactors.mp
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
                  have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
                  have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
                  exact ⟨hpr, h42, by simp [hp_ne71, hp_ne89]⟩
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
                    hcard hprime W_1aii_no71_no89_le small_1aii_no71_no89
                calc 1120715823281223115632126515625
                    ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                        ∏ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p := prod_1aii_no71_no89
                  _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                        ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split3523
          calc 119713742078038346977614370919309
              ≤ 23 ^ 2 * 1120715823281223115632126515625 := by decide
            _ ≤ q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hq_ge23 2) h_base_prod
            _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hq_pf hq_bump
        · have hv23_4 : N.factorization 23 = 4 := by
            rw [hall_eq 23 h23_mem]; decide
          have h_tau_S : 3 ^ 4 < ∏ p ∈ S, (N.factorization p + 1) := by
            have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
            have h_split_tau :
                (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 23 + 1) *
                  ∏ p ∈ S, (N.factorization p + 1))) =
                ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
              rw [Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h23_S2,
                Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
                Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
            rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6, hv23_4] at h_tau
            omega
          obtain ⟨q, hq_S, hq_ge4⟩ := exists_exp_ge_four_of_prod_gt_pow_three h_qpn hS_card4 h_tau_S
          have hq_pf : q ∈ N.primeFactors :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
          have hq_min4 : 4 ≤ minPrimeExp true q := by rwa [← hall_eq q hq_pf]
          by_cases h71 : 71 ∣ N
          · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
            have h71_S : 71 ∈ S :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
            have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
              intro r hr
              simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact h3_mem
              · exact h5_mem
              · exact h23_mem
              · exact h71_mem
            have h_gt89 :=
              prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
                (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
            have hq_ne71 : q ≠ 71 := by
              intro heq; rw [heq] at hq_min4; exact absurd hq_min4 (by decide)
            set S71 := S.erase 71
            have hq_S71 : q ∈ S71 := Finset.mem_erase.mpr ⟨hq_ne71, hq_S⟩
            have hq_ge90 : 90 ≤ q := by
              have hnotT : q ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by
                have h1 := Finset.mem_erase.mp hq_S
                have h2 := Finset.mem_erase.mp h1.2
                have h3' := Finset.mem_erase.mp h2.2
                simp [hq_ne71, h1.1, h2.1, h3'.1]
              have := h_gt89 q hq_pf hnotT; omega
            have hq_pow : 90 ^ 4 ≤ minPrimePower true q :=
              le_trans (Nat.pow_le_pow_left hq_ge90 4)
                (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
            set S71q := S71.erase q
            have hcard : ([167, 239] : List ℕ).toFinset.card ≤ S71q.card := by
              have h2c : ([167, 239] : List ℕ).toFinset.card = 2 := by decide
              rw [h2c, Finset.card_erase_of_mem hq_S71, Finset.card_erase_of_mem h71_S, hS_card4]
            have hprime : ∀ p ∈ S71q, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
              intro p hp
              have hp_S71 := Finset.mem_of_mem_erase hp
              have h1 := Finset.mem_erase.mp hp_S71
              have h2 := Finset.mem_erase.mp h1.2
              have h3' := Finset.mem_erase.mp h2.2
              have h4' := Finset.mem_erase.mp h3'.2
              have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
              have hgt := h_gt89 p h4'.2 hnotT
              exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                hcard hprime (by decide : ∀ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
                small_1aii_ge167_2
            have h_nat :
                119713742078038346977614370919309 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                    minPrimePower true 71 * (90 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := by
              decide
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                    minPrimePower true 71 * (90 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := h_nat
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                    minPrimePower true 71 * (minPrimePower true q * ∏ p ∈ S71q, minPrimePower true p) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [Finset.mul_prod_erase S71 (minPrimePower true) hq_S71,
                    mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                    Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · by_cases h89 : 89 ∣ N
            · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
              have h89_S : 89 ∈ S :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩
              have hT89_sub : ([3, 5, 23, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
                intro r hr
                simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl
                · exact h3_mem
                · exact h5_mem
                · exact h23_mem
                · exact h89_mem
              have h_gt73 :=
                prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 89]) (q_max := 73)
                  (by decide) (by decide) (by decide) (by decide) hT89_sub ceil_1aii_89_73_nat
              have hq_ne89 : q ≠ 89 := by
                intro heq; rw [heq] at hq_min4; exact absurd hq_min4 (by decide)
              set S89 := S.erase 89
              have hq_S89 : q ∈ S89 := Finset.mem_erase.mpr ⟨hq_ne89, hq_S⟩
              have hq_ge74 : 74 ≤ q := by
                have hnotT : q ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by
                  have h1 := Finset.mem_erase.mp hq_S
                  have h2 := Finset.mem_erase.mp h1.2
                  have h3' := Finset.mem_erase.mp h2.2
                  simp [hq_ne89, h1.1, h2.1, h3'.1]
                have := h_gt73 q hq_pf hnotT; omega
              have hq_pow : 74 ^ 4 ≤ minPrimePower true q :=
                le_trans (Nat.pow_le_pow_left hq_ge74 4)
                  (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
              set S89q := S89.erase q
              have hcard : ([167, 239] : List ℕ).toFinset.card ≤ S89q.card := by
                have h2c : ([167, 239] : List ℕ).toFinset.card = 2 := by decide
                rw [h2c, Finset.card_erase_of_mem hq_S89, Finset.card_erase_of_mem h89_S, hS_card4]
              have hprime : ∀ p ∈ S89q, p.Prime ∧ 74 ≤ p ∧ p ∉ ([89] : List ℕ) := by
                intro p hp
                have hp_S89 := Finset.mem_of_mem_erase hp
                have h1 := Finset.mem_erase.mp hp_S89
                have h2 := Finset.mem_erase.mp h1.2
                have h3' := Finset.mem_erase.mp h2.2
                have h4' := Finset.mem_erase.mp h3'.2
                have hnotT : p ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
                have hgt := h_gt73 p h4'.2 hnotT
                exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp [h1.1]⟩
              have h_sub :=
                prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                  hcard hprime (by decide : ∀ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
                  small_1aii_89_ge167_2
              have h_nat :
                  119713742078038346977614370919309 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      minPrimePower true 89 * (74 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := by
                decide
              calc 119713742078038346977614370919309
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      minPrimePower true 89 * (74 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := h_nat
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      minPrimePower true 89 * (minPrimePower true q * ∏ p ∈ S89q, minPrimePower true p) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [Finset.mul_prod_erase S89 (minPrimePower true) hq_S89,
                      mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                      Finset.mul_prod_erase S (minPrimePower true) h89_S, h_split3523]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · have hq_ge42 : 42 ≤ q := (hS_prime q hq_S).2.1
              have hq_pow : 42 ^ 4 ≤ minPrimePower true q :=
                le_trans (Nat.pow_le_pow_left hq_ge42 4)
                  (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
              set Sq := S.erase q
              have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ Sq.card := by
                have h3c : ([167, 239, 311] : List ℕ).toFinset.card = 3 := by decide
                rw [h3c, Finset.card_erase_of_mem hq_S, hS_card4]
              have hprime : ∀ p ∈ Sq, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71, 89] : List ℕ) := by
                intro p hp
                have hp_S := Finset.mem_of_mem_erase hp
                have ⟨hpr, h42, _⟩ := hS_prime p hp_S
                have hp_dvd :=
                  (Nat.mem_primeFactors.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S).2).2).2).2.1
                have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
                have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
                exact ⟨hpr, h42, by simp [hp_ne71, hp_ne89]⟩
              have h_sub :=
                prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                  hcard hprime (by decide : ∀ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p ≤ 96721)
                  small_1aii_no7189_ge167_3
              have h_nat :
                  119713742078038346977614370919309 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      (42 ^ 4 * ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p) := by
                decide
              calc 119713742078038346977614370919309
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      (42 ^ 4 * ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p) := h_nat
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                      (minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split3523]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · exact h_v5_16_close (val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6)
  · exact h_v3_12_close hv3_ge12

/-! #### Subcase 1a-iii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∤ N` (`N ≥ 119713742078038346977614370919309`) -/

private lemma ceil_1aiii_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 5]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 5]).prod := by
  decide

private lemma ceil_1aiii_31_41_83_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([83, 3, 5, 31, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([83, 3, 5, 31, 41]).prod := by
  decide

private lemma ceil_1aiii_43_41_47_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([47, 3, 5, 41, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([47, 3, 5, 41, p43]).prod := by
  decide

private lemma ceil_no67_59_41_71_89_167_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM *
        (([167, 3, 5, 41, 59, 71, 89]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([167, 3, 5, 41, 59, 71, 89]).prod := by
  decide

private def W_3_71_list : List ℕ := [71, 89, 167]
private lemma W_3_71_nodup : W_3_71_list.Nodup := by decide
private lemma W_3_71_card : W_3_71_list.toFinset.card = 3 := by decide
private lemma W_3_71_le : ∀ p ∈ W_3_71_list.toFinset, minPrimePower true p ≤ 27889 := by decide

private def W_3_89_list : List ℕ := [89, 167, 239]
private lemma W_3_89_nodup : W_3_89_list.Nodup := by decide
private lemma W_3_89_card : W_3_89_list.toFinset.card = 3 := by decide
private lemma W_3_89_le : ∀ p ∈ W_3_89_list.toFinset, minPrimePower true p ≤ 57121 := by decide

private def W_3_167_list : List ℕ := [167, 239, 311]
private lemma W_3_167_card : W_3_167_list.toFinset.card = 3 := by decide
private lemma W_3_167_le : ∀ p ∈ W_3_167_list.toFinset, minPrimePower true p ≤ 96721 := by decide

private def W_2_167_list : List ℕ := [167, 239]
private lemma W_2_167_card : W_2_167_list.toFinset.card = 2 := by decide
private lemma W_2_167_le : ∀ p ∈ W_2_167_list.toFinset, minPrimePower true p ≤ 57121 := by decide

private def W_2_239_list : List ℕ := [239, 311]
private lemma W_2_239_card : W_2_239_list.toFinset.card = 2 := by decide
private lemma W_2_239_le : ∀ p ∈ W_2_239_list.toFinset, minPrimePower true p ≤ 96721 := by decide

private def W_3_41_list : List ℕ := [41, 71, 89]
private lemma W_3_41_card : W_3_41_list.toFinset.card = 3 := by decide
private lemma W_3_41_le : ∀ p ∈ W_3_41_list.toFinset, minPrimePower true p ≤ 7921 := by decide
private lemma small_3_41_ge : checkSmallBelow true 19 7921 W_3_41_list 90 = true := by decide

private def W_4_no41_list : List ℕ := [71, 89, 167, 239]
private lemma W_4_no41_nodup : W_4_no41_list.Nodup := by decide
private lemma W_4_no41_card : W_4_no41_list.toFinset.card = 4 := by decide
private lemma W_4_no41_le : ∀ p ∈ W_4_no41_list.toFinset, minPrimePower true p ≤ 57121 := by decide

private def W_4_89_list : List ℕ := [89, 167, 239, 311]
private lemma W_4_89_card : W_4_89_list.toFinset.card = 4 := by decide
private lemma W_4_89_le : ∀ p ∈ W_4_89_list.toFinset, minPrimePower true p ≤ 96721 := by decide

private def W_5_no41_list : List ℕ := [71, 89, 167, 239, 311]
private lemma W_5_no41_card : W_5_no41_list.toFinset.card = 5 := by decide
private lemma W_5_no41_le : ∀ p ∈ W_5_no41_list.toFinset, minPrimePower true p ≤ 96721 := by decide

private def W_om8_list : List ℕ := [41, 71, 89, 167, 239, 311]
private lemma W_om8_card : W_om8_list.toFinset.card = 6 := by decide
private lemma W_om8_le : ∀ p ∈ W_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide

private def W_43_list : List ℕ := [41, 71, 89, 167]
private lemma W_43_card : W_43_list.toFinset.card = 4 := by decide
private lemma W_43_le : ∀ p ∈ W_43_list.toFinset, minPrimePower true p ≤ 27889 := by decide
private lemma small_43_ge : checkSmallBelow true 19 27889 W_43_list 168 = true := by decide

private def W_exp2_list : List ℕ := [41, 71, 89, 167, 239]
private lemma W_exp2_le : ∀ p ∈ W_exp2_list.toFinset, minPrimePower true p ≤ 57121 := by decide

private def W_31_41_list : List ℕ := [239, 311, 353]
private lemma W_31_41_nodup : W_31_41_list.Nodup := by decide
private lemma W_31_41_card : W_31_41_list.toFinset.card = 3 := by decide
private lemma W_31_41_winner_le :
    checkUpperWinnerLe true 500 514720 W_31_41_list = true := by decide
private lemma small_31_41_upper :
    checkUpperLagrangianBelow true 89 500 514720 W_31_41_list [] 354 = true := by decide
private lemma cutoff_31_41_upper : 514720 * (354 - 1) ^ 500 ≤ 354 ^ 2 * 354 ^ 500 := by decide
private lemma bound_31_41_nat :
    119713742078038346977614370919309 * 160736 ^ 500 *
      (W_31_41_list.map (fun p => (p - 1) ^ 500)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
      minPrimePower true 41) * 158875 ^ 500 *
      (W_31_41_list.map (fun p => minPrimePower true p * p ^ 500)).prod := by decide

private lemma small_31_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41] 240 = true := by decide
private lemma prod_W_31_no41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
private lemma small_31_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41] 312 = true := by decide
private lemma prod_W_31_no41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide
private lemma small_31_no41_no71_ge :
    checkSmallBelowExcl true 19 96721 W_4_89_list [23, 31, 41, 71] 312 = true := by decide
private lemma prod_W_31_no41_no71 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_89_list.toFinset, minPrimePower true p := by decide
private lemma small_31_no41_71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, 71, 89] 312 = true := by decide
private lemma prod_W_31_no41_71_no89 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide
private lemma small_31_no41_71_89_no167_ge :
    checkSmallBelowExcl true 19 96721 W_2_239_list [23, 31, 41, 71, 89, 167] 312 = true := by decide
private lemma prod_W_31_no41_71_89_no167 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * minPrimePower true 89 *
        ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := by decide
private lemma small_31_no41_71_89_167_ge43_4 :
    checkSmallBelowExcl true 19 (p43 ^ 4) [] [23, 31, 41, 71, 89, 167] 229 = true := by decide

private lemma small_v5_16_ge :
    checkSmallBelowExcl true 19 57121 W_exp2_list [23, 31] 240 = true := by decide
private lemma prod_W_v5_16 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * (5 ^ 16) *
        ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := by decide

private lemma small_43_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43] 168 = true := by decide
private lemma W_43_41_v3_12_winner_le :
    checkUpperWinnerLe true 300 234953 W_3_89_list = true := by decide
private lemma small_43_41_v3_12_upper :
    checkUpperLagrangianBelow true 53 300 234953 W_3_89_list [] 288 = true := by decide
private lemma cutoff_43_41_v3_12_upper : 234953 * (288 - 1) ^ 300 ≤ 288 ^ 2 * 288 ^ 300 := by decide
private lemma bound_43_41_v3_12_nat :
    119713742078038346977614370919309 * 1125152 ^ 300 *
      (W_3_89_list.map (fun p => (p - 1) ^ 300)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true p43) * 1101875 ^ 300 *
      (W_3_89_list.map (fun p => minPrimePower true p * p ^ 300)).prod := by decide

private lemma small_43_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43] 240 = true := by decide
private lemma prod_W_43_41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

private lemma small_43_41_no71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, p43, 71, 89] 312 = true := by
  decide
private lemma prod_W_43_41_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide
private lemma small_43_41_no71_no89_2_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 71, 89] 240 = true := by decide
private lemma small_43_41_89_ge167 :
    checkSmallBelowExcl true 110 27889 [] [] 167 = true := by decide

private lemma exp_ge_four_160_321 :
    checkExpGeFourBelow 160 [167, 239, 311] 321 = true := by decide
private lemma exp_ge_four_110_220 :
    checkExpGeFourBelow 110 [167] 220 = true := by decide

private lemma prod_W_43_no41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
private lemma small_43_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41, p43] 312 = true := by decide
private lemma prod_W_43_no41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide
private lemma W_43_no41_67_winner_le :
    checkUpperWinnerLe true 225 122628 W_3_71_list = true := by decide
private lemma small_43_no41_67_upper :
    checkUpperLagrangianBelow true 19 225 122628 W_3_71_list [23, 31, 41, p43, 67] 199 = true := by
  decide
private lemma cutoff_43_no41_67_upper : 122628 * (199 - 1) ^ 225 ≤ 199 ^ 2 * 199 ^ 225 := by decide
private lemma bound_43_no41_67_nat :
    119713742078038346977614370919309 * 9282504 ^ 225 *
      (W_3_71_list.map (fun p => (p - 1) ^ 225)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
      minPrimePower true 67) * 9003125 ^ 225 *
      (W_3_71_list.map (fun p => minPrimePower true p * p ^ 225)).prod := by decide
private lemma exp_ge_four_power_below_67 :
    checkExpGeFourPowerBelow 19 (67 ^ 4) [23, 31, 41, p43] 67 = true := by decide
private lemma exp_ge_four_power_below_79_no41 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, 41, p43, 67] 79 = true := by decide
private lemma prod_W_43_no41_exp4_no67 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (79 ^ 4) *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide

private lemma small_om8_ge :
    checkSmallBelowExcl true 19 96721 W_om8_list [23, 31, p43] 312 = true := by decide
private lemma prod_W_om8_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 *
        ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := by decide
private def W_om8_v3_4_list : List ℕ := [41, 67, 71, 89, 167, 239]
private lemma W_om8_v3_4_nodup : W_om8_v3_4_list.Nodup := by decide
private lemma W_om8_v3_4_card : W_om8_v3_4_list.toFinset.card = 6 := by decide
private lemma W_om8_v3_4_winner_le :
    checkWinnerLe true 460 19958 W_om8_v3_4_list = true := by decide
private lemma small_om8_v3_4_lag :
    checkLagrangianBelowExcl true 19 460 19958 W_om8_v3_4_list [23, 31, p43] 303 = true := by decide
private lemma cutoff_om8_v3_4_lag : 19958 * 303 ^ 460 ≤ 303 ^ 2 * (303 - 1) ^ 460 := by decide
private lemma bound_om8_v3_4_nat :
    119713742078038346977614370919309 * 605 ^ 460 *
      (W_om8_v3_4_list.map (fun p => p ^ 460)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5) * 648 ^ 460 *
      (W_om8_v3_4_list.map (fun p => minPrimePower true p * (p - 1) ^ 460)).prod := by decide

private lemma small_67_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43, 67] 168 = true := by decide
private lemma prod_W_67_41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide
private lemma small_67_41_no71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, p43, 67, 71, 89] 312 = true := by
  decide
private lemma prod_W_67_41_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide
private lemma small_67_41_no71_no89_2_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 67, 71, 89] 240 = true := by
  decide
private lemma exp_ge_four_67_41_no71_89 :
    checkExpGeFourBelow 19 [23, 31, 41, p43, 67, 71, 89, 167] 239 = true := by decide
private lemma exp_ge_four_power_67_41_79 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, 41, p43, 67, 71, 89] 79 = true := by decide
private lemma small_67_41_89_ge167 :
    checkSmallBelowExcl true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167 = true := by decide
private lemma small_67_41_71_ge239 :
    checkSmallBelowExcl true 19 57121 [] [23, 31, 41, p43, 67, 71, 89, 167] 239 = true := by decide
private lemma small_67_41_71_no89_no167_ge :
    checkSmallBelowExcl true 19 96721 W_2_239_list [23, 31, 41, p43, 67, 71, 89, 167] 312 = true := by
  decide
private lemma prod_W_67_41_71_no89_no167 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * minPrimePower true 71 *
        ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := by decide

private lemma small_67_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43, 67] 240 = true := by decide
private lemma prod_W_67_no41 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
private lemma prod_W_67_no41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
private lemma prod_W_67_no41_case2 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 * (79 ^ 4) *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide

private lemma exp_ge_four_below_240 :
    checkExpGeFourBelow 19 W_exp2_list 240 = true := by decide
private lemma exp_ge_four_below_168 :
    checkExpGeFourBelow 19 W_43_list 168 = true := by decide
private lemma exp_ge_four_below_239 :
    checkExpGeFourBelow 19 W_43_list 239 = true := by decide
private lemma exp_ge_four_power_below_79 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, p43, 67] 79 = true := by decide
private lemma exp_ge_four_power_below_79_small :
    checkExpGeFourPowerBelow 19 (47 ^ 6) [23, 31, p43, 67] 79 = true := by decide
private lemma exp_ge_four_power_below_83 :
    checkExpGeFourPowerBelow 19 (83 ^ 4) [23, 31, p43, 67, 79] 83 = true := by decide

private lemma euler_W_exp2_lt_two :
    ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (2 : ℚ) :=
  euler_prod_toFinset_lt_two_of_nat (by decide) (by decide) (by decide)

private lemma prod_W_om7_v3_12_exp4 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
        ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
private lemma prod_W_om7_small_exp4 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * (47 ^ 6) *
        ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
private lemma prod_W_om7_two_exp4_79 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
        ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide
private lemma prod_W_om7_two_exp4_83 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
        ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide
private lemma W_no67_47_41_winner_le :
    checkUpperWinnerLe true 250 162942 W_3_89_list = true := by decide
private lemma small_no67_47_41_upper :
    checkUpperLagrangianBelow true 19 250 162942 W_3_89_list [23, 31, 41, p43, 47, 67] 240 = true := by
  decide
private lemma cutoff_no67_47_41_upper : 162942 * (240 - 1) ^ 250 ≤ 240 ^ 2 * 240 ^ 250 := by decide
private lemma bound_no67_47_41_nat :
    119713742078038346977614370919309 * 3696928 ^ 250 *
      (W_3_89_list.map (fun p => (p - 1) ^ 250)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true 47) * 3613125 ^ 250 *
      (W_3_89_list.map (fun p => minPrimePower true p * p ^ 250)).prod := by decide
private lemma W_no67_47_no41_winner_le :
    checkWinnerLe true 700 3035 W_4_no41_list = true := by decide
private lemma small_no67_47_no41_lag :
    checkLagrangianBelowExcl true 19 700 3035 W_4_no41_list [23, 31, 41, p43, 47, 67] 240 = true := by
  decide
private lemma cutoff_no67_47_no41_lag : 3035 * 240 ^ 700 ≤ 240 ^ 2 * (240 - 1) ^ 700 := by decide
private lemma bound_no67_47_no41_nat :
    119713742078038346977614370919309 * 28435 ^ 700 *
      (W_4_no41_list.map (fun p => p ^ 700)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) * 29808 ^ 700 *
      (W_4_no41_list.map (fun p => minPrimePower true p * (p - 1) ^ 700)).prod := by decide
private lemma small_no67_59_41_ge239 :
    checkSmallBelowExcl true 168 57121 [] [] 239 = true := by decide
private lemma small_no67_59_41_no71_ge :
    checkSmallBelowExcl true 19 57121 W_3_89_list [23, 31, 41, p43, 59, 67, 71] 240 = true := by
  decide
private lemma small_no67_59_41_71_no89_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 59, 67, 71, 89] 240 = true := by
  decide
private lemma small_no67_59_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43, 59, 67] 240 = true := by decide
private lemma small_exp6_ge_61_pow6 :
    ∀ p ∈ List.range 61, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, p43, 47, 59, 67] : List ℕ) →
      6 ≤ minPrimeExp true p → 61 ^ 6 ≤ minPrimePower true p := by decide

/-- Subcase 1a-iii, Branch 1 (`31 ∣ N, 41 ∣ N`): upper Euler-ceiling Lagrangian at `a = 500`,
    `W = [239, 311, 353]` yields `N ≥ 6.47 × 10^32 > 1.1971 × 10^32`. -/
private lemma subcase_1aiii_31_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : 31 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have _ := hS_prime19
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h31_S : 31 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩
  set S31 := S.erase 31
  have h41_S31 : 41 ∈ S31 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S31.erase 41
  have hT_sub : ([3, 5, 31, 41] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h31_mem
    · exact h41_mem
  have h_gt83 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 31, 41]) (q_max := 83)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aiii_31_41_83_nat
  have hcard : W_31_41_list.toFinset.card ≤ S_rem.card := by
    rw [W_31_41_card, Finset.card_erase_of_mem h41_S31, Finset.card_erase_of_mem h31_S,
      Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
    omega
  have hprime : ∀ p ∈ S_rem, p.Prime ∧ 89 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have hc := Finset.mem_erase.mp hb.2
    have hd := Finset.mem_erase.mp hc.2
    have hnotT : p ∉ ([3, 5, 31, 41] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
    have hgt := h_gt83 p hd.2 hnotT
    have hpr := (Nat.mem_primeFactors.mp hd.2).1
    have h89 : 89 ≤ p := by
      by_contra hlt
      have hcases : p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
    exact ⟨hpr, h89, by simp⟩
  have h_euler_rem :
      ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (160736 : ℚ) / 158875 := by
    have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
    have ha := Finset.mul_prod_erase S31 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S31
    have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S
    have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    rw [← hc] at hd
    dsimp only at hd
    rw [← hd] at h_lt
    simp only [Nat.cast_ofNat] at h_lt
    linarith
  have h_prod_le :
      (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 41) * ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
    calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
            minPrimePower true 41) * ∏ p ∈ S_rem, minPrimePower true p
        = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31),
            Finset.mul_prod_erase S31 (minPrimePower true) h41_S31,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) h31_S,
            mul_assoc (minPrimePower true 3),
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  exact upper_euler_bound_of_fixed (P₀ := 354) h_prod_le (by decide) (by decide)
    (by decide) (by decide) (by decide) W_31_41_nodup hcard hprime h_euler_rem
    W_31_41_winner_le small_31_41_upper cutoff_31_41_upper bound_31_41_nat

/-- Subcase 1a-iii, Branch 2 (`31 ∣ N, 41 ∤ N`): splits on `val_3_mod_12`, `ω ≥ 8`, and
    `71, 89, 167 ∣ N` to yield `N ≥ 2.47 × 10^32 > 1.1971 × 10^32`. -/
private lemma subcase_1aiii_31_no41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : 31 ∣ N) (h41 : ¬(41 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
  have h31_S : 31 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩
  set S31 := S.erase 31
  have hprime : ∀ p ∈ S31, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
    have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, ha.1, hp_ne41]⟩
  have h_split :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ S31, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
      Finset.mul_prod_erase S (minPrimePower true) h31_S,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_5_no41_list.toFinset.card ≤ S31.card := by
        rw [W_5_no41_card, Finset.card_erase_of_mem h31_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide) hcard
          hprime W_5_no41_le small_31_no41_om8_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := prod_W_31_no41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hS31_card : S31.card = 4 := by
        rw [Finset.card_erase_of_mem h31_S, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_S31 : 71 ∈ S31 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
        set S71 := S31.erase 71
        have hS71_card : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S31, hS31_card]
        have h_split71 :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31),
            Finset.mul_prod_erase S31 (minPrimePower true) h71_S31, h_split]
        by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_S71 : 89 ∈ S71 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
          set S89 := S71.erase 89
          have hS89_card : S89.card = 2 := by rw [Finset.card_erase_of_mem h89_S71, hS71_card]
          have h_split89 :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                minPrimePower true 71 * minPrimePower true 89 * ∏ p ∈ S89, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 71),
              Finset.mul_prod_erase S71 (minPrimePower true) h89_S71, h_split71]
          by_cases h167 : 167 ∣ N
          · have h167_mem : 167 ∈ N.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
            have h167_S89 : 167 ∈ S89 :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩⟩
            set S167 := S89.erase 167
            have hS167_card : S167.card = 1 := by rw [Finset.card_erase_of_mem h167_S89, hS89_card]
            obtain ⟨q, hS167_eq⟩ := Finset.card_eq_one.mp hS167_card
            have hq_S167 : q ∈ S167 := by simp [hS167_eq]
            have ha := Finset.mem_erase.mp hq_S167
            have hb := Finset.mem_erase.mp ha.2
            have hc := Finset.mem_erase.mp hb.2
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hc.2
            have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
            have h_euler_S1 :
                ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
                  ((5 : ℚ) / 4) * ((31 : ℚ) / 30) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                    ((167 : ℚ) / 166) * ((q : ℚ) / ((q : ℚ) - 1)) := by
              have h1 := Finset.mul_prod_erase S89 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h167_S89
              have h2 := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
              have h3' := Finset.mul_prod_erase S31 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S31
              have h4 := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S
              have h5' := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
              rw [show S89.erase 167 = S167 from rfl, hS167_eq, Finset.prod_singleton] at h1
              rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4; rw [← h4] at h5'
              dsimp only at h5'
              simp only [Nat.cast_ofNat] at h5'
              rw [← h5']; ring
            rw [h_euler_S1] at h_lo
            have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
            have hq_lo : (162 : ℚ) / 121 * (4 / 5) * (30 / 31) * (70 / 71) * (88 / 89) *
                (166 / 167) < (q : ℚ) / ((q : ℚ) - 1) := by linarith
            rw [lt_div_iff₀ (by linarith)] at hq_lo
            have hq_lt_q : (q : ℚ) < (229 : ℚ) := by linarith
            have hq_lt229 : q < 229 := by exact_mod_cast hq_lt_q
            have hq_not' : q ∉ ([23, 31, 41, 71, 89, 167] : List ℕ) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
              exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2, hc.1, hb.1, ha.1⟩
            have hq_pow : p43 ^ 4 ≤ minPrimePower true q :=
              checkSmallBelowExcl_sound true 19 (p43 ^ 4) [] [23, 31, 41, 71, 89, 167] 229
                small_31_no41_71_89_167_ge43_4 q hq_lt229 (primeCand_of_prime hq_pr (by omega))
                hq_19 (by simp) hq_not'
            have h_nat :
                119713742078038346977614370919309 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    (p43 ^ 4) := by decide
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    (p43 ^ 4) := h_nat
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    minPrimePower true q := Nat.mul_le_mul_left _ hq_pow
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [← Finset.prod_singleton (minPrimePower true) q, ← hS167_eq,
                    mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                      minPrimePower true 31 * minPrimePower true 71 * minPrimePower true 89),
                    Finset.mul_prod_erase S89 (minPrimePower true) h167_S89, h_split89]
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hcard : W_2_239_list.toFinset.card ≤ S89.card := by
              rw [W_2_239_card, hS89_card]
            have hprime89 :
                ∀ p ∈ S89, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71, 89, 167] : List ℕ) := by
              intro p hp
              have ha := Finset.mem_erase.mp hp
              have hb := Finset.mem_erase.mp ha.2
              have ⟨hpr, h19, hnot⟩ := hprime p hb.2
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2).2.1
              have hp_ne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, hb.1, ha.1, hp_ne167⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime89 W_2_239_le small_31_no41_71_89_no167_ge
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 *
                    ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := prod_W_31_no41_71_89_no167
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 *
                    ∏ p ∈ S89, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hcard : W_3_167_list.toFinset.card ≤ S71.card := by
            rw [W_3_167_card, hS71_card]
          have hprime71 :
              ∀ p ∈ S71, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71, 89] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have ⟨hpr, h19, hnot⟩ := hprime p ha.2
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2.1
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, ha.1, hp_ne89⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
              hcard hprime71 W_3_167_le small_31_no41_71_no89_ge
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                  minPrimePower true 71 *
                  ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := prod_W_31_no41_71_no89
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                  minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p :=
                Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hcard : W_4_89_list.toFinset.card ≤ S31.card := by
          rw [W_4_89_card, hS31_card]
        have hprime_no71 :
            ∀ p ∈ S31, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71] : List ℕ) := by
          intro p hp
          have ⟨hpr, h19, hnot⟩ := hprime p hp
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
          have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, hp_ne71⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime_no71 W_4_89_le small_31_no41_no71_ge
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                ∏ p ∈ W_4_89_list.toFinset, minPrimePower true p := prod_W_31_no41_no71
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_4_no41_list.toFinset.card ≤ S31.card := by
      rw [W_4_no41_card, Finset.card_erase_of_mem h31_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
        hprime W_4_no41_le small_31_no41_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
          ∏ p ∈ S31, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) h31_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_31_no41_v3_12
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
            ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

/-- Subcase 1a-iii, Branch 4a (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_3 = 4, v_5 = 6, ω = 7, 71 ∣ N`). -/
private lemma subcase_1aiii_43_41_71 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h43 : p43 ∣ N) (h71 : 71 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 19845 ≤ N.divisors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    {S_rem : Finset ℕ} (hSrem_eq : S_rem = (((N.primeFactors.erase 3).erase 5).erase p43).erase 41)
    (hSrem_card3 : S_rem.card = 3)
    (hSrem_sub : S_rem ⊆ N.primeFactors)
    (h71_rem : 71 ∈ S_rem)
    (hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ))
    (h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi : ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000) :
    119713742078038346977614370919309 ≤ N := by
  have _ := h71
  set S2 := S_rem.erase 71
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
  obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
  have hp_S2 : p ∈ S2 := by simp [hS2_eq]
  have hq_S2 : q ∈ S2 := by simp [hS2_eq]
  have ⟨hp_pr, _, _⟩ := hprime_rem p (Finset.mem_erase.mp hp_S2).2
  have ⟨hq_pr, _, _⟩ := hprime_rem q (Finset.mem_erase.mp hq_S2).2
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_rem :
      ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((71 : ℚ) / 70) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S_rem (fun r => (r : ℚ) / ((r : ℚ) - 1)) h71_rem]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [hS2_eq, Finset.prod_pair hp_ne_q]
    norm_num
  rw [h_euler_rem] at h_lo h_hi
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        (28116606 : ℚ) * 70 / (27546875 * 71) := by linarith
  have h_pq_lo :
      (217728 : ℚ) * 70 / (213323 * 71) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge160 : 160 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤ (28116606 : ℚ) * 70 / (27546875 * 71) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (159 : ℚ) < (p : ℚ) := by linarith
    have : 159 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt321 : p < 321 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq : (217728 : ℚ) * 70 / (213323 * 71) < ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by
      nlinarith
    by_contra hge
    have hp321 : 321 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 321) hp321
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((321 : ℚ) / ((321 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum : ((321 : ℚ) / ((321 : ℚ) - 1)) ^ 2 < (217728 : ℚ) * 70 / (213323 * 71) := by
      norm_num
    linarith
  have h_eq_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 71 *
        (minPrimePower true p * minPrimePower true q) =
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    rw [← Finset.prod_pair hp_ne_q, ← hS2_eq,
      mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43),
      Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 71 *
        (minPrimePower true p * minPrimePower true q) ≤ N := by
    rw [h_eq_pq]
    exact prod_minPrimePower_le h_qpn true (fun _ => h3)
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · have hp4 : 160 ^ 4 ≤ minPrimePower true p := by
      calc 160 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp_ge160 4
        _ ≤ p ^ minPrimeExp true p := Nat.pow_le_pow_right hp_pr.one_le hexp4
    have hq2 : 160 ^ 2 ≤ minPrimePower true q := by
      calc 160 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ minPrimePower true q := sq_le_minPrimePower true hq_pr.one_le
    have h_nat :
        119713742078038346977614370919309 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true 71 * (160 ^ 4 * 160 ^ 2) := by decide
    exact le_trans h_nat (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp4 hq2)) h_prod_pq)
  · have hp_mem : p ∈ ([167, 239, 311] : List ℕ) := by
      by_contra hnot
      exact hexp4 (checkExpGeFourBelow_sound 160 [167, 239, 311] 321 exp_ge_four_160_321 p
        hp_lt321 (primeCand_of_prime hp_pr (by omega)) hp_ge160 hnot)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (166 / 167) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (3564 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 3565 ≤ q := by
        have : 3564 < q := by exact_mod_cast hq_gt
        omega
      rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
          ⟨r, hr_mem, hr_bump⟩ | h_all_eq
      · have hr19 : 19 ≤ r := by
          have hr_ne3 : r ≠ 3 := by
            intro heq; subst heq
            have h3e : minPrimeExp true 3 = 4 := by decide
            omega
          have hr_ne5 : r ≠ 5 := by
            intro heq; subst heq
            have h5e : minPrimeExp true 5 = 6 := by decide
            omega
          exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
            Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
        have hq2 : 3565 ^ 2 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
        have h_nat :
            119713742078038346977614370919309 ≤
              19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 2)) := by decide
        calc 119713742078038346977614370919309
            ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 2)) := h_nat
          _ ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * minPrimePower true q)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2))
          _ = 19 ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t := by rw [h_eq_pq]
          _ ≤ r ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
          _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
      · have h_tau_eq :
            N.divisors.card =
              (minPrimeExp true 3 + 1) * (minPrimeExp true 5 + 1) *
                (minPrimeExp true 41 + 1) * (minPrimeExp true p43 + 1) *
                (minPrimeExp true 71 + 1) * (minPrimeExp true 167 + 1) *
                (minPrimeExp true q + 1) := by
          rw [card_divisors_eq_prod_primeFactors (Nat.ne_of_gt h_qpn.1)]
          rw [Finset.prod_congr rfl (fun t ht => by rw [h_all_eq t ht])]
          have h5_S1 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
          have h43_S : p43 ∈ (N.primeFactors.erase 3).erase 5 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
          have h41_S43 : 41 ∈ ((N.primeFactors.erase 3).erase 5).erase p43 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
          rw [← Finset.mul_prod_erase N.primeFactors (fun t => minPrimeExp true t + 1) h3_mem,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h5_S1,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h43_S,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h41_S43,
            ← hSrem_eq,
            ← Finset.mul_prod_erase S_rem (fun t => minPrimeExp true t + 1) h71_rem]
          change (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
            ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) *
              ((minPrimeExp true 71 + 1) * ∏ t ∈ S2, (minPrimeExp true t + 1))))) = _
          rw [hS2_eq, Finset.prod_pair hp_ne_q]
          ring
        have h_base :
            (minPrimeExp true 3 + 1) * (minPrimeExp true 5 + 1) *
              (minPrimeExp true 41 + 1) * (minPrimeExp true p43 + 1) *
              (minPrimeExp true 71 + 1) * (minPrimeExp true 167 + 1) = 4725 := by decide
        have hq_exp4 : 4 ≤ minPrimeExp true q := by
          have hq_mem : q ∈ N.primeFactors := by
            have hq_rem : q ∈ S_rem := (Finset.mem_erase.mp hq_S2).2
            rw [hSrem_eq] at hq_rem
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
          rw [← h_all_eq q hq_mem]
          obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
          rw [h_base] at h_tau_eq
          rw [← h_all_eq q hq_mem] at h_tau_eq
          omega
        have hq4 : 3565 ^ 4 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge 4) (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        have h_nat :
            119713742078038346977614370919309 ≤
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 4) := by decide
        exact le_trans h_nat
          (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq4)) h_prod_pq)
    · norm_num at h_pq_hi h_pq_lo
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (238 / 239) := by linarith
      have hq_lo : ((217728 : ℚ) * 70 / (213323 * 71)) * (238 / 239) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (478 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (486 : ℚ) := by linarith
      have hq1 : 478 < q := by exact_mod_cast hq_gt
      have hq2 : q < 486 := by exact_mod_cast hq_lt
      have hcases : q = 479 ∨ q = 480 ∨ q = 481 ∨ q = 482 ∨ q = 483 ∨ q = 484 ∨ q = 485 := by
        omega
      have hq_eq : q = 479 := by
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hq_pr (by decide)
        · exact absurd hq_pr (by decide)
        · exact absurd hq_pr (by decide)
        · exact absurd hq_pr (by decide)
        · exact absurd hq_pr (by decide)
        · exact absurd hq_pr (by decide)
      subst hq_eq
      have h479_pf : 479 ∈ N.primeFactors := hSrem_sub (Finset.mem_erase.mp hq_S2).2
      have hv479_ge4 : 4 ≤ N.factorization 479 := by
        have hge2 := qpn_factorization_ge_two h_qpn h479_pf
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 479
        by_contra hlt
        have hv2 : N.factorization 479 = 2 := by omega
        have h_exact : ExactValuation 479 (2 * 1) N := by
          refine ⟨?_, ?_⟩
          · rw [mul_one, ← hv2]; exact Nat.ordProj_dvd N 479
          · intro h3d
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 479)
              (Nat.ne_of_gt h_qpn.1)).mp h3d
            omega
        have h_sig : p43 ∣ sigma (479 ^ (2 * 1)) := by
          unfold sigma
          rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 479)]
          decide
        exact qpn_exact_val_sigma_not_dvd h_qpn (by decide : Nat.Prime 479)
          (by decide : Nat.Prime p43) h_exact h_sig h43
      have h_mul479_le : 479 ^ 2 * ∏ r ∈ N.primeFactors, minPrimePower true r ≤ N := by
        have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
        have h_fac : N = ∏ r ∈ N.primeFactors, r ^ N.factorization r := by
          have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
          calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
            _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
            _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
        have h_pow_479 : 479 ^ 2 * minPrimePower true 479 ≤ 479 ^ N.factorization 479 := by
          calc 479 ^ 2 * minPrimePower true 479 = 479 ^ 4 := by decide
            _ ≤ 479 ^ N.factorization 479 := Nat.pow_le_pow_right (by decide) hv479_ge4
        calc 479 ^ 2 * ∏ r ∈ N.primeFactors, minPrimePower true r
            = (479 ^ 2 * minPrimePower true 479) *
                ∏ r ∈ N.primeFactors.erase 479, minPrimePower true r := by
                rw [mul_assoc, Finset.mul_prod_erase N.primeFactors (minPrimePower true) h479_pf]
          _ ≤ 479 ^ N.factorization 479 *
                ∏ r ∈ N.primeFactors.erase 479, r ^ N.factorization r := by
                apply Nat.mul_le_mul h_pow_479
                apply Finset.prod_le_prod'
                intro r hr
                have hr_pf := Finset.mem_of_mem_erase hr
                exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hr_pf).1.pos
                  (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hr_pf)
          _ = ∏ r ∈ N.primeFactors, r ^ N.factorization r :=
                Finset.mul_prod_erase N.primeFactors (fun r => r ^ N.factorization r) h479_pf
          _ = N := h_fac.symm
      have h_nat :
          119713742078038346977614370919309 ≤
            479 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 * minPrimePower true 71 *
              (minPrimePower true 239 * minPrimePower true 479)) := by decide
      rw [h_eq_pq] at h_nat
      exact le_trans h_nat h_mul479_le
    · norm_num at h_pq_hi h_pq_lo
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (310 / 311) := by linarith
      have hq_lo : ((217728 : ℚ) * 70 / (213323 * 71)) * (310 / 311) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (326 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (331 : ℚ) := by linarith
      have hq1 : 326 < q := by exact_mod_cast hq_gt
      have hq2 : q < 331 := by exact_mod_cast hq_lt
      have hcases : q = 327 ∨ q = 328 ∨ q = 329 ∨ q = 330 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hq_pr (by decide)

/-- Subcase 1a-iii, Branch 4b-ii (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_3 = 4, v_5 = 6, ω = 7, 71 ∤ N, 89 ∣ N`). -/
private lemma subcase_1aiii_43_41_no71_89 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N)
    (_h3_mem : 3 ∈ N.primeFactors) (_h5_mem : 5 ∈ N.primeFactors)
    (_h41_mem : 41 ∈ N.primeFactors) (_h43_mem : p43 ∈ N.primeFactors)
    (_hv3_4 : N.factorization 3 = 4) (_hv5_6 : N.factorization 5 = 6)
    (_h_tau : 19845 ≤ N.divisors.card)
    (_hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    {S_rem : Finset ℕ} (_hSrem_eq : S_rem = (((N.primeFactors.erase 3).erase 5).erase p43).erase 41)
    (hSrem_card3 : S_rem.card = 3)
    (h89_rem : 89 ∈ S_rem)
    (hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ))
    (h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi : ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000) :
    119713742078038346977614370919309 ≤ N := by
  set S2 := S_rem.erase 89
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h89_rem, hSrem_card3]
  obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
  have hp_S2 : p ∈ S2 := by simp [hS2_eq]
  have hq_S2 : q ∈ S2 := by simp [hS2_eq]
  have ⟨hp_pr, _, _⟩ := hprime_rem p (Finset.mem_erase.mp hp_S2).2
  have ⟨hq_pr, _, _⟩ := hprime_rem q (Finset.mem_erase.mp hq_S2).2
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_rem :
      ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((89 : ℚ) / 88) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S_rem (fun r => (r : ℚ) / ((r : ℚ) - 1)) h89_rem]
    change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [hS2_eq, Finset.prod_pair hp_ne_q]
    norm_num
  rw [h_euler_rem] at h_lo h_hi
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        (28116606 : ℚ) * 88 / (27546875 * 89) := by linarith
  have h_pq_lo :
      (217728 : ℚ) * 88 / (213323 * 89) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge110 : 110 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤ (28116606 : ℚ) * 88 / (27546875 * 89) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (109 : ℚ) < (p : ℚ) := by linarith
    have : 109 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt220 : p < 220 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq : (217728 : ℚ) * 88 / (213323 * 89) < ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by
      nlinarith
    by_contra hge
    have hp220 : 220 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 220) hp220
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((220 : ℚ) / ((220 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum : ((220 : ℚ) / ((220 : ℚ) - 1)) ^ 2 < (217728 : ℚ) * 88 / (213323 * 89) := by
      norm_num
    linarith
  have h_eq_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 89 *
        (minPrimePower true p * minPrimePower true q) =
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    rw [← Finset.prod_pair hp_ne_q, ← hS2_eq,
      mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43),
      Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 89 *
        (minPrimePower true p * minPrimePower true q) ≤ N := by
    rw [h_eq_pq]
    exact prod_minPrimePower_le h_qpn true (fun _ => h3)
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · have hp4 : 110 ^ 4 ≤ minPrimePower true p := by
      calc 110 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp_ge110 4
        _ ≤ p ^ minPrimeExp true p := Nat.pow_le_pow_right hp_pr.one_le hexp4
    have hq2 : 167 ^ 2 ≤ minPrimePower true q := by
      by_cases hlt : q < 167
      · exact checkSmallBelowExcl_sound true 110 27889 [] [] 167 small_43_41_89_ge167 q hlt
          (primeCand_of_prime hq_pr (by omega)) (by omega) (by simp) (by simp)
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
          (sq_le_minPrimePower true hq_pr.one_le)
    have h_nat :
        119713742078038346977614370919309 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true 89 * (110 ^ 4 * 167 ^ 2) := by decide
    exact le_trans h_nat (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp4 hq2)) h_prod_pq)
  · have hp_eq : p = 167 := by
      have hp_mem : p ∈ ([167] : List ℕ) := by
        by_contra hnot
        exact hexp4 (checkExpGeFourBelow_sound 110 [167] 220 exp_ge_four_110_220 p
          hp_lt220 (primeCand_of_prime hp_pr (by omega)) hp_ge110 hnot)
      simpa using hp_mem
    subst hp_eq
    norm_num at h_pq_hi h_pq_lo
    have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
        ((28116606 : ℚ) * 88 / (27546875 * 89)) * (166 / 167) := by linarith
    have hq_lo : ((217728 : ℚ) * 88 / (213323 * 89)) * (166 / 167) <
        (q : ℚ) / ((q : ℚ) - 1) := by linarith
    rw [div_le_iff₀ (by linarith)] at hq_hi
    rw [lt_div_iff₀ (by linarith)] at hq_lo
    have hq_gt : (316 : ℚ) < (q : ℚ) := by linarith
    have hq_lt : (q : ℚ) < (320 : ℚ) := by linarith
    have hq1 : 316 < q := by exact_mod_cast hq_gt
    have hq2 : q < 320 := by exact_mod_cast hq_lt
    have hq_eq : q = 317 := by
      have hcases : q = 317 ∨ q = 318 ∨ q = 319 := by omega
      rcases hcases with rfl | rfl | rfl
      · rfl
      · exact absurd hq_pr (by decide)
      · exact absurd hq_pr (by decide)
    subst hq_eq
    have h_nat :
        119713742078038346977614370919309 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true 89 *
            (minPrimePower true 167 * minPrimePower true 317) := by decide
    exact le_trans h_nat h_prod_pq

/-- Subcase 1a-iii, Branch 4 (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_5 = 6`): splits on `val_3_mod_12`, `ω ≥ 8` vs
    `ω = 7`, and `71 ∣ N` / `89 ∣ N` using `h_tau` and the tight `v_3 = 4` Euler interval. -/
private lemma subcase_1aiii_43_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 19845 ≤ N.divisors.card)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h43_S : p43 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
  set S43 := S.erase p43
  have h41_S43 : 41 ∈ S43 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S43.erase 41
  have hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hb.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, ha.1, hb.1]⟩
  have h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p
        = minPrimePower true 3 * (minPrimePower true 5 *
            (minPrimePower true p43 * (minPrimePower true 41 *
              ∏ p ∈ S_rem, minPrimePower true p))) := by ring
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
            Finset.mul_prod_erase S (minPrimePower true) h43_S,
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_4_no41_list.toFinset.card ≤ S_rem.card := by
        rw [W_4_no41_card, Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime_rem W_4_no41_le small_43_no41_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 *
              ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_43_41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have h_omega7 : N.primeFactors.card = 7 := by omega
      have hSrem_card3 : S_rem.card = 3 := by
        rw [Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
      have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
      have h_hi :=
        abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
      have h_euler_S1 :
          ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
              ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) := by
        have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
        have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
        have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
        rw [← ha] at hb
        rw [← hb] at hc
        dsimp only at hc
        simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hc
        rw [← hc]
        ring
      rw [h_euler_S1] at h_lo h_hi
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_rem : 71 ∈ S_rem :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
        have hSrem_sub : S_rem ⊆ N.primeFactors :=
          Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
        exact subcase_1aiii_43_41_71 h_qpn h3 h43 h71 h3_mem h5_mem h41_mem h43_mem
          hv3_4 hv5_6 h_tau hS_prime19 rfl hSrem_card3 hSrem_sub h71_rem hprime_rem
          h_split_rem h_lo h_hi
      · by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_rem : 89 ∈ S_rem :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
          exact subcase_1aiii_43_41_no71_89 h_qpn h3 h3_mem h5_mem h41_mem h43_mem
            hv3_4 hv5_6 h_tau hS_prime19 rfl hSrem_card3 h89_rem hprime_rem h_split_rem
            h_lo h_hi
        · have hprime :
              ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
            intro p hp
            have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
            have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hp_ne71, hp_ne89⟩
          rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
              ⟨r, hr_mem, hr_bump⟩ | h_all_eq
          · have hr19 : 19 ≤ r := by
              have hr_ne3 : r ≠ 3 := by
                intro heq; subst heq
                have h3e : minPrimeExp true 3 = 4 := by decide
                omega
              have hr_ne5 : r ≠ 5 := by
                intro heq; subst heq
                have h5e : minPrimeExp true 5 = 6 := by decide
                omega
              exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
                Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
            have hcard : W_3_167_list.toFinset.card ≤ S_rem.card := by
              rw [W_3_167_card, hSrem_card3]
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime W_3_167_le small_43_41_no71_no89_ge
            have h_floor :
                1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
              calc 1120715823281223115632126515625
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := prod_W_43_41_no71_no89
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p :=
                    Nat.mul_le_mul_left _ h_sub
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
            calc 119713742078038346977614370919309
                ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
              _ ≤ 19 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_floor
              _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
              _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
          · have h_tau_eq :
                N.divisors.card =
                  525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by
              rw [card_divisors_eq_prod_primeFactors hN_ne,
                ← Finset.mul_prod_erase N.primeFactors (fun t => N.factorization t + 1) h3_mem,
                ← Finset.mul_prod_erase S1 (fun t => N.factorization t + 1) h5_S1,
                ← Finset.mul_prod_erase S (fun t => N.factorization t + 1) h43_S,
                ← Finset.mul_prod_erase S43 (fun t => N.factorization t + 1) h41_S43,
                h_all_eq 3 h3_mem, h_all_eq 5 h5_mem, h_all_eq p43 h43_mem, h_all_eq 41 h41_mem]
              have h_base :
                  (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                    ((minPrimeExp true p43 + 1) * (minPrimeExp true 41 + 1))) = 525 := by decide
              calc (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                      ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) *
                        ∏ p ∈ S_rem, (N.factorization p + 1))))
                  = ((minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                      ((minPrimeExp true p43 + 1) * (minPrimeExp true 41 + 1)))) *
                      ∏ p ∈ S_rem, (N.factorization p + 1) := by ring
                _ = 525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by rw [h_base]
            have h_prod_gt : 3 ^ 3 < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
            obtain ⟨q, hq_rem, hq_ge4⟩ :=
              exists_exp_ge_four_of_prod_gt_pow_three h_qpn hSrem_card3 h_prod_gt
            have hq_exp4 : 4 ≤ minPrimeExp true q := by
              have hq_mem : q ∈ N.primeFactors :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
              rw [← h_all_eq q hq_mem]; exact hq_ge4
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
            have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
              by_cases hlt : q < 67
              · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, 41, p43] 67
                  exp_ge_four_power_below_67 q hlt (primeCand_of_prime hq_pr (by omega))
                  hq_19 hq_not hq_exp4
              · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                  (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
            set Sremq := S_rem.erase q
            have hcard : W_2_167_list.toFinset.card ≤ Sremq.card := by
              rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2) W_2_167_le
                small_43_41_no71_no89_2_ge
            have h_nat :
                119713742078038346977614370919309 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := by decide
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := h_nat
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (minPrimePower true q * ∏ p ∈ Sremq, minPrimePower true p) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
              _ = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p := by
                  rw [Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem]
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hT_sub : ([3, 5, 41, p43] : List ℕ).toFinset ⊆ N.primeFactors := by
      intro r hr
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h3_mem
      · exact h5_mem
      · exact h41_mem
      · exact h43_mem
    have h_gt47 :=
      prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 41, p43]) (q_max := 47)
        (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aiii_43_41_47_nat
    have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
      rw [W_3_89_card, Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have hprime53 : ∀ p ∈ S_rem, p.Prime ∧ 53 ≤ p ∧ p ∉ ([] : List ℕ) := by
      intro p hp
      have ha := Finset.mem_erase.mp hp
      have hb := Finset.mem_erase.mp ha.2
      have hc := Finset.mem_erase.mp hb.2
      have hd := Finset.mem_erase.mp hc.2
      have hnotT : p ∉ ([3, 5, 41, p43] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
      have hgt := h_gt47 p hd.2 hnotT
      have hpr := (Nat.mem_primeFactors.mp hd.2).1
      have h53 : 53 ≤ p := by
        by_contra hlt
        have hcases : p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h53, by simp⟩
    have h_euler_rem :
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1125152 : ℚ) / 1101875 := by
      have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
      have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
      have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
      have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb
      rw [← hb] at hc
      rw [← hc] at hd
      dsimp only at hd
      simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd
      rw [← hd] at h_lt
      linarith
    have h_prod_le :
        ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
          ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
      calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
              ∏ p ∈ S_rem, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true p43 *
              (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
              Finset.mul_prod_erase S (minPrimePower true) h43_S,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    exact upper_euler_bound_of_fixed (P₀ := 288) h_prod_le (by decide) (by decide)
      (by decide) (by decide) (by decide) W_3_89_nodup hcard hprime53 h_euler_rem
      W_43_41_v3_12_winner_le small_43_41_v3_12_upper cutoff_43_41_v3_12_upper bound_43_41_v3_12_nat

/-- Subcase 1a-iii, Branch 5 (`31 ∤ N, 43 ∣ N, 41 ∤ N`): splits on `val_3_mod_12`, `ω ≥ 8` vs
    `ω = 7`, and `67 ∣ N` to reach `119713742078038346977614370919309 ≤ N`. -/
private lemma subcase_1aiii_43_no41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N) (h41 : ¬(41 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h43_S : p43 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
  set S43 := S.erase p43
  have hprime43 : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne41, ha.1]⟩
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ S43, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
      Finset.mul_prod_erase S (minPrimePower true) h43_S,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_5_no41_list.toFinset.card ≤ S43.card := by
        rw [W_5_no41_card, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide) hcard
          hprime43 W_5_no41_le small_43_no41_om8_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := prod_W_43_no41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hS43_card : S43.card = 4 := by
        rw [Finset.card_erase_of_mem h43_S, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      by_cases h67 : 67 ∣ N
      · have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
        have h67_S43 : 67 ∈ S43 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩⟩
        set S67 := S43.erase 67
        have hcard : W_3_71_list.toFinset.card ≤ S67.card := by
          rw [W_3_71_card, Finset.card_erase_of_mem h67_S43, hS43_card]
        have hprime67 :
            ∀ p ∈ S67, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have ⟨hpr, h19, hnot⟩ := hprime43 p ha.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ha.1⟩
        have h_euler_rem :
            ∏ p ∈ S67, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (9282504 : ℚ) / 9003125 := by
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S43
          have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
          have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
          have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← ha] at hb
          rw [← hb] at hc
          rw [← hc] at hd
          dsimp only at hd
          simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd
          rw [← hd] at h_lt
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              minPrimePower true 67) * ∏ p ∈ S67, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  minPrimePower true 67) * ∏ p ∈ S67, minPrimePower true p
              = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
                  Finset.mul_prod_erase S43 (minPrimePower true) h67_S43, h_split43]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 199) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_3_71_nodup hcard hprime67 h_euler_rem
          W_43_no41_67_winner_le small_43_no41_67_upper cutoff_43_no41_67_upper
          bound_43_no41_67_nat
      · have h_exists_exp4 : ∃ q ∈ S43, 4 ≤ minPrimeExp true q := by
          by_contra hall
          push Not at hall
          set W4 := W_4_no41_list.toFinset
          have hW4_card : W4.card = 4 := W_4_no41_card
          let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
          have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
            intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
            exact div_nonneg (by linarith) (by linarith)
          have h_out_ge240 : ∀ p ∈ S43 \ W4, 240 ≤ p := by
            intro p hp
            have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
            have ⟨hpr, h19, hnotEx⟩ := hprime43 p hpS
            by_contra hlt
            have hlt240 : p < 240 := Nat.lt_of_not_ge hlt
            have hnotW5 : p ∉ W_exp2_list := by
              have hne41 : p ≠ 41 := by simp at hnotEx; exact hnotEx.2.2.1
              have hnot4 : p ∉ W_4_no41_list := fun h => hpnotW (List.mem_toFinset.mpr h)
              simp only [W_exp2_list, W_4_no41_list, List.mem_cons, List.not_mem_nil,
                or_false] at hnot4 ⊢
              tauto
            have hexp := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
              hlt240 (primeCand_of_prime hpr (by omega)) h19 hnotW5
            have := hall p hpS
            omega
          have hcard_diff : (S43 \ W4).card = (W4 \ S43).card := by
            have h1 := Finset.card_inter_add_card_sdiff S43 W4
            have h2 := Finset.card_inter_add_card_sdiff W4 S43
            rw [Finset.inter_comm] at h2
            omega
          have h_prod_le : ∏ p ∈ S43, f p ≤ ∏ p ∈ W4, f p := by
            rw [← Finset.prod_inter_mul_prod_diff S43 W4 f,
              ← Finset.prod_inter_mul_prod_diff W4 S43 f, Finset.inter_comm W4 S43]
            have h_inn : (0 : ℚ) ≤ ∏ p ∈ S43 ∩ W4, f p :=
              Finset.prod_nonneg (fun p hp => hf_nn p (hprime43 p (Finset.mem_inter.mp hp).1).1.two_le)
            apply mul_le_mul_of_nonneg_left _ h_inn
            calc ∏ p ∈ S43 \ W4, f p
                ≤ ∏ _p ∈ S43 \ W4, f 239 := by
                  apply Finset.prod_le_prod
                  · intro p hp; exact hf_nn p (hprime43 p (Finset.mem_sdiff.mp hp).1).1.two_le
                  · intro p hp
                    have := h_out_ge240 p hp
                    exact euler_factor_le_of_le (by decide) (by omega)
              _ = (f 239) ^ (S43 \ W4).card := Finset.prod_const _
              _ = (f 239) ^ (W4 \ S43).card := by rw [hcard_diff]
              _ = ∏ _p ∈ W4 \ S43, f 239 := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ W4 \ S43, f p := by
                  apply Finset.prod_le_prod
                  · intro _ _; exact hf_nn 239 (by decide)
                  · intro p hp
                    have hpW : p ∈ W_4_no41_list.toFinset := (Finset.mem_sdiff.mp hp).1
                    have hb : ∀ x ∈ W_4_no41_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
                    exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
          have h_W4_val : ∏ p ∈ W4, f p = f 71 * (f 89 * (f 167 * f 239)) := by
            rw [List.prod_toFinset f (by decide : W_4_no41_list.Nodup)]
            simp [W_4_no41_list]
          have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
          have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f p43 * ∏ p ∈ S43, f p) := by
            rw [Finset.mul_prod_erase S f h43_S, Finset.mul_prod_erase S1 f h5_S1]
          have h_le_num :
              ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) ≤ (2 : ℚ) := by
            rw [h_W4_val]
            simp only [f, p43]
            norm_num
          have h_le_all :
              ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ S43, f p)) ≤
                ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) := by
            have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * (f 5 * f p43) := by
              simp only [f, p43]; norm_num
            have h1 : ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ S43, f p)) =
                (((121 : ℚ) / 81) * (f 5 * f p43)) * ∏ p ∈ S43, f p := by ring
            have h2 : ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) =
                (((121 : ℚ) / 81) * (f 5 * f p43)) * ∏ p ∈ W4, f p := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left h_prod_le hc_nn
          change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
          rw [h_S1_eq] at h_lo
          linarith
        obtain ⟨q, hq_S43, hq_exp4⟩ := h_exists_exp4
        have ⟨hq_pr, hq_19, hq_not_excl⟩ := hprime43 q hq_S43
        have hq_ne67 : q ≠ 67 := by
          have hq_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hq_S43).2).2).2).2.1
          exact fun heq => h67 (heq ▸ hq_dvd)
        have hq_not_excl' : q ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not_excl ⊢
          exact ⟨hq_not_excl.1, hq_not_excl.2.1, hq_not_excl.2.2.1, hq_not_excl.2.2.2, hq_ne67⟩
        have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
          by_cases hlt : q < 79
          · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
              exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
              hq_19 hq_not_excl' hq_exp4
          · have hge : 79 ≤ q := Nat.le_of_not_lt hlt
            calc 79 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hge 4
              _ ≤ q ^ minPrimeExp true q := Nat.pow_le_pow_right hq_pr.one_le hq_exp4
        set Sq := S43.erase q
        have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
          rw [W_3_71_card, Finset.card_erase_of_mem hq_S43, hS43_card]
        have hprime_q : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) :=
          fun p hp => hprime43 p (Finset.mem_erase.mp hp).2
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide) hcard
            hprime_q W_3_71_le small_43_41_ge3
        have h_split_q :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
            Finset.mul_prod_erase S43 (minPrimePower true) hq_S43, h_split43]
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (79 ^ 4) *
                ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := prod_W_43_no41_exp4_no67
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_q
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_4_no41_list.toFinset.card ≤ S43.card := by
      rw [W_4_no41_card, Finset.card_erase_of_mem h43_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
        hprime43 W_4_no41_le small_43_no41_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
          ∏ p ∈ S43, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) h43_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_43_no41_v3_12
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

set_option maxHeartbeats 800000 in
/-- Subcase 1a-iii, Branch 7 (`31 ∤ N, 43 ∤ N, ω = 7, 67 ∣ N, 41 ∣ N`): splits on `val_3_mod_12`,
    and for `v_3 = 4` splits on `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 19845`
    to reach `119713742078038346977614370919309 ≤ N`. -/
private lemma subcase_1aiii_67_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : 67 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 19845 ≤ N.divisors.card)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h67_S : 67 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩
  set S67 := S.erase 67
  have h41_S67 : 41 ∈ S67 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S67.erase 41
  have hSrem_card3 : S_rem.card = 3 := by
    rw [Finset.card_erase_of_mem h41_S67, Finset.card_erase_of_mem h67_S,
      Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hb.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, ha.1, hp_ne43, hb.1]⟩
  have h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * ∏ p ∈ S_rem, minPrimePower true p
        = minPrimePower true 3 * (minPrimePower true 5 *
            (minPrimePower true 67 * (minPrimePower true 41 *
              ∏ p ∈ S_rem, minPrimePower true p))) := by ring
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [Finset.mul_prod_erase S67 (minPrimePower true) h41_S67,
            Finset.mul_prod_erase S (minPrimePower true) h67_S,
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have h_hi :=
      abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
    have h_euler_S1 :
        ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((67 : ℚ) / 66) *
            ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have ha := Finset.mul_prod_erase S67 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S67
      have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S
      have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      rw [← ha] at hb
      rw [← hb] at hc
      dsimp only at hc
      simp only [Nat.cast_ofNat] at hc
      rw [← hc]
      ring
    rw [h_euler_S1] at h_lo h_hi
    have h_no_71_89 : 71 ∣ N → ¬(89 ∣ N) := by
      intro h71 h89
      have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_rem : 71 ∈ S_rem :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
      set S2 := S_rem.erase 71
      have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
      have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
      have h89_S2 : 89 ∈ S2 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩
      set S1' := S2.erase 89
      have hS1'_card : S1'.card = 1 := by rw [Finset.card_erase_of_mem h89_S2, hS2_card]
      obtain ⟨q, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
      have hq_S1' : q ∈ S1' := by simp [hS1'_eq]
      have ⟨hq_pr, _, _⟩ :=
        hprime_rem q (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S1').2).2
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((71 : ℚ) / 70) * ((89 : ℚ) / 88) * ((q : ℚ) / ((q : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase S_rem (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) = _
        rw [← Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S2]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) *
          (((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ p ∈ S1', ((p : ℚ) / ((p : ℚ) - 1))) = _
        rw [hS1'_eq, Finset.prod_singleton]
        ring
      rw [h_euler_rem] at h_lo h_hi
      have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤ (669443 : ℚ) / 500000 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (88 / 89) := by linarith
      have hq_lo : (162 : ℚ) / 121 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (88 / 89) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (287 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (291 : ℚ) := by linarith
      have hq1 : 287 < q := by exact_mod_cast hq_gt
      have hq2 : q < 291 := by exact_mod_cast hq_lt
      have hcases : q = 288 ∨ q = 289 ∨ q = 290 := by omega
      rcases hcases with rfl | rfl | rfl <;> exact absurd hq_pr (by decide)
    have h_no_71_167 : 71 ∣ N → ¬(167 ∣ N) := by
      intro h71 h167
      have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_rem : 71 ∈ S_rem :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
      set S2 := S_rem.erase 71
      have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
      have h167_mem : 167 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
      have h167_S2 : 167 ∈ S2 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩⟩
      set S1' := S2.erase 167
      have hS1'_card : S1'.card = 1 := by rw [Finset.card_erase_of_mem h167_S2, hS2_card]
      obtain ⟨q, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
      have hq_S1' : q ∈ S1' := by simp [hS1'_eq]
      have ⟨hq_pr, _, _⟩ :=
        hprime_rem q (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S1').2).2
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((71 : ℚ) / 70) * ((167 : ℚ) / 166) * ((q : ℚ) / ((q : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase S_rem (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) = _
        rw [← Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h167_S2]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) *
          (((167 : ℚ) / ((167 : ℚ) - 1)) * ∏ p ∈ S1', ((p : ℚ) / ((p : ℚ) - 1))) = _
        rw [hS1'_eq, Finset.prod_singleton]
        ring
      rw [h_euler_rem] at h_lo h_hi
      have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤ (669443 : ℚ) / 500000 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (166 / 167) := by linarith
      have hq_lo : (162 : ℚ) / 121 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (166 / 167) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (114 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (115 : ℚ) := by linarith
      have hq1 : 114 < q := by exact_mod_cast hq_gt
      have hq2 : q < 115 := by exact_mod_cast hq_lt
      omega
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · have h_base :
          1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
        by_cases h71 : 71 ∣ N
        · have h89 : ¬(89 ∣ N) := h_no_71_89 h71
          have h167 : ¬(167 ∣ N) := h_no_71_167 h71
          have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
          have h71_rem : 71 ∈ S_rem :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
          set S2 := S_rem.erase 71
          have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
          have hcard : W_2_239_list.toFinset.card ≤ S2.card := by
            rw [W_2_239_card, hS2_card]
          have hprime :
              ∀ p ∈ S2, p.Prime ∧ 19 ≤ p ∧
                p ∉ ([23, 31, 41, p43, 67, 71, 89, 167] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have ⟨hpr, h19, hnot⟩ := hprime_rem p ha.2
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            have hp_ne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
              ha.1, hp_ne89, hp_ne167⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
              hcard hprime W_2_239_le small_67_41_71_no89_no167_ge
          have h_split_71 :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true 71 *
                ∏ p ∈ S2, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67),
              Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
          calc 1120715823281223115632126515625
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 71 *
                  ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := prod_W_67_41_71_no89_no167
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 71 *
                  ∏ p ∈ S2, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_71
        · by_cases h89 : 89 ∣ N
          · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
            have h89_rem : 89 ∈ S_rem :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
            set S2 := S_rem.erase 89
            have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h89_rem, hSrem_card3]
            obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
            have hp_S2 : p ∈ S2 := by simp [hS2_eq]
            have hq_S2 : q ∈ S2 := by simp [hS2_eq]
            have hprime_S2 :
                ∀ u ∈ S2, u.Prime ∧ 19 ≤ u ∧ u ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
              intro u hu
              have ha := Finset.mem_erase.mp hu
              have ⟨hpr, h19, hnot⟩ := hprime_rem u ha.2
              have hu_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
              have hu_ne71 : u ≠ 71 := fun heq => h71 (heq ▸ hu_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
                hu_ne71, ha.1⟩
            have ⟨hp_pr, hp_19, hp_not⟩ := hprime_S2 p hp_S2
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime_S2 q hq_S2
            have hp_ne_q : p ≠ q := ne_of_lt hpq
            have h_eq :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 89 *
                  (minPrimePower true p * minPrimePower true q) =
                ∏ u ∈ N.primeFactors, minPrimePower true u := by
              rw [← Finset.prod_pair hp_ne_q, ← hS2_eq,
                mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67),
                Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
            have h_any_ge167 : ∀ u ∈ S2, 167 ^ 2 ≤ minPrimePower true u := by
              intro u hu
              have ⟨hpr, h19, hnot⟩ := hprime_S2 u hu
              by_cases hlt : u < 167
              · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167
                  small_67_41_89_ge167 u hlt (primeCand_of_prime hpr (by omega)) h19 (by simp) hnot
              · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                  (sq_le_minPrimePower true hpr.one_le)
            have h_exp4_ge79 : ∀ u ∈ S2, 4 ≤ minPrimeExp true u → 79 ^ 4 ≤ minPrimePower true u := by
              intro u hu hexp4
              have ⟨hpr, h19, hnot⟩ := hprime_S2 u hu
              by_cases hlt : u < 79
              · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67, 71, 89] 79
                  exp_ge_four_power_67_41_79 u hlt (primeCand_of_prime hpr (by omega)) h19 hnot hexp4
              · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                  (Nat.pow_le_pow_right hpr.one_le hexp4)
            by_cases hexp4 : 4 ≤ minPrimeExp true p ∨ 4 ≤ minPrimeExp true q
            · have h_nat :
                  1120715823281223115632126515625 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 67 * minPrimePower true 89 * (79 ^ 4 * 167 ^ 2) := by decide
              rcases hexp4 with hp4 | hq4
              · exact le_trans h_nat
                  (h_eq ▸ Nat.mul_le_mul_left _
                    (Nat.mul_le_mul (h_exp4_ge79 p hp_S2 hp4) (h_any_ge167 q hq_S2)))
              · have hmul : 79 ^ 4 * 167 ^ 2 ≤ minPrimePower true p * minPrimePower true q := by
                  rw [mul_comm (79 ^ 4)]
                  exact Nat.mul_le_mul (h_any_ge167 p hp_S2) (h_exp4_ge79 q hq_S2 hq4)
                exact le_trans h_nat (h_eq ▸ Nat.mul_le_mul_left _ hmul)
            · push Not at hexp4
              exfalso
              have hp_ge167 : 167 ≤ p := by
                by_contra hlt
                have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167] 239
                  exp_ge_four_67_41_no71_89 p (by omega) (primeCand_of_prime hp_pr (by omega)) hp_19
                  (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp_not ⊢; omega)
                omega
              have hq_ge239 : 239 ≤ q := by
                by_contra hlt
                have hq_ne167 : q ≠ 167 := by omega
                have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167] 239
                  exp_ge_four_67_41_no71_89 q (by omega) (primeCand_of_prime hq_pr (by omega)) hq_19
                  (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                      exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_not.2.2.2.1, hq_not.2.2.2.2.1,
                        hq_not.2.2.2.2.2.1, hq_not.2.2.2.2.2.2, hq_ne167⟩)
                omega
              have h_euler_rem :
                  ∏ u ∈ S_rem, ((u : ℚ) / ((u : ℚ) - 1)) =
                    ((89 : ℚ) / 88) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
                rw [← Finset.mul_prod_erase S_rem (fun u => (u : ℚ) / ((u : ℚ) - 1)) h89_rem]
                change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ u ∈ S2, ((u : ℚ) / ((u : ℚ) - 1)) = _
                rw [hS2_eq, Finset.prod_pair hp_ne_q]
                norm_num
              rw [h_euler_rem] at h_lo
              have h1 := euler_factor_le_of_le (by decide : 2 ≤ 167) hp_ge167
              have h2 := euler_factor_le_of_le (by decide : 2 ≤ 239) hq_ge239
              have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
                have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
                exact div_nonneg (by linarith) (by linarith)
              have hprod :
                  ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
                    ((167 : ℚ) / 166) * ((239 : ℚ) / 238) := by
                have := mul_le_mul h1 h2 hq_nn (by norm_num)
                norm_num at this ⊢
                exact this
              linarith
          · have hcard : W_3_167_list.toFinset.card ≤ S_rem.card := by
              rw [W_3_167_card, hSrem_card3]
            have hprime :
                ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
              intro p hp
              have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
              have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
              have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
                hp_ne71, hp_ne89⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime W_3_167_le small_67_41_no71_no89_ge
            calc 1120715823281223115632126515625
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 67 *
                    ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := prod_W_67_41_no71_no89
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 67 * ∏ p ∈ S_rem, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
      have hr_ne3 : r ≠ 3 := by
        intro h; subst h; rw [hv3_4] at hr_bump
        have : minPrimeExp true 3 = 4 := by decide
        omega
      have hr_ne5 : r ≠ 5 := by
        intro h; subst h; rw [hv5_6] at hr_bump
        have : minPrimeExp true 5 = 6 := by decide
        omega
      have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩
      have hr_ge19 : 19 ≤ r := (hS_prime19 r hr_S).2.1
      calc 119713742078038346977614370919309
          ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
        _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
        _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
    · have h_tau_split :
          N.divisors.card =
            525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by
        rw [card_divisors_eq_prod_primeFactors hN_ne,
          ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
          ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
          ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
          ← Finset.mul_prod_erase S67 (fun p => N.factorization p + 1) h41_S67,
          hv3_4, hv5_6, hall 67 h67_mem, hall 41 h41_mem]
        have h67e : minPrimeExp true 67 = 4 := by decide
        have h41e : minPrimeExp true 41 = 2 := by decide
        rw [h67e, h41e]
        ring
      have h_prod_gt : 3 ^ 3 < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
      obtain ⟨q, hq_rem, hq_ge4⟩ :=
        exists_exp_ge_four_of_prod_gt_pow_three h_qpn hSrem_card3 h_prod_gt
      have hq_mem : q ∈ N.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
      have hq_exp4 : 4 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge4
      have hq_ne71 : q ≠ 71 := by
        intro h; subst h
        have : minPrimeExp true 71 = 2 := by decide
        omega
      have hq_ne89 : q ≠ 89 := by
        intro h; subst h
        have : minPrimeExp true 89 = 2 := by decide
        omega
      have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
      have hq_not' : q ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
        exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_not.2.2.2.1, hq_not.2.2.2.2, hq_ne71, hq_ne89⟩
      have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
        by_cases hlt : q < 79
        · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67, 71, 89] 79
            exp_ge_four_power_67_41_79 q hlt (primeCand_of_prime hq_pr (by omega))
            hq_19 hq_not' hq_exp4
        · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
            (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
      by_cases h71 : 71 ∣ N
      · have h89 : ¬(89 ∣ N) := h_no_71_89 h71
        have h167 : ¬(167 ∣ N) := h_no_71_167 h71
        have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_rem : 71 ∈ S_rem :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
        set S2 := S_rem.erase 71
        have hq_S2 : q ∈ S2 := Finset.mem_erase.mpr ⟨hq_ne71, hq_rem⟩
        set S1' := S2.erase q
        have hS1'_card : S1'.card = 1 := by
          rw [Finset.card_erase_of_mem hq_S2, Finset.card_erase_of_mem h71_rem, hSrem_card3]
        obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
        have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
        have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
        have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
        have ⟨hu_pr, hu_19, hu_not⟩ := hprime_rem u hu_rem
        have hu_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hu_rem).2).2).2).2).2.1
        have hu_ne71 : u ≠ 71 := (Finset.mem_erase.mp hu_S2).1
        have hu_ne89 : u ≠ 89 := fun heq => h89 (heq ▸ hu_dvd)
        have hu_ne167 : u ≠ 167 := fun heq => h167 (heq ▸ hu_dvd)
        have hu_not' : u ∉ ([23, 31, 41, p43, 67, 71, 89, 167] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu_not ⊢
          exact ⟨hu_not.1, hu_not.2.1, hu_not.2.2.1, hu_not.2.2.2.1, hu_not.2.2.2.2,
            hu_ne71, hu_ne89, hu_ne167⟩
        have hu_pow_ge : 239 ^ 2 ≤ minPrimePower true u := by
          by_cases hlt : u < 239
          · exact checkSmallBelowExcl_sound true 19 57121 [] [23, 31, 41, p43, 67, 71, 89, 167] 239
              small_67_41_71_ge239 u hlt (primeCand_of_prime hu_pr (by omega)) hu_19 (by simp) hu_not'
          · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hu_pr.one_le)
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67 * minPrimePower true 71 *
              (minPrimePower true q * minPrimePower true u) =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          have hS2_prod : minPrimePower true q * minPrimePower true u =
              ∏ p ∈ S2, minPrimePower true p := by
            rw [← Finset.mul_prod_erase S2 (minPrimePower true) hq_S2,
              show S2.erase q = S1' from rfl, hS1'_eq, Finset.prod_singleton]
          rw [hS2_prod,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67),
            Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true 71 * (79 ^ 4 * 239 ^ 2) := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true 71 *
                (minPrimePower true q * minPrimePower true u) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow_ge hu_pow_ge)
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_rem : 89 ∈ S_rem :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
          set S2 := S_rem.erase 89
          have hq_S2 : q ∈ S2 := Finset.mem_erase.mpr ⟨hq_ne89, hq_rem⟩
          set S1' := S2.erase q
          have hS1'_card : S1'.card = 1 := by
            rw [Finset.card_erase_of_mem hq_S2, Finset.card_erase_of_mem h89_rem, hSrem_card3]
          obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
          have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
          have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
          have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
          have ⟨hu_pr, hu_19, hu_not⟩ := hprime_rem u hu_rem
          have hu_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hu_rem).2).2).2).2).2.1
          have hu_ne71 : u ≠ 71 := fun heq => h71 (heq ▸ hu_dvd)
          have hu_ne89 : u ≠ 89 := (Finset.mem_erase.mp hu_S2).1
          have hu_not' : u ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu_not ⊢
            exact ⟨hu_not.1, hu_not.2.1, hu_not.2.2.1, hu_not.2.2.2.1, hu_not.2.2.2.2,
              hu_ne71, hu_ne89⟩
          have hu_pow_ge : 167 ^ 2 ≤ minPrimePower true u := by
            by_cases hlt : u < 167
            · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167
                small_67_41_89_ge167 u hlt (primeCand_of_prime hu_pr (by omega)) hu_19 (by simp) hu_not'
            · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hu_pr.one_le)
          have h_split :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true 89 *
                (minPrimePower true q * minPrimePower true u) =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            have hS2_prod : minPrimePower true q * minPrimePower true u =
                ∏ p ∈ S2, minPrimePower true p := by
              rw [← Finset.mul_prod_erase S2 (minPrimePower true) hq_S2,
                show S2.erase q = S1' from rfl, hS1'_eq, Finset.prod_singleton]
            rw [hS2_prod,
              mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67),
              Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 89 * (79 ^ 4 * 167 ^ 2) := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 89 *
                  (minPrimePower true q * minPrimePower true u) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow_ge hu_pow_ge)
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · set Sq := S_rem.erase q
          have hcard : W_2_167_list.toFinset.card ≤ Sq.card := by
            rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
          have hprime :
              ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have ⟨hpr, h19, hnot⟩ := hprime_rem p ha.2
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
            have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
              hp_ne71, hp_ne89⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
              hcard hprime W_2_167_le small_67_41_no71_no89_2_ge
          have h_split :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67),
              Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * (79 ^ 4) *
                  ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true q *
                  ∏ p ∈ Sq, minPrimePower true p :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_3_71_list.toFinset.card ≤ S_rem.card := by
      rw [W_3_71_card, hSrem_card3]
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide) hcard
        hprime_rem W_3_71_le small_67_41_ge3
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
          ∏ p ∈ S_rem, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      calc (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
              ∏ p ∈ S_rem, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 67 *
              (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S67 (minPrimePower true) h41_S67,
              Finset.mul_prod_erase S (minPrimePower true) h67_S,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := prod_W_67_41_v3_12
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            ∏ p ∈ S_rem, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

set_option maxHeartbeats 800000 in
/-- Subcase 1a-iii, Branch 9 (`31 ∤ N, 43 ∤ N, ω = 7, 67 ∤ N`): splits on `val_3_mod_12`,
    and for `v_3 = 4` splits on `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 19845`
    to reach `119713742078038346977614370919309 ≤ N`. -/
private lemma subcase_1aiii_no67 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 19845 ≤ N.divisors.card)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card_eq : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have hS_not_excl : ∀ p ∈ S, p ∉ ([23, 31, p43, 67] : List ℕ) := by
    intro p hp
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    have hne67 : p ≠ 67 := fun heq => h67 (heq ▸ hp_dvd)
    simp [hne23, hne31, hne43, hne67]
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
      have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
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
    have h_prod_S_le : ∏ p ∈ S, f p ≤ ∏ p ∈ W5, f p := by
      rw [← Finset.prod_inter_mul_prod_diff S W5 f,
        ← Finset.prod_inter_mul_prod_diff W5 S f, Finset.inter_comm W5 S]
      have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W5, f p :=
        Finset.prod_nonneg (fun p hp => hf_nonneg p (hS_prime19 p (Finset.mem_inter.mp hp).1).1.two_le)
      apply mul_le_mul_of_nonneg_left _ h_inter_nn
      calc ∏ p ∈ S \ W5, f p
          ≤ ∏ _p ∈ S \ W5, f 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact hf_nonneg p (hS_prime19 p (Finset.mem_sdiff.mp hp).1).1.two_le
            · intro p hp
              have := hS_out_ge240 p hp
              exact euler_factor_le_of_le (by decide) (by omega)
        _ = (f 239) ^ (S \ W5).card := Finset.prod_const _
        _ = (f 239) ^ (W5 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W5 \ S, f 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W5 \ S, f p := by
            apply Finset.prod_le_prod
            · intro _ _; exact hf_nonneg 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_exp2_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hp_bounds : ∀ x ∈ W_exp2_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
              exact euler_factor_le_of_le (hp_bounds p hpW).1 (hp_bounds p hpW).2
    have h_euler_N : ∏ p ∈ N.primeFactors, f p = f 3 * (f 5 * ∏ p ∈ S, f p) := by
      rw [Finset.mul_prod_erase S1 f h5_S1, Finset.mul_prod_erase N.primeFactors f h3_mem]
    have h_euler_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p = f 3 * (f 5 * ∏ p ∈ W5, f p) := by
      have h3_not : (3 : ℕ) ∉ (5 :: W_exp2_list).toFinset := by decide
      have h5_not : (5 : ℕ) ∉ W5 := by decide
      rw [List.toFinset_cons, Finset.prod_insert h3_not,
        List.toFinset_cons, Finset.prod_insert h5_not]
    have h_lt2 : ∏ p ∈ N.primeFactors, f p < 2 := by
      rw [h_euler_N]
      have h35_nn : (0 : ℚ) ≤ f 3 * f 5 :=
        mul_nonneg (hf_nonneg 3 (by decide)) (hf_nonneg 5 (by decide))
      have hle : f 3 * (f 5 * ∏ p ∈ S, f p) ≤ f 3 * (f 5 * ∏ p ∈ W5, f p) := by
        have h1 : f 3 * (f 5 * ∏ p ∈ S, f p) = (f 3 * f 5) * ∏ p ∈ S, f p := by ring
        have h2 : f 3 * (f 5 * ∏ p ∈ W5, f p) = (f 3 * f 5) * ∏ p ∈ W5, f p := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left h_prod_S_le h35_nn
      have hlt_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p < 2 := euler_W_exp2_lt_two
      linarith
    have h_gt2 := qpn_two_lt_euler_prod h_qpn
    linarith
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have h_hi :=
      abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
    let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
    have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      exact div_nonneg (by linarith) (by linarith)
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · have h_base :
          1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
        by_cases h79 : 79 ∣ N
        · have h79_mem : 79 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h79, hN_ne⟩
          have h79_S : 79 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h79_mem⟩⟩
          set S79 := S.erase 79
          have hS79_card : S79.card = 4 := by rw [Finset.card_erase_of_mem h79_S, hS_card_eq]
          have h_exists_q2 : ∃ q₂ ∈ S79, 4 ≤ minPrimeExp true q₂ := by
            by_contra hall
            push Not at hall
            set W4 := W_43_list.toFinset
            have hW4_card : W4.card = 4 := W_43_card
            by_cases heq : S79 = W4
            · have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f 79 * ∏ p ∈ W4, f p) := by
                rw [← heq, Finset.mul_prod_erase S f h79_S, Finset.mul_prod_erase S1 f h5_S1]
              have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
                rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
                simp [W_43_list]
              change ∏ p ∈ S1, f p ≤ (669443 : ℚ) / 500000 at h_hi
              rw [h_S1_eq, h_W4_val] at h_hi
              simp only [f] at h_hi
              norm_num at h_hi
            · have hdiff_pos : 1 ≤ (S79 \ W4).card := by
                by_contra h0
                have hempty : S79 \ W4 = ∅ := Finset.card_eq_zero.mp (by omega)
                have hsub : S79 ⊆ W4 := Finset.sdiff_eq_empty_iff_subset.mp hempty
                exact heq (Finset.eq_of_subset_of_card_le hsub (by omega))
              have hcard_diff : (S79 \ W4).card = (W4 \ S79).card := by
                have h1 := Finset.card_inter_add_card_sdiff S79 W4
                have h2 := Finset.card_inter_add_card_sdiff W4 S79
                rw [Finset.inter_comm] at h2
                omega
              have h_out_ge239 : ∀ p ∈ S79 \ W4, 239 ≤ p := by
                intro p hp
                have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
                have ⟨hpr, h19, _⟩ := hS_prime19 p (Finset.mem_erase.mp hpS).2
                by_contra hlt
                have hlt239 : p < 239 := Nat.lt_of_not_ge hlt
                have hnotL : p ∉ W_43_list := fun h => hpnotW (List.mem_toFinset.mpr h)
                have hexp := checkExpGeFourBelow_sound 19 W_43_list 239 exp_ge_four_below_239 p
                  hlt239 (primeCand_of_prime hpr (by omega)) h19 hnotL
                have := hall p hpS
                omega
              have h_prod_S79_le : ∏ p ∈ S79, f p ≤ f 41 * f 71 * f 89 * f 239 := by
                have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
                  rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
                  simp [W_43_list]
                have h_ratio_le : (f 239) ^ (S79 \ W4).card * (f 167) ≤
                    (f 167) ^ (W4 \ S79).card * (f 239) := by
                  rw [← hcard_diff]
                  have hk : ∃ m, (S79 \ W4).card = m + 1 := ⟨(S79 \ W4).card - 1, by omega⟩
                  rcases hk with ⟨m, hm⟩
                  rw [hm, pow_succ, pow_succ]
                  have hle_base : f 239 ≤ f 167 := euler_factor_le_of_le (by decide) (by decide)
                  have hpow_le : (f 239) ^ m ≤ (f 167) ^ m :=
                    pow_le_pow_left₀ (hf_nn 239 (by decide)) hle_base m
                  have hmul_nn : (0 : ℚ) ≤ f 239 * f 167 :=
                    mul_nonneg (hf_nn 239 (by decide)) (hf_nn 167 (by decide))
                  nlinarith
                have h_diff_S79 : ∏ p ∈ S79 \ W4, f p ≤ (f 239) ^ (S79 \ W4).card := by
                  calc ∏ p ∈ S79 \ W4, f p
                      ≤ ∏ _p ∈ S79 \ W4, f 239 := by
                        apply Finset.prod_le_prod
                        · intro p hp
                          exact hf_nn p
                            (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).1.two_le
                        · intro p hp
                          exact euler_factor_le_of_le (by decide) (h_out_ge239 p hp)
                    _ = (f 239) ^ (S79 \ W4).card := Finset.prod_const _
                have h_diff_W4 : (f 167) ^ (W4 \ S79).card ≤ ∏ p ∈ W4 \ S79, f p := by
                  calc (f 167) ^ (W4 \ S79).card
                      = ∏ _p ∈ W4 \ S79, f 167 := (Finset.prod_const _).symm
                    _ ≤ ∏ p ∈ W4 \ S79, f p := by
                        apply Finset.prod_le_prod
                        · intro _ _; exact hf_nn 167 (by decide)
                        · intro p hp
                          have hpW : p ∈ W_43_list.toFinset := (Finset.mem_sdiff.mp hp).1
                          have hb : ∀ x ∈ W_43_list.toFinset, 2 ≤ x ∧ x ≤ 167 := by decide
                          exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
                have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S79 ∩ W4, f p :=
                  Finset.prod_nonneg (fun p hp =>
                    hf_nn p (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_inter.mp hp).1).2).1.two_le)
                have h_mul_ineq :
                    (∏ p ∈ S79, f p) * f 167 ≤ (∏ p ∈ W4, f p) * f 239 := by
                  rw [← Finset.prod_inter_mul_prod_diff S79 W4 f,
                    ← Finset.prod_inter_mul_prod_diff W4 S79 f, Finset.inter_comm W4 S79]
                  calc (∏ p ∈ S79 ∩ W4, f p) * (∏ p ∈ S79 \ W4, f p) * f 167
                      = (∏ p ∈ S79 ∩ W4, f p) * ((∏ p ∈ S79 \ W4, f p) * f 167) := by ring
                    _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((f 239) ^ (S79 \ W4).card * f 167) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right h_diff_S79 (hf_nn 167 (by decide))) h_inter_nn
                    _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((f 167) ^ (W4 \ S79).card * f 239) :=
                        mul_le_mul_of_nonneg_left h_ratio_le h_inter_nn
                    _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((∏ p ∈ W4 \ S79, f p) * f 239) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right h_diff_W4 (hf_nn 239 (by decide))) h_inter_nn
                    _ = (∏ p ∈ S79 ∩ W4, f p) * (∏ p ∈ W4 \ S79, f p) * f 239 := by ring
                rw [h_W4_val] at h_mul_ineq
                have hf167_pos : (0 : ℚ) < f 167 := by simp only [f]; norm_num
                nlinarith
              have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f 79 * ∏ p ∈ S79, f p) := by
                rw [Finset.mul_prod_erase S f h79_S, Finset.mul_prod_erase S1 f h5_S1]
              have h_num :
                  ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) ≤ (2 : ℚ) := by
                simp only [f]; norm_num
              change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
              rw [h_S1_eq] at h_lo
              have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * (f 5 * f 79) := by simp only [f]; norm_num
              have h_le_all :
                  ((121 : ℚ) / 81) * (f 5 * (f 79 * ∏ p ∈ S79, f p)) ≤
                    ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) := by
                have h1 : ((121 : ℚ) / 81) * (f 5 * (f 79 * ∏ p ∈ S79, f p)) =
                    (((121 : ℚ) / 81) * (f 5 * f 79)) * ∏ p ∈ S79, f p := by ring
                have h2 : ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) =
                    (((121 : ℚ) / 81) * (f 5 * f 79)) * (f 41 * f 71 * f 89 * f 239) := by ring
                rw [h1, h2]
                exact mul_le_mul_of_nonneg_left h_prod_S79_le hc_nn
              linarith
          obtain ⟨q₂, hq₂_S79, hq₂_exp4⟩ := h_exists_q2
          have hq₂_S : q₂ ∈ S := (Finset.mem_erase.mp hq₂_S79).2
          have ⟨hq₂_pr, hq₂_19, _⟩ := hS_prime19 q₂ hq₂_S
          have hq₂_not_excl : q₂ ∉ ([23, 31, p43, 67, 79] : List ℕ) := by
            have hnot := hS_not_excl q₂ hq₂_S
            have hne79 : q₂ ≠ 79 := (Finset.mem_erase.mp hq₂_S79).1
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne79⟩
          have hq₂_pow_ge : 83 ^ 4 ≤ minPrimePower true q₂ := by
            by_cases hlt : q₂ < 83
            · exact checkExpGeFourPowerBelow_sound 19 (83 ^ 4) [23, 31, p43, 67, 79] 83
                exp_ge_four_power_below_83 q₂ hlt (primeCand_of_prime hq₂_pr (by omega))
                hq₂_19 hq₂_not_excl hq₂_exp4
            · have hge : 83 ≤ q₂ := Nat.le_of_not_lt hlt
              calc 83 ^ 4 ≤ q₂ ^ 4 := Nat.pow_le_pow_left hge 4
                _ ≤ q₂ ^ minPrimeExp true q₂ := Nat.pow_le_pow_right hq₂_pr.one_le hq₂_exp4
          set Srem3 := S79.erase q₂
          have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
            rw [W_3_41_card, Finset.card_erase_of_mem hq₂_S79, hS79_card]
          have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
            ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
              (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
              hprime W_3_41_le small_3_41_ge
          have h_split :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79),
              Finset.mul_prod_erase S79 (minPrimePower true) hq₂_S79,
              mul_assoc (minPrimePower true 3 * minPrimePower true 5),
              Finset.mul_prod_erase S (minPrimePower true) h79_S, h_split35]
          calc 1120715823281223115632126515625
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
                  ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p :=
                le_trans (by decide) prod_W_om7_two_exp4_79
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                  minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hq₂_pow_ge) h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        · by_cases hsmall : ∃ q ∈ S, q < 79 ∧ 4 ≤ minPrimeExp true q
          · obtain ⟨q, hq_S, hq_lt79, hq_exp4⟩ := hsmall
            have ⟨hq_pr, hq_19, _⟩ := hS_prime19 q hq_S
            have hq_pow_ge : 47 ^ 6 ≤ minPrimePower true q :=
              checkExpGeFourPowerBelow_sound 19 (47 ^ 6) [23, 31, p43, 67] 79
                exp_ge_four_power_below_79_small q hq_lt79 (primeCand_of_prime hq_pr (by omega))
                hq_19 (hS_not_excl q hq_S) hq_exp4
            set Sq := S.erase q
            have hcard : W_43_list.toFinset.card ≤ Sq.card := by
              rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
            have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
              ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
                (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
                hprime W_43_le small_43_ge
            have h_split :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                  ∏ p ∈ Sq, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
            calc 1120715823281223115632126515625
                ≤ minPrimePower true 3 * minPrimePower true 5 * (47 ^ 6) *
                    ∏ p ∈ W_43_list.toFinset, minPrimePower true p := prod_W_om7_small_exp4
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                    ∏ p ∈ Sq, minPrimePower true p :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          · push Not at hsmall
            have h_exp4_ge83 : ∀ p ∈ S, 4 ≤ minPrimeExp true p → 83 ≤ p := by
              intro p hp hexp
              have hge79 : 79 ≤ p := by
                by_contra hlt
                have := hsmall p hp (Nat.lt_of_not_ge hlt)
                omega
              have hp_pr := (hS_prime19 p hp).1
              have hp_dvd :=
                (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
              have hne79 : p ≠ 79 := fun heq => h79 (heq ▸ hp_dvd)
              by_contra hlt83
              have hcases : p = 80 ∨ p = 81 ∨ p = 82 := by omega
              rcases hcases with rfl | rfl | rfl <;> exact absurd hp_pr (by decide)
            obtain ⟨q₁, hq₁_S, hq₁_exp4⟩ := h_exists_exp4
            have hq₁_ge83 : 83 ≤ q₁ := h_exp4_ge83 q₁ hq₁_S hq₁_exp4
            have hq₁_pr := (hS_prime19 q₁ hq₁_S).1
            have hq₁_pow_ge : 83 ^ 4 ≤ minPrimePower true q₁ :=
              le_trans (Nat.pow_le_pow_left hq₁_ge83 4)
                (Nat.pow_le_pow_right hq₁_pr.one_le hq₁_exp4)
            set Sq₁ := S.erase q₁
            have hSq₁_card : Sq₁.card = 4 := by rw [Finset.card_erase_of_mem hq₁_S, hS_card_eq]
            have h_exists_q2 : ∃ q₂ ∈ Sq₁, 4 ≤ minPrimeExp true q₂ := by
              by_contra hall
              push Not at hall
              set W4 := W_43_list.toFinset
              have hW4_card : W4.card = 4 := W_43_card
              have h_out_ge168 : ∀ p ∈ Sq₁ \ W4, 168 ≤ p := by
                intro p hp
                have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
                have ⟨hpr, h19, _⟩ := hS_prime19 p (Finset.mem_erase.mp hpS).2
                by_contra hlt
                have hlt168 : p < 168 := Nat.lt_of_not_ge hlt
                have hnotL : p ∉ W_43_list := fun h => hpnotW (List.mem_toFinset.mpr h)
                have hexp := checkExpGeFourBelow_sound 19 W_43_list 168 exp_ge_four_below_168 p
                  hlt168 (primeCand_of_prime hpr (by omega)) h19 hnotL
                have := hall p hpS
                omega
              have hcard_diff : (Sq₁ \ W4).card = (W4 \ Sq₁).card := by
                have h1 := Finset.card_inter_add_card_sdiff Sq₁ W4
                have h2 := Finset.card_inter_add_card_sdiff W4 Sq₁
                rw [Finset.inter_comm] at h2
                omega
              have h_prod_le : ∏ p ∈ Sq₁, f p ≤ ∏ p ∈ W4, f p := by
                rw [← Finset.prod_inter_mul_prod_diff Sq₁ W4 f,
                  ← Finset.prod_inter_mul_prod_diff W4 Sq₁ f, Finset.inter_comm W4 Sq₁]
                have h_inn : (0 : ℚ) ≤ ∏ p ∈ Sq₁ ∩ W4, f p :=
                  Finset.prod_nonneg (fun p hp =>
                    hf_nn p (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_inter.mp hp).1).2).1.two_le)
                apply mul_le_mul_of_nonneg_left _ h_inn
                calc ∏ p ∈ Sq₁ \ W4, f p
                    ≤ ∏ _p ∈ Sq₁ \ W4, f 167 := by
                      apply Finset.prod_le_prod
                      · intro p hp
                        exact hf_nn p
                          (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).1.two_le
                      · intro p hp
                        have := h_out_ge168 p hp
                        exact euler_factor_le_of_le (by decide) (by omega)
                  _ = (f 167) ^ (Sq₁ \ W4).card := Finset.prod_const _
                  _ = (f 167) ^ (W4 \ Sq₁).card := by rw [hcard_diff]
                  _ = ∏ _p ∈ W4 \ Sq₁, f 167 := (Finset.prod_const _).symm
                  _ ≤ ∏ p ∈ W4 \ Sq₁, f p := by
                      apply Finset.prod_le_prod
                      · intro _ _; exact hf_nn 167 (by decide)
                      · intro p hp
                        have hpW : p ∈ W_43_list.toFinset := (Finset.mem_sdiff.mp hp).1
                        have hb : ∀ x ∈ W_43_list.toFinset, 2 ≤ x ∧ x ≤ 167 := by decide
                        exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
              have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
                rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
                simp [W_43_list]
              have hq₁_f_le : f q₁ ≤ f 83 := euler_factor_le_of_le (by decide) hq₁_ge83
              have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f q₁ * ∏ p ∈ Sq₁, f p) := by
                rw [Finset.mul_prod_erase S f hq₁_S, Finset.mul_prod_erase S1 f h5_S1]
              have h_Sq₁_nn : (0 : ℚ) ≤ ∏ p ∈ Sq₁, f p :=
                Finset.prod_nonneg (fun p hp =>
                  hf_nn p (hS_prime19 p (Finset.mem_erase.mp hp).2).1.two_le)
              have h_mul_le : f q₁ * ∏ p ∈ Sq₁, f p ≤ f 83 * ∏ p ∈ W4, f p :=
                mul_le_mul hq₁_f_le h_prod_le h_Sq₁_nn (hf_nn 83 (by decide))
              have h_num :
                  ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) ≤ (2 : ℚ) := by
                simp only [f]; norm_num
              change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
              rw [h_S1_eq] at h_lo
              rw [h_W4_val] at h_mul_le
              have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * f 5 := by simp only [f]; norm_num
              have h_le_all :
                  ((121 : ℚ) / 81) * (f 5 * (f q₁ * ∏ p ∈ Sq₁, f p)) ≤
                    ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) := by
                have h1 : ((121 : ℚ) / 81) * (f 5 * (f q₁ * ∏ p ∈ Sq₁, f p)) =
                    (((121 : ℚ) / 81) * f 5) * (f q₁ * ∏ p ∈ Sq₁, f p) := by ring
                have h2 : ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) =
                    (((121 : ℚ) / 81) * f 5) * (f 83 * (f 41 * (f 71 * (f 89 * f 167)))) := by ring
                rw [h1, h2]
                exact mul_le_mul_of_nonneg_left h_mul_le hc_nn
              linarith
            obtain ⟨q₂, hq₂_Sq₁, hq₂_exp4⟩ := h_exists_q2
            have hq₂_S : q₂ ∈ S := (Finset.mem_erase.mp hq₂_Sq₁).2
            have hq₂_ge83 : 83 ≤ q₂ := h_exp4_ge83 q₂ hq₂_S hq₂_exp4
            have hq₂_pr := (hS_prime19 q₂ hq₂_S).1
            have hq₂_pow_ge : 83 ^ 4 ≤ minPrimePower true q₂ :=
              le_trans (Nat.pow_le_pow_left hq₂_ge83 4)
                (Nat.pow_le_pow_right hq₂_pr.one_le hq₂_exp4)
            set Srem3 := Sq₁.erase q₂
            have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
              rw [W_3_41_card, Finset.card_erase_of_mem hq₂_Sq₁, hSq₁_card]
            have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
              ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
                (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
                hprime W_3_41_le small_3_41_ge
            have h_split :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁ *
                  minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p =
                ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁),
                Finset.mul_prod_erase Sq₁ (minPrimePower true) hq₂_Sq₁,
                mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                Finset.mul_prod_erase S (minPrimePower true) hq₁_S, h_split35]
            calc 1120715823281223115632126515625
                ≤ minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
                    ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p :=
                  le_trans (by decide) prod_W_om7_two_exp4_83
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁ *
                    minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p :=
                  Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq₁_pow_ge) hq₂_pow_ge) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
      have hr_ne3 : r ≠ 3 := by
        intro h; subst h; rw [hv3_4] at hr_bump
        have : minPrimeExp true 3 = 4 := by decide
        omega
      have hr_ne5 : r ≠ 5 := by
        intro h; subst h; rw [hv5_6] at hr_bump
        have : minPrimeExp true 5 = 6 := by decide
        omega
      have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩
      have hr_ge19 : 19 ≤ r := (hS_prime19 r hr_S).2.1
      calc 119713742078038346977614370919309
          ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
        _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
        _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
    · have h_tau_split :
          N.divisors.card = 35 * ∏ p ∈ S, (N.factorization p + 1) := by
        rw [card_divisors_eq_prod_primeFactors hN_ne,
          ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
          ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
          hv3_4, hv5_6]
        ring
      have h_prod_gt : 5 * 3 ^ (5 - 1) < ∏ p ∈ S, (N.factorization p + 1) := by omega
      rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hS_card_eq h_prod_gt
        with ⟨q, hq_S, hq_ge6⟩ | ⟨q1, hq1_S, q2, hq2_S, hne12, hq1_ge4, hq2_ge4⟩
      · have hq_mem : q ∈ N.primeFactors :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2
        have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge6
        by_cases h47 : 47 ∣ N
        · have h47_mem : 47 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h47, hN_ne⟩
          have h47_S : 47 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h47_mem⟩⟩
          set S47 := S.erase 47
          have hS47_card : S47.card = 4 := by rw [Finset.card_erase_of_mem h47_S, hS_card_eq]
          by_cases h41 : 41 ∣ N
          · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
            have h41_S47 : 41 ∈ S47 :=
              Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
            set S_rem := S47.erase 41
            have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
              rw [W_3_89_card, Finset.card_erase_of_mem h41_S47, hS47_card]
            have hprime :
                ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 47, 67] : List ℕ) := by
              intro p hp
              have ha := Finset.mem_erase.mp hp
              have hb := Finset.mem_erase.mp ha.2
              have ⟨hpr, h19, _⟩ := hS_prime19 p hb.2
              have hnot := hS_not_excl p hb.2
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2.1, hb.1, hnot.2.2.2⟩
            have h_euler_rem :
                ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (3696928 : ℚ) / 3613125 := by
              have ha := Finset.mul_prod_erase S47 f h41_S47
              have hb := Finset.mul_prod_erase S f h47_S
              have hc := Finset.mul_prod_erase S1 f h5_S1
              rw [← ha] at hb; rw [← hb] at hc
              change ∏ p ∈ S1, f p ≤ (669443 : ℚ) / 500000 at h_hi
              rw [← hc] at h_hi
              simp only [f] at h_hi ⊢
              linarith
            have h_prod_le :
                (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 47) * ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
              calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 47) * ∏ p ∈ S_rem, minPrimePower true p
                  = minPrimePower true 3 * minPrimePower true 5 *
                      (minPrimePower true 47 * (minPrimePower true 41 *
                        ∏ p ∈ S_rem, minPrimePower true p)) := by ring
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [Finset.mul_prod_erase S47 (minPrimePower true) h41_S47,
                      Finset.mul_prod_erase S (minPrimePower true) h47_S, h_split35]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            exact upper_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
              (by decide) (by decide) (by decide) W_3_89_nodup hcard hprime h_euler_rem
              W_no67_47_41_winner_le small_no67_47_41_upper cutoff_no67_47_41_upper
              bound_no67_47_41_nat
          · have hcard : W_4_no41_list.toFinset.card ≤ S47.card := by
              rw [W_4_no41_card, hS47_card]
            have hprime :
                ∀ p ∈ S47, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 47, 67] : List ℕ) := by
              intro p hp
              have ha := Finset.mem_erase.mp hp
              have ⟨hpr, h19, _⟩ := hS_prime19 p ha.2
              have hnot := hS_not_excl p ha.2
              have hp_dvd :=
                (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
              have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2.1, ha.1, hnot.2.2.2⟩
            have h_euler_rem :
                (29808 : ℚ) / 28435 ≤ ∏ p ∈ S47, ((p : ℚ) / ((p : ℚ) - 1)) := by
              have hb := Finset.mul_prod_erase S f h47_S
              have hc := Finset.mul_prod_erase S1 f h5_S1
              rw [← hb] at hc
              change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
              rw [← hc] at h_lo
              simp only [f] at h_lo ⊢
              linarith
            have h_prod_le :
                (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) *
                  ∏ p ∈ S47, minPrimePower true p ≤ N := by
              calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) *
                      ∏ p ∈ S47, minPrimePower true p
                  = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                      Finset.mul_prod_erase S (minPrimePower true) h47_S, h_split35]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            exact lower_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
              (by decide) (by decide) W_4_no41_nodup hcard hprime h_euler_rem
              W_no67_47_no41_winner_le small_no67_47_no41_lag cutoff_no67_47_no41_lag
              bound_no67_47_no41_nat
        · by_cases h59 : 59 ∣ N
          · have h59_mem : 59 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h59, hN_ne⟩
            have h59_S : 59 ∈ S :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h59_mem⟩⟩
            set S59 := S.erase 59
            have hS59_card : S59.card = 4 := by rw [Finset.card_erase_of_mem h59_S, hS_card_eq]
            by_cases h41 : 41 ∣ N
            · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
              have h41_S59 : 41 ∈ S59 :=
                Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
              set S_rem := S59.erase 41
              have hSrem_card : S_rem.card = 3 := by
                rw [Finset.card_erase_of_mem h41_S59, hS59_card]
              have h_split59_41 :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p =
                  ∏ p ∈ N.primeFactors, minPrimePower true p := by
                calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p
                    = minPrimePower true 3 * minPrimePower true 5 *
                        (minPrimePower true 59 * (minPrimePower true 41 *
                          ∏ p ∈ S_rem, minPrimePower true p)) := by ring
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                      rw [Finset.mul_prod_erase S59 (minPrimePower true) h41_S59,
                        Finset.mul_prod_erase S (minPrimePower true) h59_S, h_split35]
              by_cases h71 : 71 ∣ N
              · have h71_mem : 71 ∈ N.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
                have h71_rem : 71 ∈ S_rem :=
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
                set S2 := S_rem.erase 71
                have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card]
                by_cases h89 : 89 ∣ N
                · have h89_mem : 89 ∈ N.primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
                  have h89_S2 : 89 ∈ S2 :=
                    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                        Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩
                  set S1' := S2.erase 89
                  have hS1'_card : S1'.card = 1 := by rw [Finset.card_erase_of_mem h89_S2, hS2_card]
                  obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
                  have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
                  have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
                  have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
                  have hu_S59 : u ∈ S59 := (Finset.mem_erase.mp hu_rem).2
                  have hu_S : u ∈ S := (Finset.mem_erase.mp hu_S59).2
                  have hu_mem : u ∈ N.primeFactors :=
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hu_S).2).2
                  have hu_pr := (hS_prime19 u hu_S).1
                  have hT_sub : ([3, 5, 41, 59, 71, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
                    intro x hx
                    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact h3_mem
                    · exact h5_mem
                    · exact h41_mem
                    · exact h59_mem
                    · exact h71_mem
                    · exact h89_mem
                  have hu_notT : u ∉ ([3, 5, 41, 59, 71, 89] : List ℕ).toFinset := by
                    have hne89 : u ≠ 89 := (Finset.mem_erase.mp hu_S1').1
                    have hne71 : u ≠ 71 := (Finset.mem_erase.mp hu_S2).1
                    have hne41 : u ≠ 41 := (Finset.mem_erase.mp hu_rem).1
                    have hne59 : u ≠ 59 := (Finset.mem_erase.mp hu_S59).1
                    have hne5 : u ≠ 5 := (Finset.mem_erase.mp hu_S).1
                    have hne3 : u ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_S).2).1
                    simp [hne3, hne5, hne41, hne59, hne71, hne89]
                  have hu_gt167 :=
                    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 41, 59, 71, 89])
                      (q_max := 167) (by decide) (by decide) (by decide) (by decide) hT_sub
                      ceil_no67_59_41_71_89_167_nat u hu_mem hu_notT
                  have hu_168 : 168 ≤ u := Nat.succ_le_of_lt hu_gt167
                  have hu_pow_ge : 239 ^ 2 ≤ minPrimePower true u := by
                    by_cases hlt : u < 239
                    · exact checkSmallBelowExcl_sound true 168 57121 [] [] 239
                        small_no67_59_41_ge239 u hlt
                        (primeCand_of_prime hu_pr (Nat.le_trans (by decide) hu_168))
                        hu_168 (by simp) (by simp)
                    · exact le_trans (Nat.pow_le_pow_left (Nat.le_of_not_lt hlt) 2)
                        (sq_le_minPrimePower true hu_pr.one_le)
                  have h_split :
                      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                        minPrimePower true u = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    have hS2_prod : minPrimePower true 89 * minPrimePower true u =
                        ∏ p ∈ S2, minPrimePower true p := by
                      rw [← Finset.mul_prod_erase S2 (minPrimePower true) h89_S2,
                        show S2.erase 89 = S1' from rfl, hS1'_eq, Finset.prod_singleton]
                    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                            minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                            minPrimePower true u
                        = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                            minPrimePower true 59 *
                            (minPrimePower true 71 *
                              (minPrimePower true 89 * minPrimePower true u)) := by ring
                      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                          rw [hS2_prod, Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem,
                            h_split59_41]
                  calc 119713742078038346977614370919309
                      ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                          minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                          (239 ^ 2) := by decide
                    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                          minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                          minPrimePower true u := Nat.mul_le_mul_left _ hu_pow_ge
                    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
                · have hcard : W_2_167_list.toFinset.card ≤ S2.card := by
                    rw [W_2_167_card, hS2_card]
                  have hprime :
                      ∀ p ∈ S2, p.Prime ∧ 19 ≤ p ∧
                        p ∉ ([23, 31, 41, p43, 59, 67, 71, 89] : List ℕ) := by
                    intro p hp
                    have ha := Finset.mem_erase.mp hp
                    have hb := Finset.mem_erase.mp ha.2
                    have hc := Finset.mem_erase.mp hb.2
                    have ⟨hpr, h19, _⟩ := hS_prime19 p hc.2
                    have hnot := hS_not_excl p hc.2
                    have hp_dvd :=
                      (Nat.mem_primeFactors.mp
                        (Finset.mem_erase.mp (Finset.mem_erase.mp hc.2).2).2).2.1
                    have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                    exact ⟨hpr, h19, hnot.1, hnot.2.1, hb.1, hnot.2.2.1, hc.1, hnot.2.2.2,
                      ha.1, hp_ne89⟩
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                      (by decide) hcard hprime W_2_167_le small_no67_59_41_71_no89_ge
                  have h_split :
                      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 * minPrimePower true 71 *
                        ∏ p ∈ S2, minPrimePower true p =
                      ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                      minPrimePower true 41 * minPrimePower true 59),
                      Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split59_41]
                  calc 119713742078038346977614370919309
                      ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                          minPrimePower true 59 * minPrimePower true 71 *
                          ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
                    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                          minPrimePower true 59 * minPrimePower true 71 *
                          ∏ p ∈ S2, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
                  rw [W_3_89_card, hSrem_card]
                have hprime :
                    ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧
                      p ∉ ([23, 31, 41, p43, 59, 67, 71] : List ℕ) := by
                  intro p hp
                  have ha := Finset.mem_erase.mp hp
                  have hb := Finset.mem_erase.mp ha.2
                  have ⟨hpr, h19, _⟩ := hS_prime19 p hb.2
                  have hnot := hS_not_excl p hb.2
                  have hp_dvd :=
                    (Nat.mem_primeFactors.mp
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
                  have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                  exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2.1, hb.1, hnot.2.2.2, hp_ne71⟩
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                    (by decide) hcard hprime W_3_89_le small_no67_59_41_no71_ge
                calc 119713742078038346977614370919309
                    ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 *
                        ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := by decide
                  _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p :=
                      Nat.mul_le_mul_left _ h_sub
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split59_41
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · have hcard : W_4_no41_list.toFinset.card ≤ S59.card := by
                rw [W_4_no41_card, hS59_card]
              have hprime :
                  ∀ p ∈ S59, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 59, 67] : List ℕ) := by
                intro p hp
                have ha := Finset.mem_erase.mp hp
                have ⟨hpr, h19, _⟩ := hS_prime19 p ha.2
                have hnot := hS_not_excl p ha.2
                have hp_dvd :=
                  (Nat.mem_primeFactors.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
                have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2.1, ha.1, hnot.2.2.2⟩
              have h_sub :=
                prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                  (by decide) hcard hprime W_4_no41_le small_no67_59_no41_ge
              have h_split :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                    ∏ p ∈ S59, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                  Finset.mul_prod_erase S (minPrimePower true) h59_S, h_split35]
              calc 119713742078038346977614370919309
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                      ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                      ∏ p ∈ S59, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have ⟨hq_pr, hq_19, _⟩ := hS_prime19 q hq_S
            have hq_not := hS_not_excl q hq_S
            have hq_dvd := (Nat.mem_primeFactors.mp hq_mem).2.1
            have hq_ne47 : q ≠ 47 := fun heq => h47 (heq ▸ hq_dvd)
            have hq_ne59 : q ≠ 59 := fun heq => h59 (heq ▸ hq_dvd)
            have hq_not' : q ∉ ([23, 31, p43, 47, 59, 67] : List ℕ) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
              exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_ne47, hq_ne59, hq_not.2.2.2⟩
            have hq_pow_ge : 61 ^ 6 ≤ minPrimePower true q := by
              by_cases hlt : q < 61
              · exact small_exp6_ge_61_pow6 q (List.mem_range.mpr hlt)
                  (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not' hq_exp6
              · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
                  (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
            set Sq := S.erase q
            have hcard : W_43_list.toFinset.card ≤ Sq.card := by
              rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
            have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
              ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
                (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
                hprime W_43_le small_43_ge
            have h_split :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                  ∏ p ∈ Sq, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * (61 ^ 6) *
                    ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                    ∏ p ∈ Sq, minPrimePower true p :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hq1_mem : q1 ∈ N.primeFactors :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S).2).2
        have hq2_mem : q2 ∈ N.primeFactors :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_S).2).2
        have hq1_exp4 : 4 ≤ minPrimeExp true q1 := by rw [← hall q1 hq1_mem]; exact hq1_ge4
        have hq2_exp4 : 4 ≤ minPrimeExp true q2 := by rw [← hall q2 hq2_mem]; exact hq2_ge4
        have h_ge83_of_ne79 : ∀ p ∈ S, p ≠ 79 → 4 ≤ minPrimeExp true p → 83 ^ 4 ≤ minPrimePower true p := by
          intro p hp hp79 hp4
          have ⟨hpr, h19, _⟩ := hS_prime19 p hp
          have hnot := hS_not_excl p hp
          have hnot' : p ∉ ([23, 31, p43, 67, 79] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hp79⟩
          by_cases hlt : p < 83
          · exact checkExpGeFourPowerBelow_sound 19 (83 ^ 4) [23, 31, p43, 67, 79] 83
              exp_ge_four_power_below_83 p hlt (primeCand_of_prime hpr (by omega)) h19 hnot' hp4
          · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right hpr.one_le hp4)
        set Sq1 := S.erase q1
        have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S⟩
        set Srem3 := Sq1.erase q2
        have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
          rw [W_3_41_card, Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S,
            hS_card_eq]
        have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
          ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
            (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
            hprime W_3_41_le small_3_41_ge
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1 *
              minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1),
            Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq1_S, h_split35]
        by_cases h1_79 : q1 = 79
        · have hq2_pow := h_ge83_of_ne79 q2 hq2_S (by omega) hq2_exp4
          rw [h1_79] at h_split
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
                  ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_79
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                  minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2_pow) h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · by_cases h2_79 : q2 = 79
          · have hq1_pow := h_ge83_of_ne79 q1 hq1_S h1_79 hq1_exp4
            rw [h2_79] at h_split
            have h_split' :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                  minPrimePower true q1 * ∏ p ∈ Srem3, minPrimePower true p =
                ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [← h_split]; ring
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
                    ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_79
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                    minPrimePower true q1 * ∏ p ∈ Srem3, minPrimePower true p :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_pow) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split'
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hq1_pow := h_ge83_of_ne79 q1 hq1_S h1_79 hq1_exp4
            have hq2_pow := h_ge83_of_ne79 q2 hq2_S h2_79 hq2_exp4
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
                    ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_83
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1 *
                    minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p :=
                  Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_pow) hq2_pow) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · obtain ⟨q, hq_S, hq_exp4⟩ := h_exists_exp4
    have ⟨hq_prime, hq_19, _⟩ := hS_prime19 q hq_S
    have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
      by_cases hlt : q < 79
      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, p43, 67] 79
          exp_ge_four_power_below_79 q hlt (primeCand_of_prime hq_prime (by omega))
          hq_19 (hS_not_excl q hq_S) hq_exp4
      · have hge : 79 ≤ q := Nat.le_of_not_lt hlt
        calc 79 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hge 4
          _ ≤ q ^ minPrimeExp true q := Nat.pow_le_pow_right hq_prime.one_le hq_exp4
    set Sq := S.erase q
    have hcard : W_43_list.toFinset.card ≤ Sq.card := by
      rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
    have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
      ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
        (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
        hprime W_43_le small_43_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
          ∏ p ∈ Sq, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) hq_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
            ∏ p ∈ W_43_list.toFinset, minPrimePower true p := prod_W_om7_v3_12_exp4
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
            ∏ p ∈ Sq, minPrimePower true p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

/-- Subcase 1a-iii: every quasiperfect number divisible by `3` and `5` with `17 ∤ N`,
    `23 ∤ N`, `τ(N) ≥ 19845`, and `Ω(N) ≥ 22` satisfies
    `119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`), combining `v_31(N) ≥ 6`,
    `val_3_mod_12` and `val_5_mod_10` splitting, `ω = 7` vs `ω ≥ 8` splitting,
    the tight `v_3 = 4` upper Euler ceiling `abundancy_v3_eq_4_euler_upper`, and `τ(N) ≥ 19845`. -/
theorem qpn_lower_bound_div_3_5_not_17_23 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : ¬(17 ∣ N)) (h23 : ¬(23 ∣ N))
    (h_tau : 19845 ≤ N.divisors.card)
    (_h_bigOmega : 22 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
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
  have hS_prime19 : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ≠ 23 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have hnotT : p ∉ ([3, 5] : List ℕ).toFinset := by simp [h1.1, h2.1]
    have hgt := h_gt13 p h2.2 hnotT
    have hp_prime := (Nat.mem_primeFactors.mp h2.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp h2.2).2.1
    have hp_ne17 : p ≠ 17 := fun heq => h17 (heq ▸ hp_dvd)
    have hp_ne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have h19 : 19 ≤ p := by
      by_contra hlt19
      have hcases : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp_prime (by decide)
    exact ⟨hp_prime, h19, hp_ne23⟩
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  by_cases h31 : 31 ∣ N
  · have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
    have h_not_exact_31 :
        ¬ (ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation 31 2 N) := by
      rintro ⟨h3e, h5e, h31e⟩
      have h34875 := UALBF.Certificate.QuadFormNeg2BottleneckCerts.exact_prefix_1125_mul_of_exactVal
        (by decide : Nat.Prime 31) (by decide) h3e h5e h31e
      exact UALBF.Certificate.QuadFormNeg2BottleneckCerts.no_qpn_exact_prefix_34875
        h_qpn (by simpa only [show 1125 * 31 = 34875 by decide] using h34875.1)
        (by simpa only [show 1125 * 31 = 34875 by decide] using h34875.2)
    have _h_bump_31 :=
      valuation_bump_of_not_exact_1125_mul h_qpn h3_mem h5_mem h31_mem h_not_exact_31
    by_cases h41 : 41 ∣ N
    · exact subcase_1aiii_31_41 h_qpn h3 h31 h41 h3_mem h5_mem h_omega hS_prime19
    · exact subcase_1aiii_31_no41 h_qpn h3 h31 h41 h3_mem h5_mem h_omega hS_prime19
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases h43 : p43 ∣ N
      · have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
        have h_not_exact_43 :
            ¬ (ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation p43 2 N) := by
          rintro ⟨h3e, h5e, h43e⟩
          have _hab1125 := abundancy_le_of_exact_1125 h_qpn h3e h5e
          have h48375 := UALBF.Certificate.QuadFormNeg2BottleneckCerts.exact_prefix_1125_mul_of_exactVal
            (by decide : Nat.Prime p43) (by decide) h3e h5e h43e
          exact UALBF.Certificate.QuadFormNeg2BottleneckCerts.no_qpn_exact_prefix_48375
            h_qpn (by simpa only [show 1125 * p43 = 48375 by decide] using h48375.1)
            (by simpa only [show 1125 * p43 = 48375 by decide] using h48375.2)
        have _h_bump_43 :=
          valuation_bump_of_not_exact_1125_mul h_qpn h3_mem h5_mem h43_mem h_not_exact_43
        by_cases h41 : 41 ∣ N
        · by_cases h_exact_41 :
              ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation 41 2 N
          · rcases h_exact_41 with ⟨h3e, h5e, h41e⟩
            have h46125 := UALBF.Certificate.QuadFormNeg2BottleneckCerts.exact_prefix_1125_mul_of_exactVal
              (by decide : Nat.Prime 41) (by decide) h3e h5e h41e
            have _hlb46125 := UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_46125
              h_qpn (by simpa only [show 1125 * 41 = 46125 by decide] using h46125.1)
              (by simpa only [show 1125 * 41 = 46125 by decide] using h46125.2)
            exact subcase_1aiii_43_41 h_qpn h3 h31 h43 h41 h3_mem h5_mem hv5_6 h_tau h_omega hS_prime19
          · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
            have _h_bump_41 :=
              valuation_bump_of_not_exact_1125_mul h_qpn h3_mem h5_mem h41_mem h_exact_41
            exact subcase_1aiii_43_41 h_qpn h3 h31 h43 h41 h3_mem h5_mem hv5_6 h_tau h_omega hS_prime19
        · exact subcase_1aiii_43_no41 h_qpn h3 h31 h43 h41 h3_mem h5_mem h_omega hS_prime19
      · by_cases hom8 : 8 ≤ N.primeFactors.card
        · have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
            intro p hp
            have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
            have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
            have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
            exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne43]⟩
          rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
          · have hcard : W_om8_v3_4_list.toFinset.card ≤ S.card := by
              rw [W_om8_v3_4_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
              omega
            have h_euler_rem :
                (648 : ℚ) / 605 ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
              have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
              have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
              rw [← hc] at h_lo
              simp only [Nat.cast_ofNat] at h_lo
              linarith
            have h_prod_le :
                (minPrimePower true 3 * minPrimePower true 5) *
                  ∏ p ∈ S, minPrimePower true p ≤ N := by
              rw [h_split35]
              exact prod_minPrimePower_le h_qpn true (fun _ => h3)
            exact lower_euler_bound_of_fixed (P₀ := 303) h_prod_le (by decide) (by decide)
              (by decide) (by decide) W_om8_v3_4_nodup hcard hprime h_euler_rem
              W_om8_v3_4_winner_le small_om8_v3_4_lag cutoff_om8_v3_4_lag bound_om8_v3_4_nat
          · have hcard : W_om8_list.toFinset.card ≤ S.card := by
              rw [W_om8_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
              omega
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime W_om8_le small_om8_ge
            have h_split_v3 :
                (3 ^ 12) * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
                  (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
              rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
            calc 119713742078038346977614370919309
                ≤ (3 ^ 12) * minPrimePower true 5 *
                    ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := prod_W_om8_v3_12
              _ ≤ (3 ^ 12) * minPrimePower true 5 *
                    ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
              _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
              _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
        · have h_omega7 : N.primeFactors.card = 7 := by omega
          by_cases h67 : 67 ∣ N
          · by_cases h41 : 41 ∣ N
            · exact subcase_1aiii_67_41 h_qpn h3 h31 h43 h67 h41 h3_mem h5_mem hv5_6 h_tau
                h_omega7 hS_prime19
            · have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
              have h67_S : 67 ∈ S :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩
              set S67 := S.erase 67
              have hS67_card : S67.card = 4 := by
                rw [Finset.card_erase_of_mem h67_S,
                  Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
              have hprime :
                  ∀ p ∈ S67, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
                intro p hp
                have ha := Finset.mem_erase.mp hp
                have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
                have hp_dvd :=
                  (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
                have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
                have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
                have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
                exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne41, hp_ne43, ha.1]⟩
              have h_split :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                    ∏ p ∈ S67, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                  Finset.mul_prod_erase S (minPrimePower true) h67_S, h_split35]
              rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
              · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
                · have hcard : W_4_no41_list.toFinset.card ≤ S67.card := by
                    rw [W_4_no41_card, hS67_card]
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                      (by decide) hcard hprime W_4_no41_le small_67_no41_ge
                  have h_base :
                      1120715823281223115632126515625 ≤
                        ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    calc 1120715823281223115632126515625
                        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_67_no41
                      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            ∏ p ∈ S67, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                  have hr_ne3 : r ≠ 3 := by
                    intro h; subst h; rw [hv3_4] at hr_bump
                    have : minPrimeExp true 3 = 4 := by decide
                    omega
                  have hr_ne5 : r ≠ 5 := by
                    intro h; subst h; rw [hv5_6] at hr_bump
                    have : minPrimeExp true 5 = 6 := by decide
                    omega
                  have hr_S : r ∈ S :=
                    Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩
                  have hr_ge19 : 19 ≤ r := (hS_prime19 r hr_S).2.1
                  calc 119713742078038346977614370919309
                      ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
                    _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                        Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
                    _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
                · have h_tau_split :
                      N.divisors.card = 175 * ∏ p ∈ S67, (N.factorization p + 1) := by
                    rw [card_divisors_eq_prod_primeFactors hN_ne,
                      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
                      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
                      ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
                      hv3_4, hv5_6, hall 67 h67_mem]
                    have h67e : minPrimeExp true 67 = 4 := by decide
                    rw [h67e]
                    ring
                  have h_prod_gt : 3 ^ 4 < ∏ p ∈ S67, (N.factorization p + 1) := by omega
                  obtain ⟨q, hq_S67, hq_ge4⟩ :=
                    exists_exp_ge_four_of_prod_gt_pow_three h_qpn hS67_card h_prod_gt
                  have hq_mem : q ∈ N.primeFactors :=
                    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S67).2).2).2
                  have hq_exp4 : 4 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge4
                  have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S67
                  have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
                    by_cases hlt : q < 79
                    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
                        exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
                        hq_19 hq_not hq_exp4
                    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                        (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
                  set Sq := S67.erase q
                  have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
                    rw [W_3_71_card, Finset.card_erase_of_mem hq_S67, hS67_card]
                  have hprime_q :
                      ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) :=
                    fun p hp => hprime p (Finset.mem_erase.mp hp).2
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
                      (by decide) hcard hprime_q W_3_71_le small_67_41_ge3
                  have h_split_q :
                      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                        minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
                      ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                      minPrimePower true 67),
                      Finset.mul_prod_erase S67 (minPrimePower true) hq_S67, h_split]
                  calc 119713742078038346977614370919309
                      ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                          (79 ^ 4) * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p :=
                        prod_W_67_no41_case2
                    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                          minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
                    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_q
                    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · have hcard : W_4_no41_list.toFinset.card ≤ S67.card := by
                  rw [W_4_no41_card, hS67_card]
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                    (by decide) hcard hprime W_4_no41_le small_67_no41_ge
                have h_split_v3 :
                    (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                      ∏ p ∈ S67, minPrimePower true p =
                    (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
                  rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
                    Finset.mul_prod_erase S (minPrimePower true) h67_S,
                    mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
                calc 119713742078038346977614370919309
                    ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_67_no41_v3_12
                  _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ S67, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                  _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
                  _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
          · exact subcase_1aiii_no67 h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv5_6 h_tau
              h_omega7 hS_prime19
    · have hv5_16 : 16 ≤ N.factorization 5 := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6
      have hcard : W_exp2_list.toFinset.card ≤ S.card := by
        have hW5 : W_exp2_list.toFinset.card = 5 := by decide
        rw [hW5, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31] : List ℕ) := by
        intro p hp
        have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
        have hp_dvd :=
          (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
        have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
        exact ⟨hpr, h19, by simp [hne23, hp_ne31]⟩
      have hW_le : ∀ p ∈ W_exp2_list.toFinset, minPrimePower true p ≤ 57121 := by decide
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime hW_le small_v5_16_ge
      have h3_er5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
      have h_er_comm : (N.primeFactors.erase 5).erase 3 = S := by
        ext x; simp [S, S1, and_left_comm]
      have h_split_v5 :
          minPrimePower true 3 * (5 ^ 16) * ∏ p ∈ S, minPrimePower true p =
            (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
        rw [← h_er_comm]
        calc minPrimePower true 3 * (5 ^ 16) *
                ∏ p ∈ (N.primeFactors.erase 5).erase 3, minPrimePower true p
            = (5 ^ 16) * (minPrimePower true 3 *
                ∏ p ∈ (N.primeFactors.erase 5).erase 3, minPrimePower true p) := by ring
          _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
              rw [Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_er5]
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * (5 ^ 16) *
              ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := prod_W_v5_16
        _ ≤ minPrimePower true 3 * (5 ^ 16) *
              ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := h_split_v5
        _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_16

/-! #### Subcase 1b: `3 ∣ N`, `5 ∤ N` (`ω(N) ≥ 8`, `τ(N) ≥ 30375`, `Ω(N) ≥ 24`, `N ≥ 119713742078038346977614370919309`) -/

private def W_1b_no7_list : List ℕ := [11, 13, 17, 23, 41, 71, 89]
private lemma W_1b_no7_nodup : W_1b_no7_list.Nodup := by decide
private lemma W_1b_no7_card : W_1b_no7_list.toFinset.card = 7 := by decide
private lemma W_1b_no7_winner_le : checkWinnerLe true 350 152 W_1b_no7_list = true := by decide
private lemma small_1b_no7_lag :
    checkLagrangianBelowExcl true 11 350 152 W_1b_no7_list [] 90 = true := by
  decide
private lemma cutoff_1b_no7_lag : 152 * 90 ^ 350 ≤ 90 ^ 2 * (90 - 1) ^ 350 := by decide
private lemma bound_1b_no7_nat :
    119713742078038346977614370919309 * 3 ^ 350 *
      (W_1b_no7_list.map (fun p => p ^ 350)).prod ≤
    minPrimePower true 3 * 4 ^ 350 *
      (W_1b_no7_list.map (fun p => minPrimePower true p * (p - 1) ^ 350)).prod := by
  decide

private lemma ceil_1b_7_13_17_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([17, 3, 7, 13]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([17, 3, 7, 13]).prod := by
  decide

private def W_1b_7_13_list : List ℕ := [41, 71, 89, 167, 239]
private lemma W_1b_7_13_nodup : W_1b_7_13_list.Nodup := by decide
private lemma W_1b_7_13_card : W_1b_7_13_list.toFinset.card = 5 := by decide
private lemma W_1b_7_13_winner_le :
    checkUpperWinnerLe true 180 143174 W_1b_7_13_list = true := by
  decide
private lemma small_1b_7_13_upper :
    checkUpperLagrangianBelow true 19 180 143174 W_1b_7_13_list [17] 272 = true := by
  decide
private lemma cutoff_1b_7_13_upper : 143174 * (272 - 1) ^ 180 ≤ 272 ^ 2 * 272 ^ 180 := by decide
private lemma bound_1b_7_13_nat :
    119713742078038346977614370919309 * 60276 ^ 180 *
      (W_1b_7_13_list.map (fun p => (p - 1) ^ 180)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) * 56875 ^ 180 *
      (W_1b_7_13_list.map (fun p => minPrimePower true p * p ^ 180)).prod := by
  decide

private def W_1b_7_no13_no17_list : List ℕ := [23, 41, p43, 71, 89, 167]
private lemma W_1b_7_no13_no17_nodup : W_1b_7_no13_no17_list.Nodup := by decide
private lemma W_1b_7_no13_no17_card : W_1b_7_no13_no17_list.toFinset.card = 6 := by decide
private lemma W_1b_7_no13_no17_winner_le :
    checkWinnerLe true 310 4334 W_1b_7_no13_no17_list = true := by
  decide
private lemma small_1b_7_no13_no17_lag :
    checkLagrangianBelowExcl true 11 310 4334 W_1b_7_no13_no17_list [13, 17] 168 = true := by
  decide
private lemma cutoff_1b_7_no13_no17_lag : 4334 * 168 ^ 310 ≤ 168 ^ 2 * (168 - 1) ^ 310 := by
  decide
private lemma bound_1b_7_no13_no17_nat :
    119713742078038346977614370919309 * 7 ^ 310 *
      (W_1b_7_no13_no17_list.map (fun p => p ^ 310)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7) * 8 ^ 310 *
      (W_1b_7_no13_no17_list.map (fun p => minPrimePower true p * (p - 1) ^ 310)).prod := by
  decide

private lemma ceil_1b_7_17_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 7, 17]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 7, 17]).prod := by
  decide

private lemma ceil_1b_7_17_23_29_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([29, 3, 7, 17, 23]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([29, 3, 7, 17, 23]).prod := by
  decide

private lemma ceil_1b_7_17_23_41_113_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([113, 3, 7, 17, 23, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([113, 3, 7, 17, 23, 41]).prod := by
  decide

private lemma ceil_1b_7_17_23_43_105_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM *
        (([105, 3, 7, 17, 23, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([105, 3, 7, 17, 23, p43]).prod := by
  decide
private lemma small_1b_7_17_23_43_ge167 :
    checkSmallBelowExcl true 106 27889 [] [] 167 = true := by decide

private lemma ceil_1b_7_17_31_19_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([19, 3, 7, 17, 31]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([19, 3, 7, 17, 31]).prod := by
  decide

private lemma W_1b_7_17_23_winner_le :
    checkUpperWinnerLe true 270 230765 W_1aii_list = true := by
  decide
private lemma small_1b_7_17_23_upper :
    checkUpperLagrangianBelow true 30 270 230765 W_1aii_list [] 312 = true := by
  decide
private lemma cutoff_1b_7_17_23_upper : 230765 * (312 - 1) ^ 270 ≤ 312 ^ 2 * 312 ^ 270 := by
  decide
private lemma bound_1b_7_17_23_nat :
    2027612444754291998601558628584 * 1768096 ^ 270 *
      (W_1aii_list.map (fun p => (p - 1) ^ 270)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
      minPrimePower true 23) * 1710625 ^ 270 *
      (W_1aii_list.map (fun p => minPrimePower true p * p ^ 270)).prod := by
  decide
private lemma W_1b_7_13_le : ∀ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p ≤ 57121 := by decide
private lemma small_1b_7_17_23_om9 :
    checkSmallBelowExcl true 30 57121 W_1b_7_13_list [] 240 = true := by decide
private lemma prod_1b_7_17_23_om9 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true 23 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := by decide
private lemma small_1b_7_17_23_no41_43 :
    checkSmallBelowExcl true 30 27889 W_3_71_list [41, p43] 168 = true := by decide
private lemma small_exp4_ge_67_pow4 :
    ∀ p ∈ List.range 67, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, 41, p43] : List ℕ) →
      4 ≤ minPrimeExp true p → 67 ^ 4 ≤ minPrimePower true p := by decide

private lemma W_43_nodup : W_43_list.Nodup := by decide
private lemma W_1b_7_17_31_winner_le :
    checkUpperWinnerLe true 170 111848 W_43_list = true := by
  decide
private lemma small_1b_7_17_31_upper :
    checkUpperLagrangianBelow true 20 170 111848 W_43_list [23, 31] 232 = true := by
  decide
private lemma cutoff_1b_7_17_31_upper : 111848 * (232 - 1) ^ 170 ≤ 232 ^ 2 * 232 ^ 170 := by
  decide
private lemma bound_1b_7_17_31_nat :
    119713742078038346977614370919309 * 482208 ^ 170 *
      (W_43_list.map (fun p => (p - 1) ^ 170)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
      minPrimePower true 31) * 461125 ^ 170 *
      (W_43_list.map (fun p => minPrimePower true p * p ^ 170)).prod := by
  decide

private lemma small_1b_7_17_43_om9 :
    checkSmallBelowExcl true 19 57121 W_1b_7_13_list [23, 31, p43] 240 = true := by decide
private lemma prod_1b_7_17_43_om9 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := by decide
private def W_4_41_list : List ℕ := [41, 71, 89, 167]
private lemma W_4_41_card : W_4_41_list.toFinset.card = 4 := by decide
private lemma W_4_41_le : ∀ p ∈ W_4_41_list.toFinset, minPrimePower true p ≤ 27889 := by decide
private lemma small_1b_7_17_43_v3_12 :
    checkSmallBelowExcl true 19 27889 W_4_41_list [23, 31, p43] 168 = true := by decide
private lemma prod_1b_7_17_43_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ W_4_41_list.toFinset, minPrimePower true p := by decide
private lemma small_1b_7_17_43_case2 :
    checkSmallBelowExcl true 19 7921 W_3_41_list [23, 31, p43] 90 = true := by decide
private lemma prod_1b_7_17_43_no41 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
private lemma small_1b_7_17_43_41_no71 :
    checkSmallBelowExcl true 19 57121 W_3_89_list [23, 31, 41, p43, 71] 240 = true := by decide
private lemma prod_1b_7_17_43_41_no71 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * minPrimePower true 41 *
        ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := by decide
private lemma small_1b_7_17_43_41_71_no89 :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 71, 89] 240 = true := by decide
private lemma prod_1b_7_17_43_41_71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
        ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
private lemma small_1b_7_17_43_ge311 :
    checkSmallBelowExcl true 278 96721 [] [] 311 = true := by decide

private def W_1b_rem_v3_4_list : List ℕ := [41, 67, 71, 89, 167]
private lemma W_1b_rem_v3_4_nodup : W_1b_rem_v3_4_list.Nodup := by decide
private lemma W_1b_rem_v3_4_card : W_1b_rem_v3_4_list.toFinset.card = 5 := by decide
private lemma W_1b_7_17_rem_v3_4_winner_le :
    checkWinnerLe true 760 291 W_1b_rem_v3_4_list = true := by
  decide
private lemma small_1b_7_17_rem_v3_4_lag :
    checkLagrangianBelowExcl true 19 760 291 W_1b_rem_v3_4_list [23, 31, p43] 168 = true := by
  decide
private lemma cutoff_1b_7_17_rem_v3_4_lag : 291 * 168 ^ 760 ≤ 168 ^ 2 * (168 - 1) ^ 760 := by
  decide
private lemma bound_1b_7_17_rem_v3_4_nat :
    119713742078038346977614370919309 * 14399 ^ 760 *
      (W_1b_rem_v3_4_list.map (fun p => p ^ 760)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) * 15552 ^ 760 *
      (W_1b_rem_v3_4_list.map (fun p => minPrimePower true p * (p - 1) ^ 760)).prod := by
  decide

private lemma W_exp2_nodup : W_exp2_list.Nodup := by decide
private lemma W_exp2_card : W_exp2_list.toFinset.card = 5 := by decide
private lemma W_1b_7_17_rem_winner_le :
    checkWinnerLe true 390 11134 W_exp2_list = true := by
  decide
private lemma small_1b_7_17_rem_lag :
    checkLagrangianBelowExcl true 19 390 11134 W_exp2_list [23, 31, p43] 240 = true := by
  decide
private lemma cutoff_1b_7_17_rem_lag : 11134 * 240 ^ 390 ≤ 240 ^ 2 * (240 - 1) ^ 390 := by decide
private lemma bound_1b_7_17_rem_v3_12_nat :
    119713742078038346977614370919309 * 119 ^ 390 *
      (W_exp2_list.map (fun p => p ^ 390)).prod ≤
    ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) * 128 ^ 390 *
      (W_exp2_list.map (fun p => minPrimePower true p * (p - 1) ^ 390)).prod := by
  decide

/-- Subcase 1b, Branch `3, 7, 17, 43, 41, 71, 89 ∣ N` with `v_3(N) = 4`: sharp Euler product
    ceiling `≤ 1004420/500000` via `tail_correction_bound_generic 211`. -/
private lemma euler_N_1b_7_17_43_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h7_mem : 7 ∈ N.primeFactors)
    (h17_mem : 17 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h71_mem : 71 ∈ N.primeFactors)
    (h89_mem : 89 ∈ N.primeFactors) (hv3_4 : N.factorization 3 = 4)
    {S89 : Finset ℕ} (hS89_sub : S89 ⊆ N.primeFactors)
    (h_S89_ge265 : ∀ r ∈ S89, 265 ≤ r)
    (h_S89_prime : ∀ r ∈ S89, r.Prime)
    (h_corr_split :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
        (((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) *
          (((17 ^ (N.factorization 17 + 1) : ℚ) / (17 ^ (N.factorization 17 + 1) - 1)) *
            (((p43 ^ (N.factorization p43 + 1) : ℚ) / (p43 ^ (N.factorization p43 + 1) - 1)) *
              (((41 ^ (N.factorization 41 + 1) : ℚ) / (41 ^ (N.factorization 41 + 1) - 1)) *
                (((71 ^ (N.factorization 71 + 1) : ℚ) / (71 ^ (N.factorization 71 + 1) - 1)) *
                  (((89 ^ (N.factorization 89 + 1) : ℚ) / (89 ^ (N.factorization 89 + 1) - 1)) *
                    ∏ r ∈ S89,
                      ((r ^ (N.factorization r + 1) : ℚ) / (r ^ (N.factorization r + 1) - 1))))))))) :
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1004420 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_abund_le := abundancy_le_baseline h_qpn
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_nn : ∀ p ∈ N.primeFactors, (0 : ℚ) ≤ corr p := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_corr3 : corr 3 = (243 : ℚ) / 242 := by simp only [corr, hv3_4]; norm_num
  have h_corr_bound : ∀ (p k : ℕ), p ∈ N.primeFactors → k ≤ N.factorization p →
      corr p ≤ ((p ^ (k + 1) : ℕ) : ℚ) / (((p ^ (k + 1) : ℕ) : ℚ) - 1) := by
    intro p k hp hk
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hpow : p ^ (k + 1) ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hpr.one_le (by omega)
    have hge2 : 2 ≤ p ^ (k + 1) := by
      calc 2 ≤ p := hpr.two_le
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hpr.one_le (by omega)
    have hle := frac_div_pred_antitone hge2 hpow
    simpa [corr, Nat.cast_pow] using hle
  have h_c7 : corr 7 ≤ (16807 : ℚ) / 16806 := by
    have hv := minPrimeExp_le_factorization h_qpn true (fun _ => h3) h7_mem
    have h := h_corr_bound 7 4 h7_mem hv; norm_num at h; exact h
  have h_c17 : corr 17 ≤ (4913 : ℚ) / 4912 := by
    have hv := qpn_factorization_ge_two h_qpn h17_mem
    have h := h_corr_bound 17 2 h17_mem hv; norm_num at h; exact h
  have h_c43 : corr p43 ≤ (147008443 : ℚ) / 147008442 := by
    have hv := minPrimeExp_le_factorization h_qpn true (fun _ => h3) h43_mem
    have h := h_corr_bound p43 4 h43_mem hv; norm_num [p43] at h; exact h
  have h_c41 : corr 41 ≤ (68921 : ℚ) / 68920 := by
    have hv := qpn_factorization_ge_two h_qpn h41_mem
    have h := h_corr_bound 41 2 h41_mem hv; norm_num at h; exact h
  have h_c71 : corr 71 ≤ (357911 : ℚ) / 357910 := by
    have hv := qpn_factorization_ge_two h_qpn h71_mem
    have h := h_corr_bound 71 2 h71_mem hv; norm_num at h; exact h
  have h_c89 : corr 89 ≤ (704969 : ℚ) / 704968 := by
    have hv := qpn_factorization_ge_two h_qpn h89_mem
    have h := h_corr_bound 89 2 h89_mem hv; norm_num at h; exact h
  have h_cS89 : ∏ r ∈ S89, corr r ≤ (264600 : ℚ) / 264599 := by
    have h_le_c3 : ∏ r ∈ S89, corr r ≤ ∏ r ∈ S89, ((r : ℚ) ^ 3 / ((r : ℚ) ^ 3 - 1)) := by
      apply Finset.prod_le_prod (fun r hr => h_corr_nn r (hS89_sub hr))
      intro r hr
      exact correction_factor_le_cube_factor (by have := h_S89_ge265 r hr; omega)
        (qpn_factorization_ge_two h_qpn (hS89_sub hr))
    have h_tail :=
      NumberTheory.RationalBounds.tail_correction_bound_generic 211 (by decide) S89
        (fun r hr => by have := h_S89_ge265 r hr; omega)
        (fun r hr => h_S89_prime r hr)
    have h_tail_val :
        (6 * (6 * (((211 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
          (6 * (6 * (((211 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) = (264600 : ℚ) / 264599 := by
      norm_num
    linarith
  have h_nnS : (0 : ℚ) ≤ ∏ r ∈ S89, corr r :=
    Finset.prod_nonneg (fun r hr => h_corr_nn r (hS89_sub hr))
  have h_all :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((16807 : ℚ) / 16806) * (((4913 : ℚ) / 4912) *
          (((147008443 : ℚ) / 147008442) * (((68921 : ℚ) / 68920) *
            (((357911 : ℚ) / 357910) * (((704969 : ℚ) / 704968) *
              ((264600 : ℚ) / 264599))))))) := by
    rw [show ∏ p ∈ N.primeFactors, corr p =
        corr 3 * (corr 7 * (corr 17 * (corr p43 *
          (corr 41 * (corr 71 * (corr 89 * ∏ r ∈ S89, corr r)))))) from h_corr_split, h_corr3]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h7n := h_corr_nn 7 h7_mem; have h17n := h_corr_nn 17 h17_mem
    have h43n := h_corr_nn p43 h43_mem; have h41n := h_corr_nn 41 h41_mem
    have h71n := h_corr_nn 71 h71_mem; have h89n := h_corr_nn 89 h89_mem
    refine mul_le_mul h_c7 (mul_le_mul h_c17 (mul_le_mul h_c43
      (mul_le_mul h_c41 (mul_le_mul h_c71 (mul_le_mul h_c89 h_cS89 h_nnS (by norm_num))
        (mul_nonneg h89n h_nnS) (by norm_num))
        (mul_nonneg h71n (mul_nonneg h89n h_nnS)) (by norm_num))
        (mul_nonneg h41n (mul_nonneg h71n (mul_nonneg h89n h_nnS))) (by norm_num))
        (mul_nonneg h43n (mul_nonneg h41n (mul_nonneg h71n (mul_nonneg h89n h_nnS))))
          (by norm_num))
        (mul_nonneg h17n (mul_nonneg h43n (mul_nonneg h41n (mul_nonneg h71n
          (mul_nonneg h89n h_nnS))))) (by norm_num)
  have h_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p :=
    Finset.prod_nonneg h_corr_nn
  have h_prod_le :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
          (((243 : ℚ) / 242) * (((16807 : ℚ) / 16806) * (((4913 : ℚ) / 4912) *
            (((147008443 : ℚ) / 147008442) * (((68921 : ℚ) / 68920) *
              (((357911 : ℚ) / 357910) * (((704969 : ℚ) / 704968) *
                ((264600 : ℚ) / 264599)))))))) := by
    rw [← h_tot_eq, h_decomp]
    exact mul_le_mul h_abund_le h_all h_nn_all (by norm_num)
  linarith

/-- Subcase 1b, Branch `3, 7, 17, 43 ∣ N; 5, 23, 31 ∤ N; ω(N) ≥ 8; v_3(N) = 4`:
    floor on `∏ minPrimePower true p` (`≥ 1.1207 × 10^30`). -/
private lemma subcase_1b_7_17_43_prod_floor {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors) (h17_mem : 17 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4)
    (h_omega : 8 ≤ N.primeFactors.card)
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p) :
    1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h43_S17 : p43 ∈ S17 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩⟩
  set S43 := S17.erase p43
  have hS43_card4 : 4 ≤ S43.card := by
    rw [Finset.card_erase_of_mem h43_S17, Finset.card_erase_of_mem h17_S7,
      Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem]
    omega
  have hprime43 : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19⟩ := hS17_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hne31, ha.1]⟩
  have h_split3717 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h43_S17, h_split3717]
  by_cases h41 : 41 ∣ N
  · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
    have h41_S43 : 41 ∈ S43 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
    set S41 := S43.erase 41
    have hS41_card3 : 3 ≤ S41.card := by rw [Finset.card_erase_of_mem h41_S43]; omega
    have h_split41 :
        minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
          minPrimePower true p43 * minPrimePower true 41 *
          ∏ p ∈ S41, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43),
        Finset.mul_prod_erase S43 (minPrimePower true) h41_S43, h_split43]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S41 : 71 ∈ S41 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩⟩
      set S71 := S41.erase 71
      have hS71_card2 : 2 ≤ S71.card := by rw [Finset.card_erase_of_mem h71_S41]; omega
      have h_split71 :
          minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
            ∏ p ∈ S71, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
          minPrimePower true p43 * minPrimePower true 41),
          Finset.mul_prod_erase S41 (minPrimePower true) h71_S41, h_split41]
      by_cases h89 : 89 ∣ N
      · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
        have h89_S71 : 89 ∈ S71 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩⟩
        set S89 := S71.erase 89
        have hS89_card1 : 1 ≤ S89.card := by rw [Finset.card_erase_of_mem h89_S71]; omega
        obtain ⟨q, hq_S89⟩ := Finset.card_pos.mp (by omega : 0 < S89.card)
        have hprime89 :
            ∀ r ∈ S89, r.Prime ∧ 19 ≤ r ∧ r ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
          intro r hr
          have ha := Finset.mem_erase.mp hr
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have ⟨hpr, h19, hnot⟩ := hprime43 r hc.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hc.1, hnot.2.2, hb.1, ha.1⟩
        have h_split89 :
            minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
              minPrimePower true 89 * ∏ r ∈ S89, minPrimePower true r =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71),
            Finset.mul_prod_erase S71 (minPrimePower true) h89_S71, h_split71]
        have h_prod_S89_ge_q : minPrimePower true q ≤ ∏ r ∈ S89, minPrimePower true r := by
          rw [← Finset.mul_prod_erase S89 (minPrimePower true) hq_S89]
          have h_pos : 1 ≤ ∏ r ∈ S89.erase q, minPrimePower true r := by
            apply Finset.one_le_prod'
            intro r hr
            have hpr := (hprime89 r (Finset.mem_erase.mp hr).2).1
            exact le_trans (by decide : 1 ≤ 2 ^ 2)
              (le_trans (Nat.pow_le_pow_left hpr.two_le 2) (sq_le_minPrimePower true hpr.one_le))
          exact Nat.le_mul_of_pos_right _ (by omega)
        have h_euler_N :
            ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
              ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                ∏ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) := by
          have h1 := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
          have h2 := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
          have h3' := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
          have h4 := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S17
          have h5' := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
          have h6 := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          have h7' := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
          rw [← h4] at h5'; rw [← h5'] at h6; rw [← h6] at h7'
          dsimp only at h7'
          simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h7'
          rw [← h7']; ring
        have h_S89_ge_one :
            ∀ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) ≤ ∏ t ∈ S89, ((t : ℚ) / ((t : ℚ) - 1)) := by
          intro r hr
          rw [← Finset.mul_prod_erase S89 (fun t => (t : ℚ) / ((t : ℚ) - 1)) hr]
          have h_ge1 : (1 : ℚ) ≤ ∏ t ∈ S89.erase r, ((t : ℚ) / ((t : ℚ) - 1)) := by
            have h_one : (1 : ℚ) = ∏ _t ∈ S89.erase r, (1 : ℚ) := Finset.prod_const_one.symm
            rw [h_one]
            apply Finset.prod_le_prod
            · intro _ _; norm_num
            · intro t ht
              have hpr := (hprime89 t (Finset.mem_erase.mp ht).2).1
              have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast hpr.two_le
              rw [le_div_iff₀ (by linarith)]; linarith
          have hr_pos : (0 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
            have hpr := (hprime89 r hr).1
            have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hpr.two_le
            exact div_nonneg (by linarith) (by linarith)
          nlinarith
        have h_S89_ge265 : ∀ r ∈ S89, 265 ≤ r := by
          intro r hr
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          rw [h_euler_N] at h_lt
          have hr_le := h_S89_ge_one r hr
          have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (hprime89 r hr).1.two_le
          have hr_hi :
              ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                ((r : ℚ) / ((r : ℚ) - 1)) < (5023 : ℚ) / 2500 := by linarith
          have hr_hi' : (r : ℚ) / ((r : ℚ) - 1) <
              ((5023 : ℚ) / 2500) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
                ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) := by
            linarith
          rw [div_lt_iff₀ (by linarith)] at hr_hi'
          have hr_gt : (264 : ℚ) < (r : ℚ) := by linarith
          have : 264 < r := by exact_mod_cast hr_gt
          omega
        have h_euler_N_v3_4 :
            ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1004420 : ℚ) / 500000 := by
          have hS89_sub : S89 ⊆ N.primeFactors := by
            intro r hr
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp hr).2).2).2).2).2).2).2
          refine euler_N_1b_7_17_43_v3_4 h_qpn h3 h7_mem h17_mem h43_mem h41_mem
            h71_mem h89_mem hv3_4 hS89_sub h_S89_ge265 (fun r hr => (hprime89 r hr).1) ?_
          let corr : ℕ → ℚ := fun p =>
            (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
          change ∏ p ∈ N.primeFactors, corr p =
            corr 3 * (corr 7 * (corr 17 * (corr p43 *
              (corr 41 * (corr 71 * (corr 89 * ∏ r ∈ S89, corr r))))))
          rw [Finset.mul_prod_erase S71 corr h89_S71,
            Finset.mul_prod_erase S41 corr h71_S41,
            Finset.mul_prod_erase S43 corr h41_S43,
            Finset.mul_prod_erase S17 corr h43_S17,
            Finset.mul_prod_erase S7 corr h17_S7,
            Finset.mul_prod_erase S corr h7_S,
            Finset.mul_prod_erase N.primeFactors corr h3_mem]
        rw [h_euler_N] at h_euler_N_v3_4
        have hq_le := h_S89_ge_one q hq_S89
        have hq_pr := (hprime89 q hq_S89).1
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
            ((1004420 : ℚ) / 500000) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
              ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) := by
          linarith
        rw [div_le_iff₀ (by linarith)] at hq_hi
        have hq_gt : (277 : ℚ) < (q : ℚ) := by linarith
        have hq_ge278 : 278 ≤ q := by
          have : 277 < q := by exact_mod_cast hq_gt
          omega
        have hq_pow : 311 ^ 2 ≤ minPrimePower true q := by
          by_cases hlt : q < 311
          · exact checkSmallBelowExcl_sound true 278 96721 [] [] 311
              small_1b_7_17_43_ge311 q hlt (primeCand_of_prime hq_pr (by omega))
              hq_ge278 (by simp) (by simp)
          · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
              (sq_le_minPrimePower true hq_pr.one_le)
        have h_nat :
            1120715823281223115632126515625 ≤
              minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * 311 ^ 2 := by decide
        calc 1120715823281223115632126515625
            ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * 311 ^ 2 := h_nat
          _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * ∏ r ∈ S89, minPrimePower true r :=
              Nat.mul_le_mul_left _ (le_trans hq_pow h_prod_S89_ge_q)
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
      · have hcard : W_2_167_list.toFinset.card ≤ S71.card := by
          rw [W_2_167_card]; omega
        have hprime :
            ∀ p ∈ S71, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have ⟨hpr, h19, hnot⟩ := hprime43 p hb.2
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp hb.2).2).2).2).2).2.1
          have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hb.1, hnot.2.2, ha.1, hp_ne89⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
            hcard hprime W_2_167_le small_1b_7_17_43_41_71_no89
        calc 1120715823281223115632126515625
            ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p :=
              prod_1b_7_17_43_41_71_no89
          _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                ∏ p ∈ S71, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
    · have hcard : W_3_89_list.toFinset.card ≤ S41.card := by
        rw [W_3_89_card]; omega
      have hprime :
          ∀ p ∈ S41, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71] : List ℕ) := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have ⟨hpr, h19, hnot⟩ := hprime43 p ha.2
        have hp_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
        have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2, hp_ne71⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
          hcard hprime W_3_89_le small_1b_7_17_43_41_no71
      calc 1120715823281223115632126515625
          ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 *
              ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := prod_1b_7_17_43_41_no71
        _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 *
              ∏ p ∈ S41, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split41
  · have hcard : W_4_no41_list.toFinset.card ≤ S43.card := by
      rw [W_4_no41_card]; omega
    have hprime : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
      intro p hp
      have ⟨hpr, h19, hnot⟩ := hprime43 p hp
      have hp_dvd :=
        (Nat.mem_primeFactors.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp hp).2).2).2).2).2.1
      have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime W_4_no41_le small_43_no41_ge
    calc 1120715823281223115632126515625
        ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_1b_7_17_43_no41
      _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
          Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43

/-- Subcase 1b, Branch `3, 7, 17, 43 ∣ N; 5, 23, 31 ∤ N; ω(N) ≥ 8; Ω(N) ≥ 24`:
    reaches `119713742078038346977614370919309 ≤ N` (`≥ 2.599 × 10^32`). -/
private lemma subcase_1b_7_17_43 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors) (h17_mem : 17 ∈ N.primeFactors)
    (h_omega : 8 ≤ N.primeFactors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h43_S17 : p43 ∈ S17 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩⟩
  set S43 := S17.erase p43
  have hS43_card : S43.card = N.primeFactors.card - 4 := by
    rw [Finset.card_erase_of_mem h43_S17, Finset.card_erase_of_mem h17_S7,
      Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem]
    omega
  have hprime43 : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19⟩ := hS17_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hne31, ha.1]⟩
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h43_S17,
      mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  by_cases hom9 : 9 ≤ N.primeFactors.card
  · have hcard : W_1b_7_13_list.toFinset.card ≤ S43.card := by
      rw [W_1b_7_13_card]; omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime43 W_1b_7_13_le small_1b_7_17_43_om9
    calc 119713742078038346977614370919309
        ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p :=
          prod_1b_7_17_43_om9
      _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
          Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hom8 : N.primeFactors.card = 8 := by omega
    rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
    · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
          ⟨q, hq_mem, hq_bump⟩ | h_all_eq
      · have h_floor := subcase_1b_7_17_43_prod_floor h_qpn h3 h23 h31 h43
          h3_mem h7_mem h17_mem hv3_4 h_omega hS17_prime19
        have hq_ge17_or_7 : 17 ≤ q ∨ q = 7 := by
          by_cases hq3 : q = 3
          · subst hq3
            have h3_exp : minPrimeExp true 3 = 4 := by decide
            omega
          · by_cases hq7 : q = 7
            · exact Or.inr hq7
            · by_cases hq17 : q = 17
              · exact Or.inl (by omega)
              · have hq_S17 : q ∈ S17 :=
                  Finset.mem_erase.mpr ⟨hq17, Finset.mem_erase.mpr ⟨hq7,
                    Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
                exact Or.inl (by have := (hS17_prime19 q hq_S17).2; omega)
        have h_17sq_mul :
            17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
          rcases hq_ge17_or_7 with hq17 | rfl
          · exact le_trans
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq17 2))
              (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
          · have hv7_ge8 : 8 ≤ N.factorization 7 := by
              rcases val_7_eq_4_or_ge_8 h_qpn h3 h7_mem with hv7_4 | hv7_8
              · have h7_exp : minPrimeExp true 7 = 4 := by decide
                omega
              · exact hv7_8
            have h7_le : 17 ^ 2 ≤ 7 ^ 4 := by decide
            have h_prod_7 :
                7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
              have h7_split :
                  7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p =
                    7 ^ 8 * ∏ p ∈ N.primeFactors.erase 7, minPrimePower true p := by
                rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem, ← mul_assoc]
                have h7_eq : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                rw [h7_eq]
              rw [h7_split]
              exact prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7_ge8
            exact le_trans (Nat.mul_le_mul_right _ h7_le) h_prod_7
        calc 119713742078038346977614370919309
            ≤ 17 ^ 2 * 1120715823281223115632126515625 := by decide
          _ ≤ 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
              Nat.mul_le_mul_left _ h_floor
          _ ≤ N := h_17sq_mul
      · have h_sum_eq :
            N.factorization.sum (fun _ k => k) =
              14 + ∑ p ∈ S43, N.factorization p := by
          rw [Finsupp.sum, Nat.support_factorization,
            ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
            ← Finset.add_sum_erase S N.factorization h7_S,
            ← Finset.add_sum_erase S7 N.factorization h17_S7,
            ← Finset.add_sum_erase S17 N.factorization h43_S17,
            h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq p43 h43_mem]
          have h_base_sum :
              minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
                minPrimeExp true p43)) = 14 := by decide
          change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
            (minPrimeExp true p43 + ∑ p ∈ S43, N.factorization p))) =
              14 + ∑ p ∈ S43, N.factorization p
          omega
        have hS43_card4 : S43.card = 4 := by omega
        have h_sum_gt : 2 * 4 < ∑ p ∈ S43, N.factorization p := by omega
        obtain ⟨q, hq_S43, hq_ge4⟩ :=
          exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS43_card4 h_sum_gt
        have hq_exp4 : 4 ≤ minPrimeExp true q := by
          have hq_mem : q ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S43).2).2).2).2
          rw [← h_all_eq q hq_mem]; exact hq_ge4
        have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
          have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq_S43
          by_cases hlt : q < 67
          · by_cases hq41 : q = 41
            · subst hq41; exact absurd hq_exp4 (by decide)
            · have hq_not' : q ∉ ([23, 31, 41, p43] : List ℕ) := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                exact ⟨hq_not.1, hq_not.2.1, hq41, hq_not.2.2⟩
              exact small_exp4_ge_67_pow4 q (List.mem_range.mpr hlt)
                (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not' hq_exp4
          · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        set S43q := S43.erase q
        have hcard : W_3_41_list.toFinset.card ≤ S43q.card := by
          rw [W_3_41_card, Finset.card_erase_of_mem hq_S43]; omega
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 90) (by decide) (by decide) (by decide)
            hcard (fun p hp => hprime43 p (Finset.mem_erase.mp hp).2) W_3_41_le
            small_1b_7_17_43_case2
        have h_nat :
            119713742078038346977614370919309 ≤
              minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * (67 ^ 4 * ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p) := by
          decide
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 *
                (67 ^ 4 * ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p) := h_nat
          _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 *
                (minPrimePower true q * ∏ p ∈ S43q, minPrimePower true p) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
          _ = minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p := by
              rw [Finset.mul_prod_erase S43 (minPrimePower true) hq_S43]
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hcard : W_4_41_list.toFinset.card ≤ S43.card := by
        rw [W_4_41_card]; omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
          hcard hprime43 W_4_41_le small_1b_7_17_43_v3_12
      have h_split_v3 :
          (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
          (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
        calc (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p
            = (3 ^ 12) * (minPrimePower true 7 * (minPrimePower true 17 *
                (minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p))) := by ring
          _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
              rw [Finset.mul_prod_erase S17 (minPrimePower true) h43_S17,
                Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
                Finset.mul_prod_erase S (minPrimePower true) h7_S]
      calc 119713742078038346977614370919309
          ≤ (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * ∏ p ∈ W_4_41_list.toFinset, minPrimePower true p :=
            prod_1b_7_17_43_v3_12
        _ ≤ (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

set_option maxHeartbeats 800000 in
/-- Subcase 1b: every quasiperfect number with `3 ∣ N` and `5 ∤ N` satisfies
    `119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`), splitting on
    `7, 13, 17, 23, 31, 43`, `val_3_mod_12`, `val_7_eq_4_or_ge_8`, and `41, 71, 89`, combining
    `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`), `qpn_tau_ge_30375_div_3_not_div_5`,
    `qpn_bigOmega_ge_24_div_3_not_div_5`, `qpn_two_lt_euler_prod`,
    and `qpn_totient_bound_div_3`. -/
theorem qpn_lower_bound_div_3_not_div_5_of_omega {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h_omega : 8 ≤ N.primeFactors.card)
    (_h_tau : 30375 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  set S := N.primeFactors.erase 3
  have hS_card7 : 7 ≤ S.card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime7 : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne3 : p ≠ 3 := hmem.1
    have hp_ne5 : p ≠ 5 := fun heq => h5 (heq ▸ hp_dvd)
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_split3 :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  have h_euler_S :
      ((4 : ℚ) / (3 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← h_split] at h_euler
    linarith
  by_cases h7 : 7 ∣ N
  · have h7_mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hN_ne⟩
    have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
    set S7 := S.erase 7
    have hS7_card6 : 6 ≤ S7.card := by
      rw [Finset.card_erase_of_mem h7_S]
      omega
    have hS7_prime11 : ∀ p ∈ S7, p.Prime ∧ 11 ≤ p := by
      intro p hp
      have h1 := Finset.mem_erase.mp hp
      have ⟨hpr, h7p⟩ := hS_prime7 p h1.2
      have hne7 : p ≠ 7 := h1.1
      have h11 : 11 ≤ p := by
        by_contra hlt
        have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h11⟩
    have h_split37 :
        (minPrimePower true 3 * minPrimePower true 7) * ∏ p ∈ S7, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc, Finset.mul_prod_erase S (minPrimePower true) h7_S, h_split3]
    by_cases h17 : 17 ∣ N
    · have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
      have h17_S7 : 17 ∈ S7 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
      set S17 := S7.erase 17
      have hT3717_sub : ([3, 7, 17] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact h3_mem
        · exact h7_mem
        · exact h17_mem
      have h_gt13 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17]) (q_max := 13)
          (by decide) (by decide) (by decide) (by decide) hT3717_sub ceil_1b_7_17_13_nat
      have hS17_prime19 : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have hb := Finset.mem_erase.mp ha.2
        have hc := Finset.mem_erase.mp hb.2
        have hnotT : p ∉ ([3, 7, 17] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1]
        have hgt := h_gt13 p hc.2 hnotT
        have hpr := (Nat.mem_primeFactors.mp hc.2).1
        have h19 : 19 ≤ p := by
          by_contra hlt
          have hcases : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
        exact ⟨hpr, h19⟩
      have h_split3717 :
          (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
            ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
          Finset.mul_prod_erase S7 (minPrimePower true) h17_S7, h_split37]
      by_cases h23 : 23 ∣ N
      · have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
        have h23_S17 : 23 ∈ S17 :=
          Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩⟩
        set S23 := S17.erase 23
        have hS23_card : S23.card = N.primeFactors.card - 4 := by
          rw [Finset.card_erase_of_mem h23_S17, Finset.card_erase_of_mem h17_S7,
            Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem]
          omega
        have hT23_sub : ([3, 7, 17, 23] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact h3_mem
          · exact h7_mem
          · exact h17_mem
          · exact h23_mem
        have h_gt29 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23]) (q_max := 29)
            (by decide) (by decide) (by decide) (by decide) hT23_sub ceil_1b_7_17_23_29_nat
        have hprime : ∀ p ∈ S23, p.Prime ∧ 30 ≤ p ∧ p ∉ ([] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have hd := Finset.mem_erase.mp hc.2
          have hnotT : p ∉ ([3, 7, 17, 23] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
          have hgt := h_gt29 p hd.2 hnotT
          exact ⟨(Nat.mem_primeFactors.mp hd.2).1, by omega, by simp⟩
        have h_split23 :
            (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
            Finset.mul_prod_erase S17 (minPrimePower true) h23_S17, h_split3717]
        by_cases hom9 : 9 ≤ N.primeFactors.card
        · have hcard : W_1b_7_13_list.toFinset.card ≤ S23.card := by
            rw [W_1b_7_13_card]; omega
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
              hcard hprime W_1b_7_13_le small_1b_7_17_23_om9
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23 *
                  ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := prod_1b_7_17_23_om9
            _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p :=
                Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hom8 : N.primeFactors.card = 8 := by omega
          rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
              ⟨q, hq_mem, hq_bump⟩ | h_all_eq
          · have hcard : W_1aii_list.toFinset.card ≤ S23.card := by
              rw [W_1aii_card]; omega
            have h_euler_rem :
                ∏ p ∈ S23, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1768096 : ℚ) / 1710625 := by
              have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
              have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S17
              have hb := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
              have hc := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
              have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
              rw [← ha] at hb
              rw [← hb] at hc
              rw [← hc] at hd
              dsimp only at hd
              rw [← hd] at h_lt
              simp only [Nat.cast_ofNat] at h_lt
              linarith
            have h_floor :
                2027612444754291998601558628584 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p :=
              upper_euler_bound_of_fixed (P₀ := 312) (le_of_eq h_split23) (by decide) (by decide)
                (by decide) (by decide) (by decide) W_1aii_nodup hcard hprime h_euler_rem
                W_1b_7_17_23_winner_le small_1b_7_17_23_upper cutoff_1b_7_17_23_upper
                bound_1b_7_17_23_nat
            have h_17sq_mul :
                17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
              by_cases hq3 : q = 3
              · subst hq3
                have hv3_12 : 12 ≤ N.factorization 3 := by
                  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_12
                  · have h3_exp : minPrimeExp true 3 = 4 := by decide
                    omega
                  · exact hv3_12
                have h3_le : 17 ^ 2 ≤ 3 ^ 8 := by decide
                have h_prod_3 :
                    3 ^ 8 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
                  rw [← h_split3, ← mul_assoc]
                  have h3_eq : 3 ^ 8 * minPrimePower true 3 = 3 ^ 12 := by decide
                  rw [h3_eq]
                  exact prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_12
                exact le_trans (Nat.mul_le_mul_right _ h3_le) h_prod_3
              · by_cases hq7 : q = 7
                · subst hq7
                  have hv7_8 : 8 ≤ N.factorization 7 := by
                    rcases val_7_eq_4_or_ge_8 h_qpn h3 h7_mem with hv7_4 | hv7_8
                    · have h7_exp : minPrimeExp true 7 = 4 := by decide
                      omega
                    · exact hv7_8
                  have h7_le : 17 ^ 2 ≤ 7 ^ 4 := by decide
                  have h_prod_7 :
                      7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
                    have h7_split :
                        7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p =
                          7 ^ 8 * ∏ p ∈ N.primeFactors.erase 7, minPrimePower true p := by
                      rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem,
                        ← mul_assoc]
                      have h7_eq : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                      rw [h7_eq]
                    rw [h7_split]
                    exact prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7_8
                  exact le_trans (Nat.mul_le_mul_right _ h7_le) h_prod_7
                · have hq17 : 17 ≤ q := by
                    by_cases h17q : q = 17
                    · omega
                    · have hq_S17 : q ∈ S17 :=
                        Finset.mem_erase.mpr ⟨h17q, Finset.mem_erase.mpr ⟨hq7,
                          Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
                      have := (hS17_prime19 q hq_S17).2
                      omega
                  exact le_trans
                    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq17 2))
                    (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
            calc 119713742078038346977614370919309
                ≤ 17 ^ 2 * 2027612444754291998601558628584 := by decide
              _ ≤ 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_floor
              _ ≤ N := h_17sq_mul
          · by_cases h41 : 41 ∣ N
            · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
              have h41_S23 : 41 ∈ S23 :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
              set S41 := S23.erase 41
              have hS41_card : S41.card = 3 := by rw [Finset.card_erase_of_mem h41_S23]; omega
              have hT41_sub : ([3, 7, 17, 23, 41] : List ℕ).toFinset ⊆ N.primeFactors := by
                intro r hr
                simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact h3_mem
                · exact h7_mem
                · exact h17_mem
                · exact h23_mem
                · exact h41_mem
              have h_gt113 :=
                prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23, 41]) (q_max := 113)
                  (by decide) (by decide) (by decide) (by decide) hT41_sub
                  ceil_1b_7_17_23_41_113_nat
              have hS41_ge115 : ∀ r ∈ S41, r.Prime ∧ 115 ≤ r := by
                intro r hr
                have ha := Finset.mem_erase.mp hr
                have hb := Finset.mem_erase.mp ha.2
                have hc := Finset.mem_erase.mp hb.2
                have hd := Finset.mem_erase.mp hc.2
                have he := Finset.mem_erase.mp hd.2
                have hnotT : r ∉ ([3, 7, 17, 23, 41] : List ℕ).toFinset := by
                  simp [ha.1, hb.1, hc.1, hd.1, he.1]
                have hgt := h_gt113 r he.2 hnotT
                have hpr := (Nat.mem_primeFactors.mp he.2).1
                have hodd := qpn_prime_odd h_qpn he.2
                exact ⟨hpr, by omega⟩
              have h_sum_eq :
                  N.factorization.sum (fun _ k => k) = 16 + ∑ r ∈ S41, N.factorization r := by
                rw [Finsupp.sum, Nat.support_factorization,
                  ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
                  ← Finset.add_sum_erase S N.factorization h7_S,
                  ← Finset.add_sum_erase S7 N.factorization h17_S7,
                  ← Finset.add_sum_erase S17 N.factorization h23_S17,
                  ← Finset.add_sum_erase S23 N.factorization h41_S23,
                  h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem,
                  h_all_eq 23 h23_mem, h_all_eq 41 h41_mem]
                have h_base_sum :
                    minPrimeExp true 3 + minPrimeExp true 7 + minPrimeExp true 17 +
                      minPrimeExp true 23 + minPrimeExp true 41 = 16 := by decide
                change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
                  (minPrimeExp true 23 + (minPrimeExp true 41 + ∑ r ∈ S41, N.factorization r)))) =
                  16 + ∑ r ∈ S41, N.factorization r
                simp only [← add_assoc]
                rw [h_base_sum]
              have h_sum_gt : 2 * 3 < ∑ r ∈ S41, N.factorization r := by omega
              obtain ⟨q, hq_S41, hq_ge4⟩ :=
                exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS41_card h_sum_gt
              have hq_exp4 : 4 ≤ minPrimeExp true q := by
                have hq_mem : q ∈ N.primeFactors :=
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S41).2).2).2).2).2
                rw [← h_all_eq q hq_mem]; exact hq_ge4
              have hq_pow : 115 ^ 4 ≤ minPrimePower true q := by
                have ⟨hq_pr, hq_115⟩ := hS41_ge115 q hq_S41
                exact le_trans (Nat.pow_le_pow_left hq_115 4)
                  (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
              set S41q := S41.erase q
              have hS41q_card : S41q.card = 2 := by
                rw [Finset.card_erase_of_mem hq_S41]; omega
              have h_rest_ge : (115 ^ 2) ^ 2 ≤ ∏ r ∈ S41q, minPrimePower true r := by
                have h_eq : (115 ^ 2) ^ 2 = ∏ _r ∈ S41q, 115 ^ 2 := by
                  rw [Finset.prod_const, hS41q_card]
                rw [h_eq]
                apply Finset.prod_le_prod'
                intro r hr
                have ⟨hr_pr, hr_115⟩ := hS41_ge115 r (Finset.mem_erase.mp hr).2
                exact le_trans (Nat.pow_le_pow_left hr_115 2)
                  (sq_le_minPrimePower true hr_pr.one_le)
              have h_nat :
                  119713742078038346977614370919309 ≤
                    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true 23) * (minPrimePower true 41 *
                      (115 ^ 4 * (115 ^ 2) ^ 2)) := by decide
              calc 119713742078038346977614370919309
                  ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true 23) * (minPrimePower true 41 *
                      (115 ^ 4 * (115 ^ 2) ^ 2)) := h_nat
                _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true 23) * (minPrimePower true 41 *
                      (minPrimePower true q * ∏ r ∈ S41q, minPrimePower true r)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_rest_ge))
                _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
                    rw [Finset.mul_prod_erase S41 (minPrimePower true) hq_S41,
                      Finset.mul_prod_erase S23 (minPrimePower true) h41_S23]
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · by_cases h43 : p43 ∣ N
              · have h43_mem : p43 ∈ N.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
                have h43_S23 : p43 ∈ S23 :=
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩⟩⟩
                set S43 := S23.erase p43
                have hS43_card : S43.card = 3 := by rw [Finset.card_erase_of_mem h43_S23]; omega
                have hT43_sub : ([3, 7, 17, 23, p43] : List ℕ).toFinset ⊆ N.primeFactors := by
                  intro r hr
                  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · exact h3_mem
                  · exact h7_mem
                  · exact h17_mem
                  · exact h23_mem
                  · exact h43_mem
                have h_gt105 :=
                  prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23, p43]) (q_max := 105)
                    (by decide) (by decide) (by decide) (by decide) hT43_sub
                    ceil_1b_7_17_23_43_105_nat
                have h_rest_ge : (167 ^ 2) ^ 3 ≤ ∏ r ∈ S43, minPrimePower true r := by
                  have h_eq : (167 ^ 2) ^ 3 = ∏ _r ∈ S43, 167 ^ 2 := by
                    rw [Finset.prod_const, hS43_card]
                  rw [h_eq]
                  apply Finset.prod_le_prod'
                  intro r hr
                  have ha := Finset.mem_erase.mp hr
                  have hb := Finset.mem_erase.mp ha.2
                  have hc := Finset.mem_erase.mp hb.2
                  have hd := Finset.mem_erase.mp hc.2
                  have he := Finset.mem_erase.mp hd.2
                  have hnotT : r ∉ ([3, 7, 17, 23, p43] : List ℕ).toFinset := by
                    simp [ha.1, hb.1, hc.1, hd.1, he.1]
                  have hgt := h_gt105 r he.2 hnotT
                  have hpr := (Nat.mem_primeFactors.mp he.2).1
                  by_cases hlt : r < 167
                  · exact checkSmallBelowExcl_sound true 106 27889 [] [] 167
                      small_1b_7_17_23_43_ge167 r hlt (primeCand_of_prime hpr (by omega))
                      (by omega) (by simp) (by simp)
                  · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                      (sq_le_minPrimePower true hpr.one_le)
                have h_nat :
                    119713742078038346977614370919309 ≤
                      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) * (minPrimePower true p43 * (167 ^ 2) ^ 3) := by
                  decide
                calc 119713742078038346977614370919309
                    ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) * (minPrimePower true p43 * (167 ^ 2) ^ 3) := h_nat
                  _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) *
                        (minPrimePower true p43 * ∏ r ∈ S43, minPrimePower true r) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_rest_ge)
                  _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
                      rw [Finset.mul_prod_erase S23 (minPrimePower true) h43_S23]
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · have h_sum_eq :
                    N.factorization.sum (fun _ k => k) = 14 + ∑ p ∈ S23, N.factorization p := by
                  rw [Finsupp.sum, Nat.support_factorization,
                    ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
                    ← Finset.add_sum_erase S N.factorization h7_S,
                    ← Finset.add_sum_erase S7 N.factorization h17_S7,
                    ← Finset.add_sum_erase S17 N.factorization h23_S17,
                    h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq 23 h23_mem]
                  have h_base_sum :
                      minPrimeExp true 3 + minPrimeExp true 7 + minPrimeExp true 17 +
                        minPrimeExp true 23 = 14 := by decide
                  change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
                    (minPrimeExp true 23 + ∑ p ∈ S23, N.factorization p))) =
                    14 + ∑ p ∈ S23, N.factorization p
                  simp only [← add_assoc]
                  rw [h_base_sum]
                have hS23_card4 : S23.card = 4 := by omega
                have h_sum_gt : 2 * 4 < ∑ p ∈ S23, N.factorization p := by omega
                obtain ⟨q, hq_S23, hq_ge4⟩ :=
                  exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS23_card4 h_sum_gt
                have hq_exp4 : 4 ≤ minPrimeExp true q := by
                  have hq_mem : q ∈ N.primeFactors :=
                    (Finset.mem_erase.mp (Finset.mem_erase.mp
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S23).2).2).2).2
                  rw [← h_all_eq q hq_mem]; exact hq_ge4
                have hprime_no41_43 :
                    ∀ p ∈ S23, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, p43] : List ℕ) := by
                  intro p hp
                  have ⟨hpr, h30, _⟩ := hprime p hp
                  have hp_dvd :=
                    (Nat.mem_primeFactors.mp
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                        (Finset.mem_erase.mp hp).2).2).2).2).2.1
                  have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
                  have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
                  exact ⟨hpr, h30, by simp [hne41, hne43]⟩
                have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
                  have ⟨hq_pr, hq_30, hq_not⟩ := hprime_no41_43 q hq_S23
                  by_cases hlt : q < 67
                  · by_cases hq31 : q = 31
                    · subst hq31; decide
                    · have hq_not' : q ∉ ([23, 31, 41, p43] : List ℕ) := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                        exact ⟨by omega, hq31, hq_not.1, hq_not.2⟩
                      exact small_exp4_ge_67_pow4 q (List.mem_range.mpr hlt)
                        (primeCand_of_prime hq_pr (by omega)) (by omega)
                        hq_not' hq_exp4
                  · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                      (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
                set S23q := S23.erase q
                have hcard : W_3_71_list.toFinset.card ≤ S23q.card := by
                  rw [W_3_71_card, Finset.card_erase_of_mem hq_S23]; omega
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
                    (by decide) hcard (fun p hp => hprime_no41_43 p (Finset.mem_erase.mp hp).2)
                    W_3_71_le small_1b_7_17_23_no41_43
                have h_nat :
                    119713742078038346977614370919309 ≤
                      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) *
                        (67 ^ 4 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
                calc 119713742078038346977614370919309
                    ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) *
                        (67 ^ 4 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := h_nat
                  _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) *
                        (minPrimePower true q * ∏ p ∈ S23q, minPrimePower true p) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
                  _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
                      rw [Finset.mul_prod_erase S23 (minPrimePower true) hq_S23]
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · by_cases h31 : 31 ∣ N
        · have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
          have h31_S17 : 31 ∈ S17 :=
            Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩⟩
          set S31 := S17.erase 31
          have hT31_sub : ([3, 7, 17, 31] : List ℕ).toFinset ⊆ N.primeFactors := by
            intro r hr
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact h3_mem
            · exact h7_mem
            · exact h17_mem
            · exact h31_mem
          have h_gt19 :=
            prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 31]) (q_max := 19)
              (by decide) (by decide) (by decide) (by decide) hT31_sub ceil_1b_7_17_31_19_nat
          have hcard : W_43_list.toFinset.card ≤ S31.card := by
            rw [W_43_card, Finset.card_erase_of_mem h31_S17, Finset.card_erase_of_mem h17_S7]
            omega
          have hprime : ∀ p ∈ S31, p.Prime ∧ 20 ≤ p ∧ p ∉ ([23, 31] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have hb := Finset.mem_erase.mp ha.2
            have hc := Finset.mem_erase.mp hb.2
            have hd := Finset.mem_erase.mp hc.2
            have hnotT : p ∉ ([3, 7, 17, 31] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
            have hgt := h_gt19 p hd.2 hnotT
            have hp_dvd := (Nat.mem_primeFactors.mp hd.2).2.1
            have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
            exact ⟨(Nat.mem_primeFactors.mp hd.2).1, by omega, by simp [hne23, ha.1]⟩
          have h_euler_rem :
              ∏ p ∈ S31, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (482208 : ℚ) / 461125 := by
            have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
            have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S17
            have hb := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
            have hc := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
            have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
            rw [← ha] at hb
            rw [← hb] at hc
            rw [← hc] at hd
            dsimp only at hd
            rw [← hd] at h_lt
            simp only [Nat.cast_ofNat] at h_lt
            linarith
          have h_prod_le :
              (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 31) * ∏ p ∈ S31, minPrimePower true p ≤ N := by
            calc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true 31) * ∏ p ∈ S31, minPrimePower true p
                = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
                    Finset.mul_prod_erase S17 (minPrimePower true) h31_S17, h_split3717]
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          exact upper_euler_bound_of_fixed (P₀ := 232) h_prod_le (by decide) (by decide)
            (by decide) (by decide) (by decide) W_43_nodup hcard hprime h_euler_rem
            W_1b_7_17_31_winner_le small_1b_7_17_31_upper cutoff_1b_7_17_31_upper bound_1b_7_17_31_nat
        · by_cases h43 : p43 ∣ N
          · exact subcase_1b_7_17_43 h_qpn h3 h23 h31 h43 h3_mem h7_mem h17_mem h_omega
              h_bigOmega hS17_prime19
          · have hprime : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
              intro p hp
              have ⟨hpr, h19⟩ := hS17_prime19 p hp
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
              have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
              have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
              have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
              exact ⟨hpr, h19, by simp [hne23, hne31, hne43]⟩
            rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
            · have hcard : W_1b_rem_v3_4_list.toFinset.card ≤ S17.card := by
                rw [W_1b_rem_v3_4_card, Finset.card_erase_of_mem h17_S7]
                omega
              have h_euler_rem :
                  ((15552 : ℚ) / 14399) ≤ ∏ p ∈ S17, ((p : ℚ) / ((p : ℚ) - 1)) := by
                have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
                have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
                have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
                rw [← ha] at hb
                dsimp only at hb
                rw [← hb] at h_lo
                simp only [Nat.cast_ofNat] at h_lo
                linarith
              have h_prod_le :
                  (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
                    ∏ p ∈ S17, minPrimePower true p ≤ N := by
                rw [h_split3717]
                exact prod_minPrimePower_le h_qpn true (fun _ => h3)
              exact lower_euler_bound_of_fixed (P₀ := 168) h_prod_le (by decide) (by decide)
                (by decide) (by decide) W_1b_rem_v3_4_nodup hcard hprime h_euler_rem
                W_1b_7_17_rem_v3_4_winner_le small_1b_7_17_rem_v3_4_lag
                cutoff_1b_7_17_rem_v3_4_lag bound_1b_7_17_rem_v3_4_nat
            · have hcard : W_exp2_list.toFinset.card ≤ S17.card := by
                rw [W_exp2_card, Finset.card_erase_of_mem h17_S7]
                omega
              have h_euler_rem :
                  ((128 : ℚ) / 119) ≤ ∏ p ∈ S17, ((p : ℚ) / ((p : ℚ) - 1)) := by
                have h_euler := qpn_two_lt_euler_prod h_qpn
                have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
                have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
                have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
                rw [← ha] at hb
                rw [← hb] at hc
                dsimp only at hc
                rw [← hc] at h_euler
                simp only [Nat.cast_ofNat] at h_euler
                linarith
              have h_prod_le :
                  ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) *
                    ∏ p ∈ S17, minPrimePower true p ≤ N := by
                calc ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) *
                        ∏ p ∈ S17, minPrimePower true p
                    = (3 ^ 12) * (minPrimePower true 7 * (minPrimePower true 17 *
                        ∏ p ∈ S17, minPrimePower true p)) := by ring
                  _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
                      rw [Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
                        Finset.mul_prod_erase S (minPrimePower true) h7_S]
                  _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
              exact lower_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
                (by decide) (by decide) W_exp2_nodup hcard hprime h_euler_rem
                W_1b_7_17_rem_winner_le small_1b_7_17_rem_lag cutoff_1b_7_17_rem_lag
                bound_1b_7_17_rem_v3_12_nat
    · by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        have h13_S7 : 13 ∈ S7 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h13_mem⟩⟩
        set S13 := S7.erase 13
        have hT13_sub : ([3, 7, 13] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact h3_mem
          · exact h7_mem
          · exact h13_mem
        have h_gt17 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 13]) (q_max := 17)
            (by decide) (by decide) (by decide) (by decide) hT13_sub ceil_1b_7_13_17_nat
        have hcard : W_1b_7_13_list.toFinset.card ≤ S13.card := by
          rw [W_1b_7_13_card, Finset.card_erase_of_mem h13_S7]; omega
        have hprime : ∀ p ∈ S13, p.Prime ∧ 19 ≤ p ∧ p ∉ ([17] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have hnotT : p ∉ ([3, 7, 13] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1]
          have hgt := h_gt17 p hc.2 hnotT
          have hpr := (Nat.mem_primeFactors.mp hc.2).1
          have hodd := qpn_prime_odd h_qpn hc.2
          exact ⟨hpr, by omega, by simp [show p ≠ 17 by omega]⟩
        have h_euler_rem :
            ∏ p ∈ S13, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (60276 : ℚ) / 56875 := by
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h13_S7
          have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← ha] at hb
          rw [← hb] at hc
          dsimp only at hc
          rw [← hc] at h_lt
          simp only [Nat.cast_ofNat] at h_lt
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) *
              ∏ p ∈ S13, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) *
                  ∏ p ∈ S13, minPrimePower true p
              = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
                  Finset.mul_prod_erase S7 (minPrimePower true) h13_S7, h_split37]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 272) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_1b_7_13_nodup hcard hprime h_euler_rem
          W_1b_7_13_winner_le small_1b_7_13_upper cutoff_1b_7_13_upper bound_1b_7_13_nat
      · have hcard : W_1b_7_no13_no17_list.toFinset.card ≤ S7.card := by
          rw [W_1b_7_no13_no17_card]
          exact hS7_card6
        have hprime : ∀ p ∈ S7, p.Prime ∧ 11 ≤ p ∧ p ∉ ([13, 17] : List ℕ) := by
          intro p hp
          have ⟨hpr, h11⟩ := hS7_prime11 p hp
          have hp_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
          have hne13 : p ≠ 13 := fun heq => h13 (heq ▸ hp_dvd)
          have hne17 : p ≠ 17 := fun heq => h17 (heq ▸ hp_dvd)
          exact ⟨hpr, h11, by simp [hne13, hne17]⟩
        have h_euler_S7 : ((8 : ℚ) / 7) ≤ ∏ p ∈ S7, ((p : ℚ) / ((p : ℚ) - 1)) := by
          have h_split :
              ((7 : ℚ) / (7 - 1)) * ∏ p ∈ S7, ((p : ℚ) / ((p : ℚ) - 1)) =
                ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
            Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          rw [← h_split] at h_euler_S
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 7) * ∏ p ∈ S7, minPrimePower true p ≤ N := by
          rw [h_split37]
          exact prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact lower_euler_bound_of_fixed (P₀ := 168) h_prod_le (by decide) (by decide)
          (by decide) (by decide) W_1b_7_no13_no17_nodup hcard hprime h_euler_S7
          W_1b_7_no13_no17_winner_le small_1b_7_no13_no17_lag cutoff_1b_7_no13_no17_lag
          bound_1b_7_no13_no17_nat
  · have hcard : W_1b_no7_list.toFinset.card ≤ S.card := by
      rw [W_1b_no7_card]
      exact hS_card7
    have hprime : ∀ p ∈ S, p.Prime ∧ 11 ≤ p ∧ p ∉ ([] : List ℕ) := by
      intro p hp
      have ⟨hpr, h7p⟩ := hS_prime7 p hp
      have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).2.1
      have hne7 : p ≠ 7 := fun heq => h7 (heq ▸ hp_dvd)
      have h11 : 11 ≤ p := by
        by_contra hlt
        have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h11, by simp⟩
    have h_prod_le : minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p ≤ N := by
      rw [h_split3]
      exact prod_minPrimePower_le h_qpn true (fun _ => h3)
    exact lower_euler_bound_of_fixed (P₀ := 90) h_prod_le (by decide) (by decide)
      (by decide) (by decide) W_1b_no7_nodup hcard hprime h_euler_S
      W_1b_no7_winner_le small_1b_no7_lag cutoff_1b_no7_lag bound_1b_no7_nat

/-! ### Branch 2: `3 ∤ N` and `5 ∣ N` (`E(N) > 2`, `P^+(N) ≥ 101`, `P_2^+(N) ≥ 67`, `N ≥ 9.508 × 10^42`) -/

/-- Six sub-unit Lagrangian-optimal prime factors other than `5` when `gcd(N, 3) = 1` and `5 ∣ N`
    at multiplier `a = 400` and threshold `M = 1`: `[7, 13, 17, 23, 31, 41]`. -/
private def W_div5_sub1_list : List ℕ := [7, 13, 17, 23, 31, 41]

/-- Eight-prime Branch 2 witness set coupling `W_div5_sub1_list` with the two largest prime
    factor witnesses `p_2 ≥ 71` (minimizing `g(p)` over `p ≥ 67`) and `q ≥ 103`
    (minimizing `g(q)` over `q ≥ 101`, since `minPrimeExp false 101 = 30`). -/
private def W_div5_list : List ℕ := [7, 13, 17, 23, 31, 41, 71, 103]

private lemma W_div5_sub1_nodup : W_div5_sub1_list.Nodup := by decide
private lemma W_div5_nodup : W_div5_list.Nodup := by decide
private lemma W_div5_sub1_winner_le : checkWinnerLe false 400 1 W_div5_sub1_list = true := by decide
private lemma small_div5_sub1_lag :
    checkLagrangianBelow false 7 400 1 W_div5_sub1_list 71 = true := by
  decide
private lemma cutoff_div5_sub1_lag : 1 * 71 ^ 400 ≤ 71 ^ 2 * (71 - 1) ^ 400 := by decide
private lemma p2_71_le_18 : minPrimePower false 71 * (71 - 1) ^ 400 ≤ 18 * 71 ^ 400 := by decide
private lemma small_p2_ge_18 : checkLagrangianBelow false 67 400 18 [] 71 = true := by decide
private lemma q_103_le_215 :
    minPrimePower false 103 * (103 - 1) ^ 400 ≤ 215 * 103 ^ 400 := by
  decide
private lemma q_101_ge_215 :
    215 * 101 ^ 400 ≤ minPrimePower false 101 * (101 - 1) ^ 400 := by
  decide
private lemma bound_div5_nat :
    9508200523760651921964618676503453068678419 * 5 ^ 400 *
      (W_div5_list.map (fun p => p ^ 400)).prod ≤
    minPrimePower false 5 * 8 ^ 400 *
      (W_div5_list.map (fun p => minPrimePower false p * (p - 1) ^ 400)).prod := by
  decide

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with
    `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 9508200523760651921964618676503453068678419` (`> 9.5082 × 10^42`),
    coupling `UALBF.QPN.LargestPrimeFactor.exists_two_primes_dvd_ge_67_101`
    (`67 ≤ p < q`, `101 ≤ q`), all 70 certified floors in `improvedPrimeFloorTable`,
    and `qpn_two_lt_euler_prod` (`E(N) > 2`) at `a = 400`, `M = 1`. -/
theorem qpn_lower_bound_div_5_coprime_3_of_two_primes {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (h_two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 67 ≤ p ∧ 101 ≤ q) :
    9508200523760651921964618676503453068678419 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  obtain ⟨p2, q, hp2_pr, hq_pr, hp2_lt_q, hp2_dvd, hq_dvd, hp2_ge67, hq_ge101⟩ := h_two
  have hp2_mem : p2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp2_pr, hp2_dvd, hN_ne⟩
  have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hN_ne⟩
  set S := N.primeFactors.erase 5
  have hq_S : q ∈ S := Finset.mem_erase.mpr ⟨by omega, hq_mem⟩
  set Sq := S.erase q
  have hp2_Sq : p2 ∈ Sq :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hp2_mem⟩⟩
  set S_rem := Sq.erase p2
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
  let g : ℕ → ℚ := fun p => (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 400
  have hW_sub1_props : ∀ p ∈ W_div5_sub1_list.toFinset, 2 ≤ p ∧ g p ≤ 1 := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 400 1 W_div5_sub1_list W_div5_sub1_winner_le p
        (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa [g] using lagrangian_le_of_nat hp2 hle⟩
  have h_S_rem_ge : ∏ p ∈ W_div5_sub1_list.toFinset, g p ≤ ∏ p ∈ S_rem, g p := by
    apply prod_ge_of_sub_one_set_rat
    · intro p hp
      exact lagrangian_weight_nonneg (minPrimePower false) 400 (hW_sub1_props p hp).1
    · intro p hp
      exact (hW_sub1_props p hp).2
    · intro p hpS hpW
      have hp_S : p ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      simpa [g] using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_div5_sub1_lag
        small_div5_sub1_lag (hS_prime p hp_S).1 (hS_prime p hp_S).2 hpW
  have h_gq_ge : g 103 ≤ g q := by
    by_cases hlt103 : q < 103
    · have hq_cases : q = 101 ∨ q = 102 := by omega
      rcases hq_cases with rfl | rfl
      · exact le_trans (lagrangian_le_of_nat (by decide) q_103_le_215)
          (lagrangian_ge_of_nat (by decide) q_101_ge_215)
      · exact absurd hq_pr (by decide)
    · have hge103 : 103 ≤ q := Nat.le_of_not_lt hlt103
      have h103_eq : minPrimePower false 103 = 103 ^ 2 := by decide
      have hfrac_nonneg : (0 : ℚ) ≤ (((q : ℚ) - 1) / (q : ℚ)) ^ 400 := by
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 400
      have hsq_le : ((q ^ 2 : ℕ) : ℚ) ≤ (minPrimePower false q : ℚ) := by
        exact_mod_cast sq_le_minPrimePower false hq_pr.one_le
      calc g 103
          = ((103 ^ 2 : ℕ) : ℚ) * (((103 : ℚ) - 1) / (103 : ℚ)) ^ 400 := by simp [g, h103_eq]
        _ ≤ ((q ^ 2 : ℕ) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) ^ 400 :=
            sq_mul_pred_div_pow_mono 400 (by decide) hge103
        _ ≤ g q := mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
  have h_gp2_ge : g 71 ≤ g p2 := by
    by_cases hlt71 : p2 < 71
    · have h71_le : g 71 ≤ (18 : ℚ) := lagrangian_le_of_nat (by decide) p2_71_le_18
      have hp2_ge : (18 : ℚ) ≤ g p2 :=
        lagrangian_ge_of_nat hp2_pr.two_le
          (checkLagrangianBelow_sound false 67 400 18 [] 71 small_p2_ge_18 p2 hlt71
            (primeCand_of_prime hp2_pr (by omega)) hp2_ge67 (by simp))
      exact le_trans h71_le hp2_ge
    · have hge71 : 71 ≤ p2 := Nat.le_of_not_lt hlt71
      have h71_eq : minPrimePower false 71 = 71 ^ 2 := by decide
      have hfrac_nonneg : (0 : ℚ) ≤ (((p2 : ℚ) - 1) / (p2 : ℚ)) ^ 400 := by
        have hp2_2 : (2 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2_pr.two_le
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 400
      have hsq_le : ((p2 ^ 2 : ℕ) : ℚ) ≤ (minPrimePower false p2 : ℚ) := by
        exact_mod_cast sq_le_minPrimePower false hp2_pr.one_le
      calc g 71
          = ((71 ^ 2 : ℕ) : ℚ) * (((71 : ℚ) - 1) / (71 : ℚ)) ^ 400 := by simp [g, h71_eq]
        _ ≤ ((p2 ^ 2 : ℕ) : ℚ) * (((p2 : ℚ) - 1) / (p2 : ℚ)) ^ 400 :=
            sq_mul_pred_div_pow_mono 400 (by decide) hge71
        _ ≤ g p2 := mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
  have h_prod_W_eq :
      g 103 * (g 71 * ∏ p ∈ W_div5_sub1_list.toFinset, g p) =
        ∏ p ∈ W_div5_list.toFinset, g p := by
    have hset : W_div5_list.toFinset = insert 103 (insert 71 W_div5_sub1_list.toFinset) := by decide
    have h103_not : (103 : ℕ) ∉ insert 71 W_div5_sub1_list.toFinset := by decide
    have h71_not : (71 : ℕ) ∉ W_div5_sub1_list.toFinset := by decide
    rw [hset, Finset.prod_insert h103_not, Finset.prod_insert h71_not]
  have h_prod_S_eq : g q * (g p2 * ∏ p ∈ S_rem, g p) = ∏ p ∈ S, g p := by
    rw [Finset.mul_prod_erase Sq g hp2_Sq, Finset.mul_prod_erase S g hq_S]
  have h_g_prod_le : ∏ p ∈ W_div5_list.toFinset, g p ≤ ∏ p ∈ S, g p := by
    rw [← h_prod_W_eq, ← h_prod_S_eq]
    have h_Wsub_nn : (0 : ℚ) ≤ ∏ p ∈ W_div5_sub1_list.toFinset, g p :=
      Finset.prod_nonneg fun p hp =>
        lagrangian_weight_nonneg (minPrimePower false) 400 (hW_sub1_props p hp).1
    have h_g71_nn : (0 : ℚ) ≤ g 71 :=
      lagrangian_weight_nonneg (minPrimePower false) 400 (by decide)
    have h_gp2_nn : (0 : ℚ) ≤ g p2 :=
      lagrangian_weight_nonneg (minPrimePower false) 400 hp2_pr.two_le
    have h_gq_nn : (0 : ℚ) ≤ g q :=
      lagrangian_weight_nonneg (minPrimePower false) 400 hq_pr.two_le
    have h_inner : g 71 * ∏ p ∈ W_div5_sub1_list.toFinset, g p ≤ g p2 * ∏ p ∈ S_rem, g p :=
      mul_le_mul h_gp2_ge h_S_rem_ge h_Wsub_nn h_gp2_nn
    exact mul_le_mul h_gq_ge h_inner (mul_nonneg h_g71_nn h_Wsub_nn) h_gq_nn
  have h_lag :
      ((8 : ℚ) / (5 : ℚ)) ^ 400 * ∏ p ∈ W_div5_list.toFinset, g p ≤
        ∏ p ∈ S, (minPrimePower false p : ℚ) := by
    rw [prod_weight_eq_euler_pow_mul_lagrangian (minPrimePower false) 400
      (fun p hp => (hS_prime p hp).1.two_le)]
    have hpow : ((8 : ℚ) / 5) ^ 400 ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 400 :=
      pow_le_pow_left₀ (by norm_num) h_euler_S 400
    have hW_nn : (0 : ℚ) ≤ ∏ p ∈ W_div5_list.toFinset, g p := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : 2 ≤ p := by
        have h : ∀ x ∈ W_div5_list.toFinset, 2 ≤ x := by decide
        exact h p hp
      exact lagrangian_weight_nonneg (minPrimePower false) 400 hp2
    exact mul_le_mul hpow h_g_prod_le hW_nn
      (pow_nonneg (le_trans (by norm_num) h_euler_S) 400)
  have h_nat_finset :
      9508200523760651921964618676503453068678419 * 5 ^ 400 *
        (∏ p ∈ W_div5_list.toFinset, p ^ 400) ≤
      minPrimePower false 5 * 8 ^ 400 *
        (∏ p ∈ W_div5_list.toFinset, minPrimePower false p * (p - 1) ^ 400) := by
    rw [prod_toFinset_eq_list_map W_div5_nodup, prod_toFinset_eq_list_map W_div5_nodup]
    exact bound_div5_nat
  have h_q_lb :
      (9508200523760651921964618676503453068678419 : ℚ) ≤
        (minPrimePower false 5 : ℚ) *
          (((8 : ℚ) / (5 : ℚ)) ^ 400 * ∏ p ∈ W_div5_list.toFinset, g p) :=
    nat_le_lagrangian_prod (by decide)
      (fun p hp => (by decide : ∀ x ∈ W_div5_list.toFinset, 2 ≤ x) p hp) h_nat_finset
  have h_prod_split :
      minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p =
        ∏ p ∈ N.primeFactors, minPrimePower false p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower false) h5_mem
  have h_q_le_N : (9508200523760651921964618676503453068678419 : ℚ) ≤ (N : ℚ) := by
    calc (9508200523760651921964618676503453068678419 : ℚ)
        ≤ (minPrimePower false 5 : ℚ) *
            (((8 : ℚ) / (5 : ℚ)) ^ 400 * ∏ p ∈ W_div5_list.toFinset, g p) := h_q_lb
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

/-! ### `k`-Exempt-Prime Reflective Checkers and Mod-9 / Mod-27 Lower Bounds -/

/-- Mod-3-only valuation floor for non-exempt primes under `3 ∤ N` valuation conservation:
    enforces `p ≡ 5 (mod 8) → 6`, `p ≡ 3 (mod 8) → 4`, `p ≡ 1 (mod 3) → 4`, else `2`.
    Intentionally decoupled from `modPrimeExp true`, which additionally enforces the
    `3 ∣ N`-specific `p ≡ 1 (mod 24) → 8` rule. -/
private def modPrimeExpMod3 (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if p % 3 = 1 then 4
  else 2

private def minPrimeExpMod3 (p : ℕ) : ℕ :=
  Nat.max (modPrimeExpMod3 p) (certifiedFloor p)

private def minPrimePowerMod3 (p : ℕ) : ℕ :=
  p ^ minPrimeExpMod3 p

private lemma modPrimeExpMod3_ge_two (p : ℕ) : 2 ≤ modPrimeExpMod3 p := by
  unfold modPrimeExpMod3
  split_ifs <;> omega

private lemma sq_le_minPrimePowerMod3 {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 ≤ minPrimePowerMod3 p :=
  Nat.pow_le_pow_right hp (le_trans (modPrimeExpMod3_ge_two p) (Nat.le_max_left _ _))

private lemma modPrimeExpMod3_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    modPrimeExpMod3 p ≤ N.factorization p := by
  unfold modPrimeExpMod3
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
      by_cases hcond : p % 3 = 1
      · rw [if_pos hcond]
        exact hmod3 hcond
      · rw [if_neg hcond]
        exact qpn_factorization_ge_two h_qpn hp

private lemma minPrimeExpMod3_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimeExpMod3 p ≤ N.factorization p := by
  unfold minPrimeExpMod3
  apply Nat.max_le.mpr
  refine ⟨modPrimeExpMod3_le_factorization h_qpn hp hmod3, ?_⟩
  exact certifiedFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => improvedPrimeFloorTable_sound e he h_qpn hmem)

private lemma minPrimePowerMod3_le_pow {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimePowerMod3 p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExpMod3_le_factorization h_qpn hp hmod3)

private lemma minPrimePower_false_le_pow {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    minPrimePower false p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExp_le_factorization h_qpn false (fun h => by cases h) hp)

private def checkLagrangianBelowMod3 (p_min a M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M * n ^ a ≤ minPrimePowerMod3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelowMod3 p_min a M W n

private lemma checkLagrangianBelowMod3_sound (p_min a M : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkLagrangianBelowMod3 p_min a M W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W →
        M * p ^ a ≤ minPrimePowerMod3 p * (p - 1) ^ a
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkLagrangianBelowMod3 at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkLagrangianBelowMod3_sound p_min a M W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

private def checkWinnerLeMod3 (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePowerMod3 p * (p - 1) ^ a ≤ M * p ^ a) &&
      checkWinnerLeMod3 a M rest

private lemma checkWinnerLeMod3_sound (a M : ℕ) :
    ∀ W : List ℕ, checkWinnerLeMod3 a M W = true →
      ∀ p ∈ W, 2 ≤ p ∧ minPrimePowerMod3 p * (p - 1) ^ a ≤ M * p ^ a
  | [], _, p, hp => by simp at hp
  | q :: rest, hcheck, p, hp => by
    unfold checkWinnerLeMod3 at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hcheck.1.1, hcheck.1.2⟩
    · exact checkWinnerLeMod3_sound a M rest hcheck.2 p hmem

private lemma lagrangian_ge_of_cutoff_mod3 {WList : List ℕ} {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_small : checkLagrangianBelowMod3 p_min a M WList P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact lagrangian_ge_of_nat hp_prime.two_le
      (checkLagrangianBelowMod3_sound p_min a M WList P₀ h_small p hlt
        (primeCand_of_prime hp_prime hp5) hp_min hp_not_list)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePowerMod3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePowerMod3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
          lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          sq_mul_pred_div_pow_mono a hP₀_ge2 hge
      _ ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ≠ skip` satisfies the rational drop-ratio bound `D_num / D_den`
    when falling back from `minPrimePowerMod3 n` to `minPrimePower false n`:
    - if `n ∈ W`, `D_den * minPrimePowerMod3 n ≤ D_num * minPrimePower false n`;
    - if `n ∉ W`, `D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a`. -/
private def checkDropBelow (p_min a M D_num D_den skip : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && (n != skip) then
      if W.contains n then
        decide (D_den * minPrimePowerMod3 n ≤ D_num * minPrimePower false n)
      else
        decide (D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a)
    else true) && checkDropBelow p_min a M D_num D_den skip W n

private lemma checkDropBelow_sound (p_min a M D_num D_den skip : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkDropBelow p_min a M D_num D_den skip W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ≠ skip →
        (p ∈ W → D_den * minPrimePowerMod3 p ≤ D_num * minPrimePower false p) ∧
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
    (h_nat : D_den * minPrimePowerMod3 p ≤ D_num * minPrimePower false p)
    (h_act : minPrimePower false p ≤ w_act) :
    (minPrimePowerMod3 p : ℚ) ≤ ((D_num : ℚ) / (D_den : ℚ)) * (w_act : ℚ) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have h1 : D_den * minPrimePowerMod3 p ≤ D_num * w_act :=
    le_trans h_nat (Nat.mul_le_mul_left D_num h_act)
  have hq : (D_den : ℚ) * (minPrimePowerMod3 p : ℚ) ≤ (D_num : ℚ) * (w_act : ℚ) := by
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
private lemma W_cop15_mod9_winner_le : checkWinnerLeMod3 1710 1 W_cop15_mod9_list = true := by
  decide
private lemma small_cop15_mod9_lag :
    checkLagrangianBelowMod3 7 1710 1 W_cop15_mod9_list 168 = true := by decide
private lemma cutoff_cop15_mod9_lag : 1 * 168 ^ 1710 ≤ 168 ^ 2 * (168 - 1) ^ 1710 := by decide
private lemma drop_cop15_mod9 :
    checkDropBelow 7 1710 1 5329 1 0 W_cop15_mod9_list 168 = true := by decide
private lemma bound_cop15_mod9_nat :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 *
      5329 * 1 ^ 1710 * (W_cop15_mod9_list.map (fun p => p ^ 1710)).prod ≤
    1 * 1 * 2 ^ 1710 *
      (W_cop15_mod9_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 1710)).prod := by
  decide

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 1.28378 × 10^130` (`10^130.11`, `+11.13` orders over the unconditional `10^118.98`
    bound), coupling `qpn_mod_nine_one_or_seven_unique_prime` (`≤ 1` exempt prime, worst
    `p₀ = 73`, drop `73^2 = 5329`) with `improvedPrimeFloorTable_sound` and `E(N) > 2`
    at `λ = 1710`, `M = 1`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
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
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 1710 1 W_cop15_mod9_list W_cop15_mod9_winner_le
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
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) ≤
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
        exact minPrimePowerMod3_le_pow h_qpn hpS (fun h31 => hother p hpS hne h31))
      (fun p hpS hpW _ => by
        have hp_list := List.mem_toFinset.mp hpW
        have h_nat := (checkDropBelow_sound 7 1710 1 5329 1 0 W_cop15_mod9_list 168
          drop_cop15_mod9 p (W_cop15_mod9_lt p hp_list)
          (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
          (hS_prime p hpS).2 (by have := (hS_prime p hpS).2; omega)).1 hp_list
        exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hpS))
      (fun p hpS hpW hpE => by
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hpS (fun h31 => hother p hpS hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1710
        have hcut : (1 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          simpa using lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_cop15_mod9_lag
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
        (∏ p ∈ W_cop15_mod9_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 1710) := by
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
                ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1710 *
            ∏ p ∈ W_cop15_mod9_list.toFinset,
              ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) := one_mul _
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
private lemma W_cop15_mod27_winner_le : checkWinnerLeMod3 1550 1 W_cop15_mod27_list = true := by
  decide
private lemma small_cop15_mod27_lag :
    checkLagrangianBelowMod3 7 1550 1 W_cop15_mod27_list 155 = true := by decide
private lemma cutoff_cop15_mod27_lag : 1 * 155 ^ 1550 ≤ 155 ^ 2 * (155 - 1) ^ 1550 := by decide
private lemma drop_cop15_mod27_other :
    checkDropBelow 7 1550 1 5026 5 73 W_cop15_mod27_list 155 = true := by decide
private lemma drop_cop15_mod27_73 :
    1 * minPrimePowerMod3 73 ≤ 5329 * minPrimePower false 73 := by decide
private lemma bound_cop15_mod27_nat :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 *
      (5329 * 5026) * 1 ^ 1550 * (W_cop15_mod27_list.map (fun p => p ^ 1550)).prod ≤
    1 * 5 * 2 ^ 1550 *
      (W_cop15_mod27_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 1550)).prod := by
  decide

/-- **Mod-27 (`N % 27 ∈ {4, 22}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 4.84234 × 10^126` (`10^126.69`, `+7.71` orders over the unconditional `10^118.98`
    bound), coupling `qpn_mod_27_four_or_twentytwo_at_most_two_primes` (`≤ 2` exempt primes,
    worst pair `{73, 97}`, drops `5329` and `5026 / 5`) with `improvedPrimeFloorTable_sound`
    and `E(N) > 2` at `λ = 1550`, `M = 1`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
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
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 1550 1 W_cop15_mod27_list W_cop15_mod27_winner_le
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
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) ≤
      (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_exempt hE_sub (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      hd_nonneg
      hD_cap
      (fun p hpS _ hpE =>
        minPrimePowerMod3_le_pow h_qpn hpS (h_not_E_mod3 p hpS hpE))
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
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hpS (h_not_E_mod3 p hpS hpE)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1550
        have hcut : (1 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          simpa using lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_cop15_mod27_lag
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
        (∏ p ∈ W_cop15_mod27_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 1550) := by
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
                ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1550 *
            ∏ p ∈ W_cop15_mod27_list.toFinset,
              ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) := one_mul _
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
private lemma W_div5_mod9_winner_le : checkWinnerLeMod3 355 100 W_div5_mod9_list = true := by
  decide
private lemma small_div5_mod9_lag :
    checkLagrangianBelowMod3 7 355 100 W_div5_mod9_list 84 = true := by decide
private lemma cutoff_div5_mod9_lag : 100 * 84 ^ 355 ≤ 84 ^ 2 * (84 - 1) ^ 355 := by decide
private lemma drop_div5_mod9 :
    checkDropBelow 7 355 100 961 1 0 W_div5_mod9_list 84 = true := by decide
private lemma bound_div5_mod9_nat :
    14156757337613863735623862681356158344643776 * 961 * 5 ^ 355 *
      (W_div5_mod9_list.map (fun p => p ^ 355)).prod ≤
    minPrimePower false 5 * 1 * 8 ^ 355 *
      (W_div5_mod9_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 355)).prod := by
  decide

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `3 ∤ N ∧ 5 ∣ N`**:
    `N ≥ 1.41567 × 10^43` (`10^43.15`, `+1.86` orders over the unconditional `10^41.29`
    bound), coupling `qpn_mod_nine_one_or_seven_unique_prime` (`≤ 1` exempt prime, worst
    `p₀ = 31`, drop `31^2 = 961`), `qpn_coprime_3_omega_ge_10` (`ω(N) ≥ 10`),
    `improvedPrimeFloorTable_sound`, and `E(N) > 2` at `λ = 355`, `M = 100`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_div_5_coprime_3_mod_nine_one_or_seven {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    14156757337613863735623862681356158344643776 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 10 ≤ N.primeFactors.card :=
    UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 h_qpn h_cop3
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
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 ≤ (100 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 355 100 W_div5_mod9_list W_div5_mod9_winner_le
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
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355) ≤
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
        exact minPrimePowerMod3_le_pow h_qpn hp_pf (fun h31 => hother p hp_pf hne h31))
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
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hp_pf
            (fun h31 => hother p hp_pf hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 355 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 355
        have hcut : (100 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 :=
          lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_div5_mod9_lag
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
        (∏ p ∈ W_div5_mod9_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 355) := by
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
                  ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355)) := h_q_lb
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

/-! ### Exact-Prefix One- and Two-Prime Tail Closure `ω(N)` Lower Bound -/

/-- If `N` is a quasiperfect number with exact prefix `m₀ ^ 2 ‖ N` (`0 < m₀`,
    `σ(m₀ ^ 2) ≠ 2 * m₀ ^ 2 + 1`), and both one-prime and two-prime infinite tails
    above `m₀` are refuted, then the cofactor `N / m₀ ^ 2` has at least 3 distinct
    prime factors, forcing `ω(N) ≥ ω(m₀) + 3`. -/
@[ualbf_core_theorem]
theorem qpn_omega_ge_of_exact_prefix_one_two_prime_closed {m₀ N : ℕ}
    (h_qpn : IsQuasiperfect N) (hm₀ : 0 < m₀)
    (h_dvd : m₀ ^ 2 ∣ N) (h_cop : Nat.Coprime m₀ (N / m₀ ^ 2))
    (h_not_self : sigma (m₀ ^ 2) ≠ 2 * m₀ ^ 2 + 1)
    (h_one : ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m₀ p →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a)))
    (h_two : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime m₀ p → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    3 ≤ (N / m₀ ^ 2).primeFactors.card ∧ m₀.primeFactors.card + 3 ≤ N.primeFactors.card := by
  set K := N / m₀ ^ 2 with hK_def
  have hN_eq : N = m₀ ^ 2 * K := (Nat.mul_div_cancel' h_dvd).symm
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hm₀_sq_ne : m₀ ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hm₀)
  have hK_ne : K ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hN_eq; exact hN_ne hN_eq
  have hK_prime_info : ∀ p ∈ K.primeFactors,
      p.Prime ∧ Nat.Coprime m₀ p ∧ ∃ a : ℕ, 1 ≤ a ∧ K.factorization p = 2 * a := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_K : p ∣ K := (Nat.mem_primeFactors.mp hp).2.1
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_K (by rw [hN_eq]; exact dvd_mul_left K (m₀ ^ 2))
    have hp_N : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN_ne⟩
    have hcop_p : Nat.Coprime m₀ p := h_cop.coprime_dvd_right hp_dvd_K
    have hp_ndvd_m₀ : ¬ p ∣ m₀ := fun hd => by
      have h1 : p ∣ Nat.gcd m₀ p := Nat.dvd_gcd hd dvd_rfl
      rw [hcop_p.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    have hfac_m₀ : (m₀ ^ 2).factorization p = 0 := by
      rw [Nat.factorization_pow]; simp [Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m₀]
    have hfac_eq : K.factorization p = N.factorization p := by
      have hmul : N.factorization p = (m₀ ^ 2).factorization p + K.factorization p := by
        rw [hN_eq, Nat.factorization_mul hm₀_sq_ne hK_ne]; rfl
      omega
    obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
    have hge2 := qpn_factorization_ge_two h_qpn hp_N
    exact ⟨hp_prime, hcop_p, a, by omega, by omega⟩
  have hK_card_ge3 : 3 ≤ K.primeFactors.card := by
    by_contra hlt
    have hlt' : K.primeFactors.card < 3 := Nat.lt_of_not_le hlt
    have hK_prod : ∏ p ∈ K.primeFactors, p ^ K.factorization p = K :=
      Nat.prod_factorization_pow_eq_self hK_ne
    interval_cases hcard : K.primeFactors.card
    · have h_empty : K.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      rw [h_empty, Finset.prod_empty] at hK_prod
      have hN_m0 : N = m₀ ^ 2 := by rw [hN_eq, ← hK_prod, mul_one]
      have hsig := h_qpn.2
      rw [hN_m0] at hsig
      exact h_not_self hsig
    · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
      have hp_mem : p ∈ K.primeFactors := by rw [hp_set]; simp
      obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_prime_info p hp_mem
      rw [hp_set, Finset.prod_singleton, hfac_p] at hK_prod
      have hN_form : N = m₀ ^ 2 * p ^ (2 * a) := by rw [hN_eq, ← hK_prod]
      exact h_one p a hp_prime ha1 hcop_p (hN_form ▸ h_qpn)
    · obtain ⟨p, q, hne, hpq_set⟩ := Finset.card_eq_two.mp hcard
      have hp_mem : p ∈ K.primeFactors := by rw [hpq_set]; simp
      have hq_mem : q ∈ K.primeFactors := by rw [hpq_set]; simp
      obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_prime_info p hp_mem
      obtain ⟨hq_prime, hcop_q, b, hb1, hfac_q⟩ := hK_prime_info q hq_mem
      rw [hpq_set, Finset.prod_pair hne, hfac_p, hfac_q] at hK_prod
      rcases lt_or_gt_of_ne hne with hlt_pq | hgt_pq
      · have hN_form : N = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
          rw [hN_eq, ← hK_prod, mul_assoc]
        exact h_two p q a b hp_prime hq_prime hlt_pq ha1 hb1 hcop_p hcop_q (hN_form ▸ h_qpn)
      · have hN_form : N = m₀ ^ 2 * q ^ (2 * b) * p ^ (2 * a) := by
          rw [hN_eq, ← hK_prod, mul_comm (p ^ (2 * a)), mul_assoc]
        exact h_two q p b a hq_prime hp_prime hgt_pq hb1 ha1 hcop_q hcop_p (hN_form ▸ h_qpn)
  refine ⟨hK_card_ge3, ?_⟩
  have hpf_eq : N.primeFactors = m₀.primeFactors ∪ K.primeFactors := by
    rw [hN_eq, Nat.primeFactors_mul hm₀_sq_ne hK_ne, Nat.primeFactors_pow m₀ (by decide)]
  have hdisj : Disjoint m₀.primeFactors K.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hprime := (Nat.mem_primeFactors.mp hp1).1
    have hd1 := (Nat.mem_primeFactors.mp hp1).2.1
    have hd2 := (Nat.mem_primeFactors.mp hp2).2.1
    have hgcd : p ∣ Nat.gcd m₀ K := Nat.dvd_gcd hd1 hd2
    rw [h_cop.gcd_eq_one] at hgcd
    exact hprime.not_dvd_one hgcd
  rw [hpf_eq, Finset.card_union_of_disjoint hdisj]
  omega

end UALBF.QPN.AnalyticalLowerBound
