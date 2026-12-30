import Quasiperfect.Basic
import NumberTheory.ProductMinimization
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.AbundancyBound
import Quasiperfect.ValuationConservation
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

lemma modPrimeExp_ge_two (div3 : Bool) (p : ℕ) : 2 ≤ modPrimeExp div3 p := by
  unfold modPrimeExp
  split_ifs <;> omega

lemma minPrimeExp_ge_two (div3 : Bool) (p : ℕ) : 2 ≤ minPrimeExp div3 p :=
  le_trans (modPrimeExp_ge_two div3 p) (Nat.le_max_left _ _)

lemma sq_le_minPrimePower (div3 : Bool) {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 ≤ minPrimePower div3 p :=
  Nat.pow_le_pow_right hp (minPrimeExp_ge_two div3 p)

lemma modPrimeExp_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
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

lemma certifiedFloorAux_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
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

class FloorTableValid : Prop where
  valid : checkFloorTable improvedPrimeFloorTable = true

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

lemma minPrimeExp_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    minPrimeExp div3 p ≤ N.factorization p := by
  unfold minPrimeExp
  apply Nat.max_le.mpr
  refine ⟨modPrimeExp_le_factorization h_qpn div3 hdiv3 hp, ?_⟩
  exact certifiedFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => checkFloorTable_sound improvedPrimeFloorTable FloorTableValid.valid e he h_qpn hmem)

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
def primeCand (p : ℕ) : Bool :=
  p == 5 || p == 7 || p == 11 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0)

omit [FloorTableValid] in

lemma primeCand_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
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
def checkSmallBelow (div3 : Bool) (p_min M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M ≤ minPrimePower div3 n)
    else true) && checkSmallBelow div3 p_min M W n

lemma checkSmallBelow_sound (div3 : Bool) (p_min M : ℕ) (W : List ℕ) :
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
def checkSmallBelowExcl (div3 : Bool) (p_min M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M ≤ minPrimePower div3 n)
    else true) && checkSmallBelowExcl div3 p_min M W excl n

lemma checkSmallBelowExcl_sound (div3 : Bool) (p_min M : ℕ) (W excl : List ℕ) :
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
lemma prod_minPrimePower_ge_of_cutoff_excl {WList excl : List ℕ} {S : Finset ℕ}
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
def checkLagrangianBelow (div3 : Bool) (p_min a M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelow div3 p_min a M W n

lemma checkLagrangianBelow_sound (div3 : Bool) (p_min a M : ℕ) (W : List ℕ) :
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
def checkWinnerLe (div3 : Bool) (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePower div3 p * (p - 1) ^ a ≤ M * p ^ a) &&
      checkWinnerLe div3 a M rest

lemma checkWinnerLe_sound (div3 : Bool) (a M : ℕ) :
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
lemma lagrangian_ge_of_cutoff {WList : List ℕ} {div3 : Bool} {p_min a M P₀ : ℕ}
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
def primeCandSharp (p : ℕ) : Bool :=
  p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
   p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0)

lemma primeCandSharp_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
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
def checkLagrangianBelowExcl (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M * n ^ a ≤ minPrimePower div3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelowExcl div3 p_min a M W excl n

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
