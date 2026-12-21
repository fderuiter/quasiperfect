import NumberTheory.QuadraticObstruction
import Quasiperfect.Valuation
import Mathlib.Tactic

/-!
# Periodic Valuation Congruences up to Odd-Prime Order `d ≤ 13`

Extends the periodic valuation congruences in `UALBF.QPN.Valuation` (`val_3_mod_12`
and `val_5_mod_120`) to all odd-prime orders `d ≤ 13` across primes
`p ∈ {3, 5, 7, 11, 13, 19}`, proves the relational `33 ∣ N` periodic upgrade
(`v_3(N) ≥ 12`, mod `4620`, and `3^12 * 11^16 ∣ N`), and establishes exact
algebraic CRT surviving-class cardinalities confirming the combined
`407686348800 / 11044066044011` (`≈ 27.090×`) exponent reduction.
-/

namespace UALBF.QPN.PeriodicValuation

open UALBF
open NumberTheory.QuadraticObstruction
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-! ### Part 1: Algebraic CRT Surviving-Class Cardinality Helpers -/

/-- Two-factor CRT product cardinality on `Finset.range (a * b)` for coprime `a, b > 0`. -/
@[ualbf_core_theorem]
theorem card_crt_prod_survival {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((Finset.range (a * b)).filter (fun r => P (r % a) ∧ Q (r % b))).card =
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  have h := card_crt_disjoint_union_survival ha hb hcop P (fun _ => False) Q (fun _ => False)
    (by intro _ _ h; exact h.2)
  simpa using h

/-- For `d ≥ 1`, exactly `d - 1` residues `r ∈ Finset.range d` satisfy `(r + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem card_range_filter_succ_mod_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.range d).filter (fun r => (r + 1) % d ≠ 0)).card = d - 1 := by
  have hset : (Finset.range d).filter (fun r => (r + 1) % d ≠ 0) = (Finset.range d).erase (d - 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hne⟩
      refine ⟨?_, hr⟩
      intro heq
      apply hne
      rw [heq, Nat.sub_add_cancel hd, Nat.mod_self]
    · rintro ⟨hne, hr⟩
      refine ⟨hr, ?_⟩
      have hlt : r + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]

private lemma succ_mod_mod_eq {r m d : ℕ} (hd : d ∣ m) :
    ((r % m) + 1) % d = (r + 1) % d := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd r hd, ← Nat.add_mod]

/-- Lifting a CRT survival predicate by one new coprime odd-prime order constraint `(r + 1) % d ≠ 0`. -/
theorem card_crt_lift_succ_ne_zero {m d : ℕ} (hm : 0 < m) (hd : 1 ≤ d)
    (hcop : Nat.Coprime m d)
    (P : ℕ → Prop) [DecidablePred P]
    (hPmod : ∀ r, P (r % m) ↔ P r) :
    ((Finset.range (m * d)).filter (fun r => P r ∧ (r + 1) % d ≠ 0)).card =
      ((Finset.range m).filter P).card * (d - 1) := by
  have hfilt :
      (Finset.range (m * d)).filter (fun r => P r ∧ (r + 1) % d ≠ 0) =
      (Finset.range (m * d)).filter (fun r => P (r % m) ∧ ((r % d) + 1) % d ≠ 0) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, hPmod r, succ_mod_mod_eq (dvd_refl d)]
  rw [hfilt, card_crt_prod_survival hm (by omega) hcop P (fun x => (x + 1) % d ≠ 0),
    card_range_filter_succ_mod_ne_zero hd]

/-! ### Part 2: Periodic Valuation Congruences for `p ∈ {3, 5, 7, 11, 13, 19}` (`d ≤ 13`) -/

/-- Periodic congruence rule for `p = 3` modulo `924 = 4 * 3 * 7 * 11`:
    combines `4 ∣ v_3(N)` with witnesses `q = 13` (`d = 3`), `q = 1093` (`d = 7`),
    and `q = 23` (`d = 11`). -/
@[ualbf_core_theorem]
theorem val_3_mod_924 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 % 4 = 0 ∧
      (N.factorization 3 + 1) % 3 ≠ 0 ∧
      (N.factorization 3 + 1) % 7 ≠ 0 ∧
      (N.factorization 3 + 1) % 11 ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn h_3 (by decide), ?_, ?_, ?_⟩
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_3
      (q := 13) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_3
      (q := 1093) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_3
      (q := 23) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `val_3_mod_924`: `120` of `924` classes
    (`60 / 77` relative to `val_3_mod_12`). -/
@[ualbf_core_theorem]
theorem val_3_mod_924_survival_card :
    ((Finset.range 924).filter (fun r =>
      r % 4 = 0 ∧ (r + 1) % 3 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0)).card = 120 := by
  have h1 : ((Finset.range (4 * 3)).filter (fun r => r % 4 = 0 ∧ (r + 1) % 3 ≠ 0)).card = 2 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide) (fun r => r % 4 = 0)
      (fun r => by dsimp only; rw [Nat.mod_mod])]
    decide
  have h2 : ((Finset.range (12 * 7)).filter
      (fun r => (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 7 ≠ 0)).card = 12 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 4 = 0 ∧ (r + 1) % 3 ≠ 0)
      (fun r => by dsimp only; rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide)])]
    rw [show (12 : ℕ) = 4 * 3 by norm_num, h1]
  have h3 : ((Finset.range (84 * 11)).filter
      (fun r => ((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 7 ≠ 0) ∧ (r + 1) % 11 ≠ 0)).card = 120 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 7 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide)])]
    rw [show (84 : ℕ) = 12 * 7 by norm_num, h2]
  have hfilt :
      (Finset.range 924).filter (fun r =>
        r % 4 = 0 ∧ (r + 1) % 3 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0) =
      (Finset.range (84 * 11)).filter (fun r =>
        ((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 7 ≠ 0) ∧ (r + 1) % 11 ≠ 0) := by
    rw [show (924 : ℕ) = 84 * 11 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  rw [hfilt, h3]

/-- Periodic congruence rule for `p = 5` modulo `17160 = 8 * 3 * 5 * 11 * 13`:
    combines `v_5(N) % 8 ∈ {0, 6}` with witnesses `q = 31` (`d = 3`), `q = 71` (`d = 5`),
    `q = 12207031` (`d = 11`), and `q = 305175781` (`d = 13`). -/
@[ualbf_core_theorem]
theorem val_5_mod_17160 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    (N.factorization 5 % 8 = 0 ∨ N.factorization 5 % 8 = 6) ∧
      (N.factorization 5 + 1) % 3 ≠ 0 ∧
      (N.factorization 5 + 1) % 5 ≠ 0 ∧
      (N.factorization 5 + 1) % 11 ≠ 0 ∧
      (N.factorization 5 + 1) % 13 ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn h_5 (by decide), ?_, ?_, ?_, ?_⟩
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_5
      (q := 31) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_5
      (q := 71) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_5
      (q := 12207031) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_5
      (q := 305175781) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `val_5_mod_17160` and `val_13_mod_17160`:
    `1920` of `17160` classes. -/
@[ualbf_core_theorem]
theorem val_mod8_5_mod_17160_survival_card :
    ((Finset.range 17160).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 1920 := by
  have h1 : ((Finset.range (8 * 3)).filter
      (fun r => (r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0)).card = 4 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 8 = 0 ∨ r % 8 = 6) (fun r => by dsimp only; rw [Nat.mod_mod])]
    decide
  have h2 : ((Finset.range (24 * 5)).filter
      (fun r => ((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0)).card = 16 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => (r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0)
      (fun r => by dsimp only; rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide)])]
    rw [show (24 : ℕ) = 8 * 3 by norm_num, h1]
  have h3 : ((Finset.range (120 * 11)).filter
      (fun r => (((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
        (r + 1) % 11 ≠ 0)).card = 160 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => ((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide)])]
    rw [show (120 : ℕ) = 24 * 5 by norm_num, h2]
  have h4 : ((Finset.range (1320 * 13)).filter
      (fun r => ((((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
        (r + 1) % 11 ≠ 0) ∧ (r + 1) % 13 ≠ 0)).card = 1920 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => (((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
        (r + 1) % 11 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide), succ_mod_mod_eq (by decide)])]
    rw [show (1320 : ℕ) = 120 * 11 by norm_num, h3]
  have hfilt :
      (Finset.range 17160).filter (fun r =>
        (r % 8 = 0 ∨ r % 8 = 6) ∧
          (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0) =
      (Finset.range (1320 * 13)).filter (fun r =>
        ((((r % 8 = 0 ∨ r % 8 = 6) ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
          (r + 1) % 11 ≠ 0) ∧ (r + 1) % 13 ≠ 0) := by
    rw [show (17160 : ℕ) = 1320 * 13 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  rw [hfilt, h4]

/-- Exact surviving-class cardinality for `val_5_mod_17160`: `1920` of `17160` classes
    (`120 / 143` relative to `val_5_mod_120`). -/
@[ualbf_core_theorem]
theorem val_5_mod_17160_survival_card :
    ((Finset.range 17160).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 1920 :=
  val_mod8_5_mod_17160_survival_card

/-- Periodic congruence rule for `p = 7` modulo `14 = 2 * 7`:
    combines `2 ∣ v_7(N)` with witness `q = 29` (`d = 7`). -/
@[ualbf_core_theorem]
theorem val_7_mod_14 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_7 : 7 ∈ N.primeFactors) :
    N.factorization 7 % 2 = 0 ∧ (N.factorization 7 + 1) % 7 ≠ 0 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  refine ⟨by omega, ?_⟩
  exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_7
    (q := 29) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `val_7_mod_14`: `6` of `14` classes
    (`6 / 7` relative to evenness). -/
@[ualbf_core_theorem]
theorem val_7_mod_14_survival_card :
    ((Finset.range 14).filter (fun r => r % 2 = 0 ∧ (r + 1) % 7 ≠ 0)).card = 6 := by
  rw [show (14 : ℕ) = 2 * 7 by decide,
    card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 2 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])]
  decide

/-- Periodic congruence rule for `p = 11` modulo `60060 = 4 * 3 * 5 * 7 * 11 * 13`:
    combines `4 ∣ v_11(N)` with witnesses `q = 7` (`d = 3`), `q = 5 ∣ 11 - 1` (`d = 5`),
    `q = 45319` (`d = 7`), `q = 15797` (`d = 11`), and `q = 1093` (`d = 13`). -/
@[ualbf_core_theorem]
theorem val_11_mod_60060 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 % 4 = 0 ∧
      (N.factorization 11 + 1) % 3 ≠ 0 ∧
      (N.factorization 11 + 1) % 5 ≠ 0 ∧
      (N.factorization 11 + 1) % 7 ≠ 0 ∧
      (N.factorization 11 + 1) % 11 ≠ 0 ∧
      (N.factorization 11 + 1) % 13 ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn h_11 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_11
      (q := 7) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn h_11
      (q := 5) (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_11
      (q := 45319) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_11
      (q := 15797) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_11
      (q := 1093) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `4 ∣ r` with `d ∈ {3, 5, 7, 11}` excluded modulo `4620`:
    `480` of `4620` classes. -/
@[ualbf_core_theorem]
theorem val_3_mod_4620_survival_card :
    ((Finset.range 4620).filter (fun r =>
      r % 4 = 0 ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0)).card = 480 := by
  have h1 : ((Finset.range (4 * 3)).filter
      (fun r => r % 4 = 0 ∧ (r + 1) % 3 ≠ 0)).card = 2 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 4 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])]
    decide
  have h2 : ((Finset.range (12 * 5)).filter
      (fun r => (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0)).card = 8 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 4 = 0 ∧ (r + 1) % 3 ≠ 0)
      (fun r => by dsimp only; rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide)])]
    rw [show (12 : ℕ) = 4 * 3 by norm_num, h1]
  have h3 : ((Finset.range (60 * 7)).filter
      (fun r => ((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
        (r + 1) % 7 ≠ 0)).card = 48 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide)])]
    rw [show (60 : ℕ) = 12 * 5 by norm_num, h2]
  have h4 : ((Finset.range (420 * 11)).filter
      (fun r => (((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
        (r + 1) % 7 ≠ 0) ∧ (r + 1) % 11 ≠ 0)).card = 480 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => ((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧ (r + 1) % 7 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide), succ_mod_mod_eq (by decide)])]
    rw [show (420 : ℕ) = 60 * 7 by norm_num, h3]
  have hfilt :
      (Finset.range 4620).filter (fun r =>
        r % 4 = 0 ∧
          (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0) =
      (Finset.range (420 * 11)).filter (fun r =>
        (((r % 4 = 0 ∧ (r + 1) % 3 ≠ 0) ∧ (r + 1) % 5 ≠ 0) ∧
          (r + 1) % 7 ≠ 0) ∧ (r + 1) % 11 ≠ 0) := by
    rw [show (4620 : ℕ) = 420 * 11 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  rw [hfilt, h4]

/-- Exact surviving-class cardinality for `val_11_mod_60060` and `val_19_mod_60060`:
    `5760` of `60060` classes (`384 / 1001` relative to `4 ∣ v_p(N)`). -/
@[ualbf_core_theorem]
theorem val_mod8_3_mod_60060_survival_card :
    ((Finset.range 60060).filter (fun r =>
      r % 4 = 0 ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧
        (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 5760 := by
  have h5 : ((Finset.range (4620 * 13)).filter
      (fun r => (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧
        (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0) ∧ (r + 1) % 13 ≠ 0)).card = 5760 := by
    rw [card_crt_lift_succ_ne_zero (by decide) (by decide) (by decide)
      (fun r => r % 4 = 0 ∧ (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧
        (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0)
      (fun r => by
        dsimp only
        rw [Nat.mod_mod_of_dvd r (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide), succ_mod_mod_eq (by decide),
          succ_mod_mod_eq (by decide)])]
    rw [val_3_mod_4620_survival_card]
  have hfilt :
      (Finset.range 60060).filter (fun r =>
        r % 4 = 0 ∧
          (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧
          (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0) =
      (Finset.range (4620 * 13)).filter (fun r =>
        (r % 4 = 0 ∧ (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧
          (r + 1) % 7 ≠ 0 ∧ (r + 1) % 11 ≠ 0) ∧ (r + 1) % 13 ≠ 0) := by
    rw [show (60060 : ℕ) = 4620 * 13 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  rw [hfilt, h5]

/-- Exact surviving-class cardinality for `val_11_mod_60060`: `5760` of `60060` classes. -/
@[ualbf_core_theorem]
theorem val_11_mod_60060_survival_card :
    ((Finset.range 60060).filter (fun r =>
      r % 4 = 0 ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧
        (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 5760 :=
  val_mod8_3_mod_60060_survival_card

/-- Periodic congruence rule for `p = 13` modulo `17160 = 8 * 3 * 5 * 11 * 13`:
    combines `v_13(N) % 8 ∈ {0, 6}` with witnesses `q = 61` (`d = 3`), `q = 30941` (`d = 5`),
    `q = 23` (`d = 11`), and `q = 53` (`d = 13`). -/
@[ualbf_core_theorem]
theorem val_13_mod_17160 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_13 : 13 ∈ N.primeFactors) :
    (N.factorization 13 % 8 = 0 ∨ N.factorization 13 % 8 = 6) ∧
      (N.factorization 13 + 1) % 3 ≠ 0 ∧
      (N.factorization 13 + 1) % 5 ≠ 0 ∧
      (N.factorization 13 + 1) % 11 ≠ 0 ∧
      (N.factorization 13 + 1) % 13 ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn h_13 (by decide), ?_, ?_, ?_, ?_⟩
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_13
      (q := 61) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_13
      (q := 30941) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_13
      (q := 23) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_13
      (q := 53) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `val_13_mod_17160`: `1920` of `17160` classes
    (`64 / 143` relative to `v_13(N) % 8 ∈ {0, 6}`). -/
@[ualbf_core_theorem]
theorem val_13_mod_17160_survival_card :
    ((Finset.range 17160).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 1920 :=
  val_mod8_5_mod_17160_survival_card

/-- Periodic congruence rule for `p = 19` modulo `60060 = 4 * 3 * 5 * 7 * 11 * 13`:
    combines `4 ∣ v_19(N)` with witnesses `q = 127` (`d = 3`), `q = 151` (`d = 5`),
    `q = 701` (`d = 7`), `q = 62060021` (`d = 11`), and `q = 599` (`d = 13`). -/
@[ualbf_core_theorem]
theorem val_19_mod_60060 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 % 4 = 0 ∧
      (N.factorization 19 + 1) % 3 ≠ 0 ∧
      (N.factorization 19 + 1) % 5 ≠ 0 ∧
      (N.factorization 19 + 1) % 7 ≠ 0 ∧
      (N.factorization 19 + 1) % 11 ≠ 0 ∧
      (N.factorization 19 + 1) % 13 ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn h_19 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_19
      (q := 127) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_19
      (q := 151) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_19
      (q := 701) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_19
      (q := 62060021) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
  · exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn h_19
      (q := 599) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)

/-- Exact surviving-class cardinality for `val_19_mod_60060`: `5760` of `60060` classes. -/
@[ualbf_core_theorem]
theorem val_19_mod_60060_survival_card :
    ((Finset.range 60060).filter (fun r =>
      r % 4 = 0 ∧
        (r + 1) % 3 ≠ 0 ∧ (r + 1) % 5 ≠ 0 ∧ (r + 1) % 7 ≠ 0 ∧
        (r + 1) % 11 ≠ 0 ∧ (r + 1) % 13 ≠ 0)).card = 5760 :=
  val_mod8_3_mod_60060_survival_card

/-- Combined relative exponent-survival factor across `p ∈ {3, 5, 7, 11, 13, 19}`:
    exact rational product `407686348800 / 11044066044011` (`≈ 27.090×` reduction). -/
@[ualbf_core_theorem]
theorem periodic_valuation_combined_reduction :
    ((120 : ℚ) / 924 / (2 / 12)) *
      ((1920 : ℚ) / 17160 / (16 / 120)) *
      ((6 : ℚ) / 14 / (1 / 2)) *
      ((5760 : ℚ) / 60060 / (1 / 4)) *
      ((1920 : ℚ) / 17160 / (2 / 8)) *
      ((5760 : ℚ) / 60060 / (1 / 4)) =
      407686348800 / 11044066044011 ∧
    (27089 : ℚ) / 1000 < (11044066044011 : ℚ) / 407686348800 := by
  constructor <;> norm_num

/-! ### Part 3: Relational `33 ∣ N` Periodic Upgrade (`v_3(N) ≥ 12`, mod `4620`) -/

/-- Relational periodic congruence for `p = 3` when `33 ∣ N`:
    combines `val_3_mod_924` (`d ∈ {3, 7, 11}`) with `orderOf (3 : ZMod 11) ∣ 5`
    via `q = 11 ∣ N`, ruling out `d ∈ {3, 5, 7, 11}` modulo `4620`. -/
@[ualbf_core_theorem]
theorem val_3_mod_4620_of_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N) :
    N.factorization 3 % 4 = 0 ∧
      (N.factorization 3 + 1) % 3 ≠ 0 ∧
      (N.factorization 3 + 1) % 5 ≠ 0 ∧
      (N.factorization 3 + 1) % 7 ≠ 0 ∧
      (N.factorization 3 + 1) % 11 ≠ 0 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h11 : 11 ∣ N := dvd_trans (by decide : 11 ∣ 33) h33
  have h3_pf : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h_qpn.1.ne'⟩
  have ⟨h4, h3_ne, h7_ne, h11_ne⟩ := val_3_mod_924 h_qpn h3_pf
  have h5_ne : (N.factorization 3 + 1) % 5 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one h_qpn h3_pf
      (q := 11) (by norm_num) h11 (by decide) (by decide) (by norm_num)
  exact ⟨h4, h3_ne, h5_ne, h7_ne, h11_ne⟩

/-- Relational valuation upgrade for `33 ∣ N`: `v_3(N) ≥ 12`.
    Combines `val_3_ge_4`, `val_3_mod_12` (`v_3(N) % 12 ∈ {0, 4}`), and
    `(v_3(N) + 1) % 5 ≠ 0` from `val_3_mod_4620_of_div_33` (which rules out `v_3(N) = 4`). -/
@[ualbf_core_theorem]
theorem val_3_ge_12_of_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N) :
    12 ≤ N.factorization 3 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h3_pf : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h_qpn.1.ne'⟩
  have ⟨_, _, h5_ne, _, _⟩ := val_3_mod_4620_of_div_33 h_qpn h33
  have hne4 : N.factorization 3 ≠ 4 := by omega
  exact val_3_ne_4_imp_ge_12 h_qpn h3_pf hne4

/-- Unconditional divisibility floor when `33 ∣ N`: `3 ^ 12 * 11 ^ 16 ∣ N`. -/
@[ualbf_core_theorem]
theorem qpn_3_pow_12_mul_11_pow_16_dvd_of_33_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N) :
    3 ^ 12 * 11 ^ 16 ∣ N := by
  have h11 : 11 ∣ N := dvd_trans (by decide : 11 ∣ 33) h33
  have h11_pf : 11 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h11, h_qpn.1.ne'⟩
  have h3_pow : 3 ^ 12 ∣ N :=
    (Nat.prime_three.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (val_3_ge_12_of_div_33 h_qpn h33)
  have h11_pow : 11 ^ 16 ∣ N :=
    ((by norm_num : Nat.Prime 11).pow_dvd_iff_le_factorization h_qpn.1.ne').mpr
      (val_11_ge_16 h_qpn h11_pf)
  have hcop : Nat.Coprime (3 ^ 12) (11 ^ 16) :=
    (by decide : Nat.Coprime 3 11).pow 12 16
  exact hcop.mul_dvd_of_dvd_of_dvd h3_pow h11_pow

end UALBF.QPN.PeriodicValuation
