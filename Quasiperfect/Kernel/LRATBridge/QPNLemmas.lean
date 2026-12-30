import NumberTheory.Attributes
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.ValuationObstruction
import Quasiperfect.ValuationConservation
import Quasiperfect.Kernel.LRATBridge.Soundness
import Mathlib.Tactic.Ring

/-!
# QPN Atom Semantics & Domain Clause Soundness Lemmas

Defines `QPNAtom.holds`, `qpnVal`, `ClauseHolds`, and proves pure-kernel domain
soundness lemmas covering all five `QPNAtom` variants (`primeDiv`, `exactVal`,
`valGe`, `sigmaMod`, `nMod`) as well as the arithmetic checkers `isPrimeBool` and
`geomSumMod`.
-/

namespace UALBF.Certificate.LRATBridge

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationObstruction
open UALBF.QPN.ValuationConservation

/-! ### Part 1: QPN Semantic Bridge -/

/-- Mathematical semantics of a `QPNAtom` for a candidate natural number `N`. -/
def QPNAtom.holds (N : ℕ) : QPNAtom → Prop
  | .primeDiv p => p ∣ N
  | .exactVal p e => ExactValuation p (2 * e) N
  | .valGe p k => k ≤ N.factorization p
  | .sigmaMod m r => sigma N % m = r
  | .nMod m r => N % m = r

/-- Classical truth assignment induced by `N` on an atom table `atoms`. -/
noncomputable def qpnVal (N : ℕ) (atoms : List QPNAtom) (v : Nat) : Bool :=
  match atoms[v]? with
  | some a => @decide (a.holds N) (Classical.propDecidable _)
  | none => false

lemma qpnVal_eq_true_iff (N : ℕ) (atoms : List QPNAtom) {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) :
    qpnVal N atoms v = true ↔ a.holds N := by
  unfold qpnVal
  rw [hv]
  simp

lemma qpnVal_eq_false_iff (N : ℕ) (atoms : List QPNAtom) {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) :
    qpnVal N atoms v = false ↔ ¬ a.holds N := by
  unfold qpnVal
  rw [hv]
  simp

/-- A clause is semantically valid for `N` under `atoms` iff it evaluates to `true`. -/
def ClauseHolds (N : ℕ) (atoms : List QPNAtom) (c : Clause) : Prop :=
  Clause.eval (qpnVal N atoms) c = true

lemma cnf_eval_true_of_forall {db : CNF} {val : Nat → Bool}
    (h : ∀ entry ∈ db, Clause.eval val entry.2 = true) :
    CNF.eval val db = true := by
  induction db with
  | nil => rfl
  | cons entry rest ih =>
    unfold CNF.eval
    simp only [Bool.and_eq_true]
    exact ⟨h entry (List.mem_cons_self ..),
      ih (fun e he => h e (List.mem_cons_of_mem entry he))⟩

/-- **QPN LRAT Refutation Bridge Soundness**:
    Given an atom table `atoms`, a CNF database `db` whose every clause is implied by
    `IsQuasiperfect N`, and an LRAT refutation `proof` passing `checkLRAT db proof = true`,
    conclude `¬ IsQuasiperfect N`. -/
@[ualbf_core_theorem]
theorem lrat_qpn_refutation_sound {N : ℕ} (atoms : List QPNAtom) (db : CNF) (proof : LRATProof)
    (hcheck : checkLRAT db proof = true)
    (hsound : IsQuasiperfect N → ∀ entry ∈ db, ClauseHolds N atoms entry.2) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have hdb_true : CNF.eval (qpnVal N atoms) db = true :=
    cnf_eval_true_of_forall (hsound h_qpn)
  have hdb_false := checkLRAT_sound hcheck (qpnVal N atoms)
  rw [hdb_true] at hdb_false
  simp at hdb_false

/-! ### Part 2: Clause Construction Helpers -/

lemma forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

lemma forall_mem_cons_of {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ha
  · exact has x hmem

/-- Helper: positive unit clause `[⟨v, true⟩]` holds whenever `a.holds N`. -/
lemma unit_pos_clause_holds {N : ℕ} {atoms : List QPNAtom} {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) (ha : a.holds N) :
    ClauseHolds N atoms [⟨v, true⟩] := by
  unfold ClauseHolds Clause.eval Lit.eval
  simp [(qpnVal_eq_true_iff N atoms hv).mpr ha]

/-- Helper: negative unit clause `[⟨v, false⟩]` holds whenever `¬ a.holds N`. -/
lemma unit_neg_clause_holds {N : ℕ} {atoms : List QPNAtom} {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) (ha : ¬ a.holds N) :
    ClauseHolds N atoms [⟨v, false⟩] := by
  unfold ClauseHolds Clause.eval Lit.eval
  simp [(qpnVal_eq_false_iff N atoms hv).mpr ha]

/-- Helper: binary implication clause `[⟨v1, false⟩, ⟨v2, true⟩]` holds whenever
    `a1.holds N → a2.holds N`. -/
lemma impl_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 : Nat} {a1 a2 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2)
    (himp : a1.holds N → a2.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, true⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv2).mpr (himp h1)]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- Helper: binary mutual-exclusion clause `[⟨v1, false⟩, ⟨v2, false⟩]` holds whenever
    `a1.holds N → ¬ a2.holds N`. -/
lemma mutex_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 : Nat} {a1 a2 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2)
    (hmutex : a1.holds N → ¬ a2.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, false⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv2).mpr (hmutex h1)]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- Helper: 3-literal implication `[⟨v1, false⟩, ⟨v2, false⟩, ⟨v3, true⟩]`. -/
lemma impl2_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 v3 : Nat} {a1 a2 a3 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2) (hv3 : atoms[v3]? = some a3)
    (himp : a1.holds N → a2.holds N → a3.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, false⟩, ⟨v3, true⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · by_cases h2 : a2.holds N
    · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv3).mpr (himp h1 h2)]
    · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- Helper: 3-literal mutual exclusion `[⟨v1, false⟩, ⟨v2, false⟩, ⟨v3, false⟩]`. -/
lemma mutex3_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 v3 : Nat} {a1 a2 a3 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2) (hv3 : atoms[v3]? = some a3)
    (hmutex : a1.holds N → a2.holds N → ¬ a3.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, false⟩, ⟨v3, false⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · by_cases h2 : a2.holds N
    · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv3).mpr (hmutex h1 h2)]
    · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- Helper: 3-literal positive disjunction clause `[⟨v1, true⟩, ⟨v2, true⟩, ⟨v3, true⟩]`. -/
lemma disj3_pos_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 v3 : Nat} {a1 a2 a3 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2) (hv3 : atoms[v3]? = some a3)
    (hdisj : a1.holds N ∨ a2.holds N ∨ a3.holds N) :
    ClauseHolds N atoms [⟨v1, true⟩, ⟨v2, true⟩, ⟨v3, true⟩] := by
  unfold ClauseHolds
  rcases hdisj with h1 | h2 | h3
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv1).mpr h1]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv3).mpr h3]

/-! ### Part 3: Pure-Kernel Arithmetic Checker Soundness (`isPrimeBool`, `geomSumMod`) -/

private lemma hasDivisorFrom_false_sound {p d fuel : Nat}
    (h : hasDivisorFrom p d fuel = false) (hd : 2 ≤ d) (hfuel : p ≤ d + fuel) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hk2
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  | succ f ih =>
    intro k hdk hk2 hkp
    unfold hasDivisorFrom at h
    by_cases hgt : d * d > p
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdiv : (p % d == 0) = true
      · simp [hdiv] at h
      · simp only [hdiv] at h
        have hkne : k ≠ d := by
          rintro rfl
          have hmod : p % k = 0 := Nat.mod_eq_zero_of_dvd hkp
          exact hdiv (by simp [hmod])
        exact ih h (by omega) (by omega) k (by omega) hk2 hkp

lemma isPrimeBool_sound {p : Nat} (hp : isPrimeBool p = true) : p.Prime := by
  unfold isPrimeBool at hp
  by_cases hlt : p < 2
  · simp [hlt] at hp
  · simp only [hlt, ↓reduceIte, Bool.not_eq_true'] at hp
    have hp2 : 2 ≤ p := by omega
    have hnodiv := hasDivisorFrom_false_sound hp (by decide) (by omega)
    rw [Nat.prime_def]
    refine ⟨hp2, ?_⟩
    intro m hmp
    by_contra hne
    have hm1 : m ≠ 1 := fun h => hne (Or.inl h)
    have hmp' : m ≠ p := fun h => hne (Or.inr h)
    rcases hmp with ⟨q, hq⟩
    have hm_ge2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp at hq; omega
      · omega
    have hq_ge2 : 2 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simp at hq; omega
      · by_contra hqlt
        have hq1 : q = 1 := by omega
        subst hq1; simp at hq; exact hmp' hq.symm
    by_cases hmq : m ≤ q
    · have hm2 : m * m ≤ p := by rw [hq]; exact Nat.mul_le_mul_left m hmq
      exact hnodiv m hm_ge2 hm2 ⟨q, hq⟩
    · have hq2 : q * q ≤ p := by rw [hq]; exact Nat.mul_le_mul_right q (by omega)
      exact hnodiv q hq_ge2 hq2 ⟨m, by rw [hq, mul_comm]⟩

lemma geomSumMod_eq (p n m : Nat) :
    geomSumMod p n m = (∑ i ∈ Finset.range (n + 1), p ^ i) % m := by
  induction n with
  | zero => simp [geomSumMod]
  | succ k ih =>
    unfold geomSumMod
    rw [ih]
    have hsum :
        (∑ i ∈ Finset.range (k + 2), p ^ i) =
          (∑ i ∈ Finset.range (k + 1), p ^ i) * p + 1 := by
      have hshift :
          ∑ i ∈ Finset.range (k + 2), p ^ i =
            p ^ 0 + ∑ i ∈ Finset.range (k + 1), p ^ (i + 1) := by
        rw [Finset.sum_range_succ']
        ring
      rw [hshift, pow_zero, Finset.sum_mul]
      have hpow : ∀ i, p ^ (i + 1) = p ^ i * p := fun i => pow_succ p i
      simp_rw [hpow]
      ring
    rw [hsum, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

lemma geomSumMod_zero_dvd_sigma {p e q : Nat} (hp : p.Prime)
    (h0 : geomSumMod p (2 * e) q = 0) :
    q ∣ sigma (p ^ (2 * e)) := by
  rw [sigma_pp_eq_geom hp]
  rw [geomSumMod_eq] at h0
  exact Nat.dvd_of_mod_eq_zero h0

/-! ### Part 4: Proven QPN Domain Soundness Lemmas (All 5 `QPNAtom` Variants) -/

/-- **Mod-8 Valuation Clause**: if `p` is prime with `p ≡ 5 (mod 8)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_mod8_5_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hmod : p % 8 = 5) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge6 : 6 ≤ N.factorization p := val_ge_6_of_mod8_5 h_qpn hp_mem hmod
  have hpow : p ^ 3 ∣ N := (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **Mod-8 Valuation Clause**: if `p` is prime with `p ≡ 3 (mod 8)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_mod8_3_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hmod : p % 8 = 3) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_mem
  have hmod4 : N.factorization p % 4 = 0 := qpn_exp_mod8_3 h_qpn hp_mem hmod
  have hpow : p ^ 3 ∣ N := (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **LTE / Mod-3 Valuation Clause**: if `3 ∣ N` and `p ≡ 1 (mod 3)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_div3_mod3_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p.Prime) (hmod : p % 3 = 1) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_mem
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (N.factorization p + 1) % 3 ≠ 0 := qpn_exp_mod3_rule h_qpn h3 hp_mem hmod
  have hpow : p ^ 3 ∣ N := (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **`QPNAtom.valGe` Soundness**: `p ∣ N` with `p ≡ 3 (mod 8)` implies `4 ≤ v_p(N)`. -/
@[ualbf_core_theorem]
theorem qpn_valGe_4_of_mod8_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hmod : p % 8 = 3) (hdvd : p ∣ N) :
    4 ≤ N.factorization p := by
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn hp_mem
  have h4 := qpn_exp_mod8_3 h_qpn hp_mem hmod
  omega

/-- **`QPNAtom.valGe` Soundness**: `3 ∣ N` and `p ∣ N` with `p ≡ 1 (mod 3)` implies `4 ≤ v_p(N)`. -/
@[ualbf_core_theorem]
theorem qpn_valGe_4_of_div3_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p.Prime) (hmod : p % 3 = 1) (hdvd : p ∣ N) :
    4 ≤ N.factorization p := by
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn hp_mem
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne := qpn_exp_mod3_rule h_qpn h3 hp_mem hmod
  omega

/-- **`QPNAtom.valGe` / `QPNAtom.exactVal` Mutual Exclusion**:
    if `2 * e < k`, then `p^(2e) ‖ N` and `k ≤ v_p(N)` cannot both hold. -/
@[ualbf_core_theorem]
theorem qpn_exactVal_valGe_mutex {N p e k : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hlt : 2 * e < k)
    (hex : ExactValuation p (2 * e) N) (hge : k ≤ N.factorization p) :
    False := by
  have hpow : p ^ (2 * e + 1) ∣ N :=
    (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **`QPNAtom.nMod` Soundness**: every quasiperfect number is an odd square, hence `N % 8 = 1`. -/
@[ualbf_core_theorem]
theorem qpn_nMod_8_eq_1 {N : ℕ} (h_qpn : IsQuasiperfect N) : N % 8 = 1 := by
  obtain ⟨hodd, m, hm⟩ := qpn_is_odd_square h_qpn
  have hm_odd : m % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    have hm2 : m ^ 2 % 2 = 1 := by omega
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h0 =>
      have : m ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h0]
      omega
    | inr h1 => exact h1
  rw [hm, pow_two]
  exact odd_sq_mod_8 hm_odd

/-- **`QPNAtom.nMod` → `QPNAtom.sigmaMod` Soundness**:
    `N % m = r` implies `σ(N) % m = (2 * r + 1) % m`. -/
@[ualbf_core_theorem]
theorem qpn_nMod_implies_sigmaMod {N m r : ℕ} (h_qpn : IsQuasiperfect N)
    (hn : N % m = r) :
    sigma N % m = (2 * r + 1) % m := by
  have hr : r % m = r := by rw [← hn, Nat.mod_mod]
  calc sigma N % m = (2 * N + 1) % m := by rw [h_qpn.2]
    _ = ((2 * N) % m + 1 % m) % m := Nat.add_mod _ _ _
    _ = ((2 % m * (N % m)) % m + 1 % m) % m := by rw [Nat.mul_mod]
    _ = ((2 % m * (r % m)) % m + 1 % m) % m := by rw [hn, hr]
    _ = ((2 * r) % m + 1 % m) % m := by rw [← Nat.mul_mod]
    _ = (2 * r + 1) % m := (Nat.add_mod _ _ _).symm

/-- **Modular Compatibility (`m2 ∣ m1`)**: `x % m1 = r1 → x % m2 = r1 % m2`. -/
lemma nat_mod_compat {x m1 m2 r1 : ℕ} (hdvd : m2 ∣ m1) (h1 : x % m1 = r1) :
    x % m2 = r1 % m2 := by
  rw [← Nat.mod_mod_of_dvd x hdvd, h1]

/-- **Modular Mutual Exclusion**: if `r1 % gcd(m1, m2) ≠ r2 % gcd(m1, m2)`,
    then `x % m1 = r1` and `x % m2 = r2` are mutually exclusive. -/
lemma nat_mod_mutex {x m1 m2 r1 r2 : ℕ}
    (hne : r1 % Nat.gcd m1 m2 ≠ r2 % Nat.gcd m1 m2)
    (h1 : x % m1 = r1) (h2 : x % m2 = r2) : False := by
  have hg1 := nat_mod_compat (Nat.gcd_dvd_left m1 m2) h1
  have hg2 := nat_mod_compat (Nat.gcd_dvd_right m1 m2) h2
  exact hne (hg1.symm.trans hg2)

/-- **`QPNAtom.nMod` + LTE Conservation Soundness**:
    when `N % 9 ∈ {1, 7}`, two distinct primes `p1, p2 ≡ 1 (mod 3)` cannot both
    satisfy `p_i^2 ‖ N`. -/
@[ualbf_core_theorem]
theorem qpn_mod9_17_forbids_dual_mod3_exp2 {N p1 p2 : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (hm1 : p1 % 3 = 1) (hm2 : p2 % 3 = 1)
    (hex1 : ExactValuation p1 2 N) (hex2 : ExactValuation p2 2 N) :
    False := by
  obtain ⟨p₀, _, _, _, _, huniq⟩ := qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have h1_mem : p1 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp1, dvd_trans (dvd_pow_self p1 (by decide)) hex1.1, h_qpn.1.ne'⟩
  have h2_mem : p2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp2, dvd_trans (dvd_pow_self p2 (by decide)) hex2.1, h_qpn.1.ne'⟩
  have hv1 : N.factorization p1 = 2 := by
    have hge := (hp1.pow_dvd_iff_le_factorization h_qpn.1.ne').mp hex1.1
    have hlt : ¬ (3 ≤ N.factorization p1) := fun h =>
      hex1.2 ((hp1.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr h)
    omega
  have hv2 : N.factorization p2 = 2 := by
    have hge := (hp2.pow_dvd_iff_le_factorization h_qpn.1.ne').mp hex2.1
    have hlt : ¬ (3 ≤ N.factorization p2) := fun h =>
      hex2.2 ((hp2.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr h)
    omega
  have heq1 : p1 = p₀ := huniq p1 h1_mem hm1 (by omega)
  have heq2 : p2 = p₀ := huniq p2 h2_mem hm2 (by omega)
  exact hne (heq1.trans heq2.symm)

end UALBF.Certificate.LRATBridge
