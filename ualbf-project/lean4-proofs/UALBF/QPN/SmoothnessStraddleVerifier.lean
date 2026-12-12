import UALBF.QPN.SmoothnessStraddleCore
import UALBF.QPN.AbundancyBound
import UALBF.QPN.Coprime3Omega9Cert
import UALBF.QPN.HagisCohen
import UALBF.QPN.HagisCohenCert
import UALBF.QPN.Obstruction
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.Valuation

/-!
# Soundness Proof for the Pure-Kernel Smoothness-Straddle Verifier

Proves `verifySmoothnessBound_sound`, bridging the zero-Mathlib reflective `Bool`
checker in `UALBF.QPN.SmoothnessStraddleCore` to unconditional lower bounds on
`P^+(N)` for every quasiperfect number `N`:

```lean
theorem verifySmoothnessBound_sound (B : ℕ) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SubsetStraddleCert)
    (hcheck : verifySmoothnessBound B primes fuel certs = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p
```

Every rule is backed strictly by existing proven Lean 4 theorems:
- Partitioned Euler ceilings: `AbundancyBound.qpn_totient_bound_div_3`,
  `AbundancyBound.qpn_totient_bound_coprime_3`, `AbundancyBound.prefix_euler_prod_le_totient_ratio`
- Omega lower bounds: `HagisCohen.qpn_div_3_omega_bound`,
  `HagisCohen.qpn_coprime_3_omega_ge_9`, `PrasadSunitha.qpn_coprime_15_omega_bound`
- Local exponent filters: `Valuation.qpn_exp_mod8_3`, `Valuation.qpn_exp_mod8_5`,
  `Valuation.qpn_exp_mod8_1`, `Valuation.qpn_exp_mod3_rule`,
  `HagisCohen.qpn_exp_ne_of_coprime`, `HagisCohen.qpn_exp_ne_of_cattaneo`
- Exponent straddling leaves: `HagisCohen.qpn_abundant_contra`,
  `HagisCohen.sigma_pp_mono`, `HagisCohen.sigma_pp_lt_euler`, `HagisCohen.sigma_split`

Zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessStraddle

open UALBF
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation

/-! ### Part 1: Primitive Normalization Helpers -/

private lemma cond_eq_ite {α : Type} (b : Bool) (t e : α) :
    cond b t e = if b = true then t else e := by
  cases b <;> rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-! ### Part 2: Soundness of Pure-Kernel Primality and Compositeness Checks -/

private lemma not_prime_of_checkDiv6 {n d : ℕ} (hd : 2 ≤ d) (h : checkDiv6 n d = true) :
    ¬ n.Prime := by
  unfold checkDiv6 at h
  simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq] at h
  by_cases hlt : n < d * d
  · simp [hlt] at h
  · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
    by_cases hm1 : n % d = 0
    · simp only [Nat.beq_eq, hm1, ↓reduceIte, Nat.blt_eq] at h
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm1) with h1 | hself <;> omega
    · simp only [Nat.beq_eq, hm1, ↓reduceIte] at h
      by_cases hm2 : n % (d + 2) = 0
      · simp only [hm2, ↓reduceIte, Nat.blt_eq] at h
        intro hp
        rcases hp.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero hm2) with h1 | hself <;>
          omega
      · simp [hm2] at h

private lemma not_prime_of_hasDivTree {n k d : ℕ} (hd : 2 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero => exact not_prime_of_checkDiv6 hd h
  | succ k ih =>
    unfold hasDivTree at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
      cases h1 : hasDivTree n k d
      · rw [h1] at h
        exact ih (by omega) h
      · exact ih hd h1

lemma not_prime_of_isComposite {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  unfold isComposite at h
  simp only [cond_eq_ite, nat_mod_eq] at h
  by_cases h1 : n ≤ 1
  · intro hp; have := hp.two_le; omega
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : n = 2
    · simp [h2] at h
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      by_cases hm2 : n % 2 = 0
      · intro hp
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm2) with h' | h' <;> omega
      · simp only [hm2, ↓reduceIte] at h
        by_cases h3 : n = 3
        · simp [h3] at h
        · simp only [h3, ↓reduceIte] at h
          by_cases hm3 : n % 3 = 0
          · intro hp
            rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm3) with h' | h' <;> omega
          · simp only [hm3, ↓reduceIte] at h
            exact not_prime_of_hasDivTree (by omega) h

private lemma noDivRange_sound {n k d x : ℕ}
    (h : noDivRange n k d = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + 2 ^ k) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_mul_eq, nat_mod_eq] at h
    have hx_eq : x = d := by omega
    subst hx_eq
    have hnot : ¬ (n < x * x) := by omega
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    intro hm
    simp [hm] at h
  | succ k ih =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at h
    have hnot : ¬ (n < d * d) := by nlinarith
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    cases h1 : noDivRange n k d
    · rw [h1] at h; cases h
    · rw [h1] at h
      have hshift : Nat.shiftLeft 1 k = 2 ^ k := by
        simp [Nat.shiftLeft_eq]
      rw [hshift] at h
      by_cases hlt : x < d + 2 ^ k
      · exact ih h1 hx_lo hlt
      · exact ih h (by omega) (by rw [pow_succ] at hx_hi; omega)

private lemma noDivisorFrom_sound {n d fuel x : ℕ}
    (h : noDivisorFrom n d fuel = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + fuel) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    unfold noDivisorFrom at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq] at h
    have hnot : ¬ (n < d * d) := by nlinarith
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    by_cases hmd : n % d = 0
    · simp [hmd] at h
    · simp only [Nat.beq_eq, hmd, ↓reduceIte] at h
      by_cases hxeq : x = d
      · subst hxeq; exact hmd
      · exact ih h (by omega) (by omega)

lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : q.Prime := by
  unfold isPrimeBool at h
  simp only [cond_eq_ite, nat_mul_eq] at h
  by_cases h1 : q ≤ 1
  · simp [h1] at h
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : q = 2
    · subst h2; exact Nat.prime_two
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, ?_⟩
      intro m hm2 hmq hdvd
      have hdiv_small : ∃ t, 2 ≤ t ∧ t < q ∧ t * t ≤ q ∧ q % t = 0 := by
        by_cases hmsq : m * m ≤ q
        · exact ⟨m, hm2, hmq, hmsq, Nat.mod_eq_zero_of_dvd hdvd⟩
        · obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp at hk <;> omega
          have hksq : k * k ≤ q := by nlinarith
          have hkq : k < q := by nlinarith
          exact ⟨k, hk2, hkq, hksq, Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩⟩
      obtain ⟨t, ht2, htq, htsq, htmod⟩ := hdiv_small
      by_cases hlt : q < 1026 * 1026
      · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
        have htbig : t < 2 + 2 ^ 10 := by nlinarith
        exact noDivRange_sound h ht2 htbig htsq htmod
      · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
        exact noDivisorFrom_sound h ht2 (by omega) htsq htmod

/-! ### Part 3: Pool Completeness Soundness -/

private lemma mem_of_memNat {x : ℕ} {xs : List ℕ} (h : memNat x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [memNat] at h
  | cons y ys ih =>
    unfold memNat at h
    simp only [cond_eq_ite] at h
    by_cases hxy : x = y
    · subst hxy; exact List.mem_cons_self
    · simp only [Nat.beq_eq, hxy, ↓reduceIte] at h
      exact List.mem_cons_of_mem y (ih h)

private lemma not_mem_of_memNat_false {x : ℕ} {xs : List ℕ} (h : memNat x xs = false) :
    x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    unfold memNat at h
    simp only [cond_eq_ite] at h
    by_cases hxy : x = y
    · simp [hxy] at h
    · simp only [Nat.beq_eq, hxy, ↓reduceIte] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hxy rfl
      · exact ih h hmem'

private lemma strictlyIncreasing_nodup {lo : ℕ} {xs : List ℕ}
    (h : isStrictlyIncreasingFrom lo xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, lo < x := by
  induction xs generalizing lo with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons p ps ih =>
    unfold isStrictlyIncreasingFrom at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hnodup, hgt⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hp => by have := hgt p hp; omega, hnodup⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · have := hgt x hx'; omega

private lemma allOddPrimesLt_sound {B : ℕ} {xs : List ℕ} (h : allOddPrimesLt B xs = true) :
    ∀ p ∈ xs, p.Prime ∧ p % 2 = 1 ∧ p < B := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    unfold allOddPrimesLt at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_mod_eq] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨prime_of_isPrimeBool h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 q hq'

private lemma allOddCoveredAux_sound {primes : List ℕ} {steps x : ℕ}
    (hx_odd : x % 2 = 1) (h : allOddCoveredAux primes steps x = true) :
    ∀ p : ℕ, p.Prime → p % 2 = 1 → x ≤ p → p < x + 2 * steps → p ∈ primes := by
  induction steps generalizing x with
  | zero => intro p _ _ h1 h2; omega
  | succ steps ih =>
    unfold allOddCoveredAux at h
    simp only [cond_eq_ite, nat_add_eq] at h
    intro p hp hp_odd hge hlt
    by_cases hpx : p = x
    · subst hpx
      by_cases hmem : memNat p primes = true
      · exact mem_of_memNat hmem
      · have hm_false : memNat p primes = false := Bool.eq_false_iff.mpr hmem
        simp only [hm_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcomp : isComposite p = true
        · exact absurd hp (not_prime_of_isComposite hcomp)
        · simp [hcomp] at h
    · have hrec : allOddCoveredAux primes steps (x + 2) = true := by
        cases hm : memNat x primes
        · rw [hm] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hc : isComposite x
          · rw [hc] at h; simp at h
          · rw [hc] at h; simpa using h
        · rw [hm] at h; simpa using h
      exact ih (by omega) hrec p hp hp_odd (by omega) (by omega)

lemma checkOddPrimePool_sound {B : ℕ} {primes : List ℕ}
    (h : checkOddPrimePool B primes = true) :
    primes.Nodup ∧
    (∀ p ∈ primes, p.Prime) ∧
    (∀ p : ℕ, p.Prime → p % 2 = 1 → p < B → p ∈ primes) := by
  unfold checkOddPrimePool at h
  simp only [Bool.and_eq_true, nat_div_eq, nat_sub_eq] at h
  obtain ⟨hnodup, _⟩ := strictlyIncreasing_nodup h.1.1
  have hpr := allOddPrimesLt_sound h.1.2
  refine ⟨hnodup, fun p hp => (hpr p hp).1, ?_⟩
  intro p hp hp_odd hp_lt
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt_bound : p < 3 + 2 * ((B - 2) / 2) := by omega
  exact allOddCoveredAux_sound (by decide) h.2 p hp hp_odd hp_ge3 hlt_bound

/-! ### Part 4: Exact Arithmetic & ValidEntries Invariants -/

private lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) := by
  unfold sigmaPP
  simp only [nat_div_eq, nat_sub_eq, nat_pow_eq, nat_add_eq]
  exact (sigma_pp_div hp).symm

private lemma prodList_pos {xs : List ℕ} (h : ∀ p ∈ xs, p.Prime) : 0 < prodList xs := by
  induction xs with
  | nil => simp [prodList]
  | cons p ps ih =>
    unfold prodList
    simp only [nat_mul_eq]
    exact Nat.mul_pos (h p List.mem_cons_self).pos (ih fun q hq => h q (List.mem_cons_of_mem p hq))

private lemma prodPredList_pos {xs : List ℕ} (h : ∀ p ∈ xs, p.Prime) : 0 < prodPredList xs := by
  induction xs with
  | nil => simp [prodPredList]
  | cons p ps ih =>
    unfold prodPredList
    simp only [nat_mul_eq, nat_sub_eq]
    have hp2 : 2 ≤ p := (h p List.mem_cons_self).two_le
    exact Nat.mul_pos (by omega) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

private lemma prodList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodList xs = ∏ p ∈ xs.toFinset, p := by
  induction xs with
  | nil => simp [prodList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    unfold prodList
    simp only [nat_mul_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot), ih hnd]

private lemma prodPredList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodPredList xs = ∏ p ∈ xs.toFinset, (p - 1) := by
  induction xs with
  | nil => simp [prodPredList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    unfold prodPredList
    simp only [nat_mul_eq, nat_sub_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot), ih hnd]

private lemma euler_prod_rat_eq {xs : List ℕ} (hnodup : xs.Nodup) (hpr : ∀ p ∈ xs, p.Prime) :
    (∏ p ∈ xs.toFinset, ((p : ℚ) / ((p : ℚ) - 1))) =
      (prodList xs : ℚ) / (prodPredList xs : ℚ) := by
  rw [prodList_eq_finset hnodup, prodPredList_eq_finset hnodup, Finset.prod_div_distrib]
  congr 1
  · rw [Nat.cast_prod]
  · rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (hpr p (List.mem_toFinset.mp hp)).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- Soundness invariant on a list of prime-power entries for a quasiperfect number `N`. -/
private structure ValidEntries (N : ℕ) (entries : List Entry) : Prop where
  nodup : (entries.map Entry.p).Nodup
  mem_pf : ∀ ent ∈ entries, ent.p ∈ N.primeFactors
  exp_le : ∀ ent ∈ entries, ent.e ≤ N.factorization ent.p
  exp_even : ∀ ent ∈ entries, 2 ∣ ent.e
  fixed_eq : ∀ ent ∈ entries, ent.fixed = true → N.factorization ent.p = ent.e

private lemma lDenOf_le_prodPow {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    lDenOf entries ≤ prodPow N (entries.map Entry.p).toFinset := by
  induction entries with
  | nil => simp [lDenOf, prodPow]
  | cons ent rest ih =>
    have hnot : ent.p ∉ rest.map Entry.p := (List.nodup_cons.mp hv.nodup).1
    have hv_rest : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (List.mem_cons_of_mem ent he)
      exp_le := fun e he => hv.exp_le e (List.mem_cons_of_mem ent he)
      exp_even := fun e he => hv.exp_even e (List.mem_cons_of_mem ent he)
      fixed_eq := fun e he => hv.fixed_eq e (List.mem_cons_of_mem ent he)
    }
    unfold lDenOf prodPow
    simp only [nat_mul_eq, nat_pow_eq, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot)]
    have hp_pos : 0 < ent.p :=
      (Nat.prime_of_mem_primeFactors (hv.mem_pf ent List.mem_cons_self)).pos
    have hpow : ent.p ^ ent.e ≤ ent.p ^ N.factorization ent.p :=
      Nat.pow_le_pow_right hp_pos (hv.exp_le ent List.mem_cons_self)
    exact Nat.mul_le_mul hpow (ih hv_rest)

private lemma lNumOf_lDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    lNumOf entries * prodPow N (entries.map Entry.p).toFinset ≤
      lDenOf entries * prodSigma N (entries.map Entry.p).toFinset := by
  induction entries with
  | nil => simp [lNumOf, lDenOf, prodPow, prodSigma]
  | cons ent rest ih =>
    have hnot : ent.p ∉ rest.map Entry.p := (List.nodup_cons.mp hv.nodup).1
    have hv_rest : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (List.mem_cons_of_mem ent he)
      exp_le := fun e he => hv.exp_le e (List.mem_cons_of_mem ent he)
      exp_even := fun e he => hv.exp_even e (List.mem_cons_of_mem ent he)
      fixed_eq := fun e he => hv.fixed_eq e (List.mem_cons_of_mem ent he)
    }
    have hp_prime : ent.p.Prime :=
      Nat.prime_of_mem_primeFactors (hv.mem_pf ent List.mem_cons_self)
    have hmono : sigma (ent.p ^ ent.e) * ent.p ^ N.factorization ent.p ≤
        ent.p ^ ent.e * sigma (ent.p ^ N.factorization ent.p) :=
      sigma_pp_mono hp_prime (hv.exp_le ent List.mem_cons_self)
    have hrec := ih hv_rest
    unfold lNumOf lDenOf prodPow prodSigma
    simp only [nat_mul_eq, nat_pow_eq, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot), Finset.prod_insert (by simpa using hnot),
      sigmaPP_eq_sigma hp_prime]
    change sigma (ent.p ^ ent.e) * lNumOf rest *
        (ent.p ^ N.factorization ent.p * prodPow N (rest.map Entry.p).toFinset) ≤
      ent.p ^ ent.e * lDenOf rest *
        (sigma (ent.p ^ N.factorization ent.p) * prodSigma N (rest.map Entry.p).toFinset)
    have hmul := Nat.mul_le_mul hmono hrec
    linarith

private lemma uDenOf_pos {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    0 < uDenOf entries := by
  induction entries with
  | nil => simp [uDenOf]
  | cons ent rest ih =>
    have hv_rest : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (List.mem_cons_of_mem ent he)
      exp_le := fun e he => hv.exp_le e (List.mem_cons_of_mem ent he)
      exp_even := fun e he => hv.exp_even e (List.mem_cons_of_mem ent he)
      fixed_eq := fun e he => hv.fixed_eq e (List.mem_cons_of_mem ent he)
    }
    have hp_prime : ent.p.Prime :=
      Nat.prime_of_mem_primeFactors (hv.mem_pf ent List.mem_cons_self)
    unfold uDenOf
    simp only [nat_mul_eq, nat_pow_eq, nat_sub_eq, cond_eq_ite]
    apply Nat.mul_pos _ (ih hv_rest)
    split_ifs
    · exact Nat.pow_pos hp_prime.pos
    · have := hp_prime.two_le; omega

private lemma prodSigma_uDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    prodSigma N (entries.map Entry.p).toFinset * uDenOf entries ≤
      prodPow N (entries.map Entry.p).toFinset * uNumOf entries := by
  induction entries with
  | nil => simp [uNumOf, uDenOf, prodPow, prodSigma]
  | cons ent rest ih =>
    have hnot : ent.p ∉ rest.map Entry.p := (List.nodup_cons.mp hv.nodup).1
    have hv_rest : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (List.mem_cons_of_mem ent he)
      exp_le := fun e he => hv.exp_le e (List.mem_cons_of_mem ent he)
      exp_even := fun e he => hv.exp_even e (List.mem_cons_of_mem ent he)
      fixed_eq := fun e he => hv.fixed_eq e (List.mem_cons_of_mem ent he)
    }
    have hp_prime : ent.p.Prime :=
      Nat.prime_of_mem_primeFactors (hv.mem_pf ent List.mem_cons_self)
    have hrec := ih hv_rest
    unfold uNumOf uDenOf prodPow prodSigma
    simp only [nat_mul_eq, nat_pow_eq, nat_sub_eq, cond_eq_ite, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot), Finset.prod_insert (by simpa using hnot)]
    change sigma (ent.p ^ N.factorization ent.p) * prodSigma N (rest.map Entry.p).toFinset *
        ((if ent.fixed = true then ent.p ^ ent.e else ent.p - 1) * uDenOf rest) ≤
      ent.p ^ N.factorization ent.p * prodPow N (rest.map Entry.p).toFinset *
        ((if ent.fixed = true then sigmaPP ent.p ent.e else ent.p) * uNumOf rest)
    have hfac : sigma (ent.p ^ N.factorization ent.p) *
          (if ent.fixed = true then ent.p ^ ent.e else ent.p - 1) ≤
        ent.p ^ N.factorization ent.p *
          (if ent.fixed = true then sigmaPP ent.p ent.e else ent.p) := by
      split_ifs with hfix
      · rw [sigmaPP_eq_sigma hp_prime, hv.fixed_eq ent List.mem_cons_self hfix, mul_comm]
      · exact le_of_lt (sigma_pp_lt_euler hp_prime)
    have hmul := Nat.mul_le_mul hfac hrec
    linarith

/-! ### Part 5: Local Exponent Filter & Straddling Soundness -/

private lemma checkExpWitness_sound {N p e : ℕ} {has3 : Bool} {primesInS : List ℕ} {w : ExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (he : 2 ∣ e)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hw : checkExpWitness has3 primesInS p e w = true) :
    N.factorization p ≠ e := by
  cases w with
  | mod8 =>
    unfold checkExpWitness at hw
    simp only [cond_eq_ite, nat_mod_eq] at hw
    intro hval
    by_cases h3m : p % 8 = 3
    · simp only [Nat.beq_eq, h3m, ↓reduceIte, Bool.not_eq_true'] at hw
      have h4 := qpn_exp_mod8_3 h_qpn hp h3m
      rw [hval] at h4
      simp [h4] at hw
    · simp only [Nat.beq_eq, h3m, ↓reduceIte] at hw
      by_cases h5m : p % 8 = 5
      · simp only [h5m, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hw
        have h8 := qpn_exp_mod8_5 h_qpn hp h5m
        rw [hval] at h8
        rcases h8 with h0 | h6
        · simp [h0] at hw
        · simp [h6] at hw
      · simp only [h5m, ↓reduceIte] at hw
        by_cases h1m : p % 8 = 1
        · simp only [h1m, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hw
          have h8 := qpn_exp_mod8_1 h_qpn hp h1m
          rw [hval] at h8
          rcases h8 with h0 | h2
          · simp [h0] at hw
          · simp [h2] at hw
        · simp [h1m] at hw
  | mod3 =>
    unfold checkExpWitness at hw
    simp only [Bool.and_eq_true, Nat.beq_eq, nat_mod_eq, nat_add_eq] at hw
    intro hval
    have hrule := qpn_exp_mod3_rule h_qpn (h3 hw.1.1) hp hw.1.2
    rw [hval] at hrule
    exact hrule hw.2
  | coprime q =>
    unfold checkExpWitness at hw
    simp only [Bool.and_eq_true, Nat.beq_eq, nat_mod_eq] at hw
    have hq_pf : q ∈ N.primeFactors := hS q (mem_of_memNat hw.1)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : q ∣ sigma (p ^ e) := by
      rw [← sigmaPP_eq_sigma hp_prime]
      exact Nat.dvd_of_mod_eq_zero hw.2
    exact qpn_exp_ne_of_coprime h_qpn hp hq_pf he hdvd
  | primeMod8 r =>
    unfold checkExpWitness at hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, nat_mod_eq] at hw
    have hr_prime : r.Prime := prime_of_isPrimeBool hw.1.1
    have hr_mod8 : r % 8 = 5 ∨ r % 8 = 7 := hw.1.2
    have hr_odd : r ≠ 2 := by omega
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : r ∣ sigma (p ^ e) := by
      rw [← sigmaPP_eq_sigma hp_prime]
      exact Nat.dvd_of_mod_eq_zero hw.2
    exact qpn_exp_ne_of_cattaneo h_qpn hp he hr_prime hr_odd hr_mod8 hdvd

private lemma checkExpGap_sound {N p cur target : ℕ} {has3 : Bool} {primesInS : List ℕ}
    {wits : List ExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hcur_even : 2 ∣ cur)
    (hcur_le : cur ≤ N.factorization p)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hgap : checkExpGap has3 primesInS p cur target wits = true) :
    target ≤ N.factorization p ∧ 2 ∣ target := by
  induction wits generalizing cur with
  | nil =>
    unfold checkExpGap at hgap
    have heq : cur = target := Nat.beq_eq.mp hgap
    subst heq
    exact ⟨hcur_le, hcur_even⟩
  | cons w ws ih =>
    unfold checkExpGap at hgap
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hgap
    have hne : N.factorization p ≠ cur :=
      checkExpWitness_sound h_qpn hp hcur_even h3 hS hgap.1.2
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    obtain ⟨c, hc⟩ := hcur_even
    have hnext_le : cur + 2 ≤ N.factorization p := by omega
    have hnext_even : 2 ∣ cur + 2 := ⟨c + 1, by omega⟩
    exact ih hnext_even hnext_le hgap.2

private lemma getEntry?_mem {idx : ℕ} {entries : List Entry} {ent : Entry}
    (h : getEntry? idx entries = some ent) : ent ∈ entries := by
  induction entries generalizing idx with
  | nil => simp [getEntry?] at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp [getEntry?] at h
      subst h
      exact List.mem_cons_self
    | succ i =>
      exact List.mem_cons_of_mem x (ih h)

private lemma map_p_updateEntry {idx e' : ℕ} {f' : Bool} {entries : List Entry} :
    (updateEntry idx e' f' entries).map Entry.p = entries.map Entry.p := by
  induction entries generalizing idx with
  | nil => simp [updateEntry]
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i =>
      simp only [updateEntry, List.map_cons]
      rw [ih]

private lemma validEntries_updateEntry {N idx e' : ℕ} {f' : Bool} {entries : List Entry}
    {ent : Entry}
    (hv : ValidEntries N entries)
    (hget : getEntry? idx entries = some ent)
    (he'_le : e' ≤ N.factorization ent.p)
    (he'_even : 2 ∣ e')
    (hf' : f' = true → N.factorization ent.p = e') :
    ValidEntries N (updateEntry idx e' f' entries) := by
  have hmem_upd : ∀ x ∈ updateEntry idx e' f' entries,
      x ∈ entries ∨ x = { ent with e := e', fixed := f' } := by
    induction entries generalizing idx with
    | nil => simp [getEntry?] at hget
    | cons a as ih =>
      cases idx with
      | zero =>
        simp only [getEntry?, Option.some.injEq] at hget
        subst hget
        intro x hx
        simp only [updateEntry, List.mem_cons] at hx
        rcases hx with rfl | hxa
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem a hxa)
      | succ i =>
        intro x hx
        simp only [updateEntry, List.mem_cons] at hx
        rcases hx with rfl | hxa
        · exact Or.inl List.mem_cons_self
        · rcases ih (hv := {
              nodup := (List.nodup_cons.mp hv.nodup).2
              mem_pf := fun y hy => hv.mem_pf y (List.mem_cons_of_mem a hy)
              exp_le := fun y hy => hv.exp_le y (List.mem_cons_of_mem a hy)
              exp_even := fun y hy => hv.exp_even y (List.mem_cons_of_mem a hy)
              fixed_eq := fun y hy => hv.fixed_eq y (List.mem_cons_of_mem a hy)
            }) hget x hxa with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem a h1)
          · exact Or.inr h2
  have hent_mem : ent ∈ entries := getEntry?_mem hget
  refine {
    nodup := by rw [map_p_updateEntry]; exact hv.nodup
    mem_pf := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.mem_pf x h1
      · exact hv.mem_pf ent hent_mem
    exp_le := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.exp_le x h1
      · exact he'_le
    exp_even := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.exp_even x h1
      · exact he'_even
    fixed_eq := fun x hx hfix => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.fixed_eq x h1 hfix
      · exact hf' hfix
  }

private lemma checkStraddle_sound {N fuel : ℕ} {has3 : Bool} {primesInS : List ℕ}
    {entries : List Entry} {t : StraddleTree}
    (h_qpn : IsQuasiperfect N)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hv : ValidEntries N entries)
    (hfull : (entries.map Entry.p).toFinset = N.primeFactors)
    (hcheck : checkStraddle has3 primesInS entries fuel t = true) :
    False := by
  induction fuel generalizing entries t with
  | zero => simp [checkStraddle] at hcheck
  | succ fuel ih =>
    cases t with
    | starve =>
      unfold checkStraddle at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hle := prodSigma_uDenOf_le hv
      rw [hfull] at hle
      have hN_ne : N ≠ 0 := h_qpn.1.ne'
      have hpp : prodPow N N.primeFactors = N := prodPow_full hN_ne
      have hps : prodSigma N N.primeFactors = 2 * N + 1 := by
        rw [← sigma_prodPow (Finset.Subset.refl _), hpp, h_qpn.2]
      rw [hpp, hps] at hle
      have hpos : 0 < uDenOf entries := uDenOf_pos hv
      have hmul : N * uNumOf entries ≤ N * (2 * uDenOf entries) :=
        Nat.mul_le_mul_left N hcheck
      have hle2 : (2 * N + 1) * uDenOf entries ≤ N * (2 * uDenOf entries) :=
        le_trans hle hmul
      have hring : (2 * N + 1) * uDenOf entries = N * (2 * uDenOf entries) + uDenOf entries := by
        ring
      omega
    | overflow =>
      unfold checkStraddle at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, nat_mul_eq, nat_sub_eq] at hcheck
      have hT : (entries.map Entry.p).toFinset ⊆ N.primeFactors := by rw [hfull]
      have hlo := lNumOf_lDenOf_le hv
      have hpMin : lDenOf entries ≤ N := by
        have h1 := lDenOf_le_prodPow hv
        rw [hfull, prodPow_full h_qpn.1.ne'] at h1
        exact h1
      exact qpn_abundant_contra h_qpn hT hlo hpMin hcheck.1 hcheck.2
    | split idx nextE gapWits loFixed hiGe =>
      unfold checkStraddle at hcheck
      cases hget : getEntry? idx entries with
      | none => rw [hget] at hcheck; cases hcheck
      | some ent =>
        rw [hget] at hcheck
        cases hfix : ent.fixed with
        | true => simp [hfix] at hcheck
        | false =>
          simp only [hfix, cond_false, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
          have hent_mem : ent ∈ entries := getEntry?_mem hget
          have hent_pf : ent.p ∈ N.primeFactors := hv.mem_pf ent hent_mem
          have hent_le : ent.e ≤ N.factorization ent.p := hv.exp_le ent hent_mem
          have hent_even : 2 ∣ ent.e := hv.exp_even ent hent_mem
          by_cases hEq : N.factorization ent.p = ent.e
          · have hv_lo := validEntries_updateEntry (f' := true) hv hget hent_le hent_even (fun _ => hEq)
            have hfull_lo : (updateEntry idx ent.e true entries |>.map Entry.p).toFinset =
                N.primeFactors := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_lo hfull_lo hcheck.1.2
          · obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn ent.p
            obtain ⟨c, hc⟩ := hent_even
            have hnext_le : ent.e + 2 ≤ N.factorization ent.p := by omega
            have hnext_even : 2 ∣ ent.e + 2 := ⟨c + 1, by omega⟩
            obtain ⟨hge_next, heven_next⟩ :=
              checkExpGap_sound h_qpn hent_pf hnext_even hnext_le h3 hS hcheck.1.1.2
            have hv_hi := validEntries_updateEntry (f' := false) hv hget hge_next heven_next
              (fun h => by cases h)
            have hfull_hi : (updateEntry idx nextE false entries |>.map Entry.p).toFinset =
                N.primeFactors := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2

private lemma buildInitEntries_sound {N : ℕ} {has3 : Bool} {primesInS ps : List ℕ}
    {initExps : List (ℕ × List ExpWitness)} {entries : List Entry}
    (h_qpn : IsQuasiperfect N)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hps_nodup : ps.Nodup)
    (hps_pf : ∀ p ∈ ps, p ∈ N.primeFactors)
    (hbuild : buildInitEntries has3 primesInS ps initExps = some entries) :
    ValidEntries N entries ∧ entries.map Entry.p = ps := by
  induction ps generalizing initExps entries with
  | nil =>
    cases initExps with
    | nil =>
      simp only [buildInitEntries, Option.some.injEq] at hbuild
      subst hbuild
      exact ⟨{ nodup := List.nodup_nil, mem_pf := by simp, exp_le := by simp,
               exp_even := by simp, fixed_eq := by simp }, rfl⟩
    | cons _ _ => simp [buildInitEntries] at hbuild
  | cons p ps ih =>
    cases initExps with
    | nil => simp [buildInitEntries] at hbuild
    | cons ew ws =>
      rcases ew with ⟨e0, wits⟩
      unfold buildInitEntries at hbuild
      simp only [cond_eq_ite] at hbuild
      split_ifs at hbuild with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
        cases hrec : buildInitEntries has3 primesInS ps ws with
        | none => rw [hrec] at hbuild; cases hbuild
        | some rest =>
          rw [hrec] at hbuild
          simp only [Option.some.injEq] at hbuild
          subst hbuild
          have hp_pf : p ∈ N.primeFactors := hps_pf p List.mem_cons_self
          have hp_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
          obtain ⟨he0_le, he0_even⟩ :=
            checkExpGap_sound h_qpn hp_pf (dvd_refl 2) hp_ge2 h3 hS hcond.2
          obtain ⟨hv_rest, hmap_rest⟩ :=
            ih (List.nodup_cons.mp hps_nodup).2
               (fun q hq => hps_pf q (List.mem_cons_of_mem p hq)) hrec
          refine ⟨{
            nodup := by
              simp only [List.map_cons, hmap_rest]
              exact hps_nodup
            mem_pf := fun ent hent => by
              rcases List.mem_cons.mp hent with rfl | hent'
              · exact hp_pf
              · exact hv_rest.mem_pf ent hent'
            exp_le := fun ent hent => by
              rcases List.mem_cons.mp hent with rfl | hent'
              · exact he0_le
              · exact hv_rest.exp_le ent hent'
            exp_even := fun ent hent => by
              rcases List.mem_cons.mp hent with rfl | hent'
              · exact he0_even
              · exact hv_rest.exp_even ent hent'
            fixed_eq := fun ent hent hfix => by
              rcases List.mem_cons.mp hent with rfl | hent'
              · cases hfix
              · exact hv_rest.fixed_eq ent hent' hfix
          }, by simp only [List.map_cons, hmap_rest]⟩

/-! ### Part 6: Reflective DFS Soundness -/

private lemma euler_floor_contra {N : ℕ} {chosen rest : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hrest_nd : rest.Nodup)
    (hdisj : ∀ p ∈ rest, p ∉ chosen)
    (hchosen_pr : ∀ p ∈ chosen, p.Prime)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hfloor : prodList chosen * prodList rest ≤ 2 * (prodPredList chosen * prodPredList rest)) :
    False := by
  have hall_nd : (chosen ++ rest).Nodup := by
    rw [List.nodup_append]
    exact ⟨hchosen_nd, hrest_nd, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩
  have hsub : N.primeFactors ⊆ (chosen ++ rest).toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_append]
    exact hcov p hp
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hprod_eq : prodList (chosen ++ rest) = prodList chosen * prodList rest := by
    clear hfloor hcov hsub hall_nd hdisj hchosen_nd hrest_nd hchosen_pr hrest_pr
    induction chosen with
    | nil => simp [prodList]
    | cons p ps ih =>
      simp only [List.cons_append, prodList, nat_mul_eq]
      rw [ih, mul_assoc]
  have hpred_eq : prodPredList (chosen ++ rest) = prodPredList chosen * prodPredList rest := by
    clear hfloor hcov hsub hall_nd hdisj hchosen_nd hrest_nd hchosen_pr hrest_pr hprod_eq
    induction chosen with
    | nil => simp [prodPredList]
    | cons p ps ih =>
      simp only [List.cons_append, prodPredList, nat_mul_eq, nat_sub_eq]
      rw [ih, mul_assoc]
  -- sigma(N) * prod_{p ∈ chosen++rest} (p-1) ≤ N * prod_{p ∈ chosen++rest} p
  have hstep1 : sigma N * (∏ p ∈ N.primeFactors, (p - 1)) ≤
      N * (∏ p ∈ N.primeFactors, p) := by
    have hpp := prodPow_full hN_ne
    have hps := sigma_prodPow (N := N) (T := N.primeFactors) (Finset.Subset.refl _)
    rw [hpp] at hps
    rw [hps]
    conv_rhs => arg 1; rw [← hpp]
    unfold prodSigma prodPow
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    exact le_of_lt (sigma_pp_lt_euler (Nat.prime_of_mem_primeFactors hp))
  have hstep2 : (∏ p ∈ (chosen ++ rest).toFinset \ N.primeFactors, (p - 1)) ≤
      (∏ p ∈ (chosen ++ rest).toFinset \ N.primeFactors, p) := by
    apply Finset.prod_le_prod'
    intro p _
    omega
  have hstep3 : sigma N * (∏ p ∈ (chosen ++ rest).toFinset, (p - 1)) ≤
      N * (∏ p ∈ (chosen ++ rest).toFinset, p) := by
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub]
    have hmul := Nat.mul_le_mul hstep1 hstep2
    linarith
  rw [← prodList_eq_finset hall_nd, ← prodPredList_eq_finset hall_nd,
    hprod_eq, hpred_eq, h_qpn.2] at hstep3
  have hpos : 0 < prodPredList chosen * prodPredList rest :=
    Nat.mul_pos (prodPredList_pos hchosen_pr) (prodPredList_pos hrest_pr)
  nlinarith

private lemma euler_ceil_contra {N : ℕ} {chosen : List ℕ} {has3 : Bool}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hno3 : has3 = false → N.gcd 3 = 1)
    (hceil : isEulerCeilingExceeded has3 (prodList chosen) (prodPredList chosen) = true) :
    False := by
  have hN_gt1 : N > 1 := qpn_gt_one h_qpn
  have hsub : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hpr : ∀ p ∈ chosen, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hchosen_pf p hp)
  have hpref := prefix_euler_prod_le_totient_ratio hN_gt1 hsub
  rw [euler_prod_rat_eq hchosen_nd hpr] at hpref
  have hden_pos : (0 : ℚ) < (prodPredList chosen : ℚ) := by
    exact_mod_cast prodPredList_pos hpr
  cases has3 with
  | true =>
    have htot := qpn_totient_bound_div_3 h_qpn (h3 rfl)
    have hlt : (prodList chosen : ℚ) / (prodPredList chosen : ℚ) <
        ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) :=
      lt_of_le_of_lt hpref htot
    have hden_ceil_pos : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) := by
      norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]
    rw [div_lt_div_iff₀ hden_pos hden_ceil_pos] at hlt
    unfold isEulerCeilingExceeded at hceil
    simp only [cond_true, Nat.ble_eq, nat_mul_eq] at hceil
    have hle_q : (UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) * (prodPredList chosen : ℚ) ≤
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) * (prodList chosen : ℚ) := by
      exact_mod_cast hceil
    linarith
  | false =>
    have htot := qpn_totient_bound_coprime_3 h_qpn (hno3 rfl)
    have hlt : (prodList chosen : ℚ) / (prodPredList chosen : ℚ) <
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) :=
      lt_of_le_of_lt hpref htot
    have hden_ceil_pos : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ) := by
      norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]
    rw [div_lt_div_iff₀ hden_pos hden_ceil_pos] at hlt
    unfold isEulerCeilingExceeded at hceil
    simp only [cond_false, Nat.ble_eq, nat_mul_eq] at hceil
    have hle_q :
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) * (prodPredList chosen : ℚ) ≤
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ) * (prodList chosen : ℚ) := by
      exact_mod_cast hceil
    linarith

private lemma checkSmoothnessDFS_sound
    {N fuel : ℕ} {certs : BTree SubsetStraddleCert}
    {rest chosen : List ℕ} {has3 has5 : Bool} {count eNum eDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hrest_nd : rest.Nodup)
    (hchosen_nd : chosen.Nodup)
    (hdisj : ∀ p ∈ rest, p ∉ chosen)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hhas3 : has3 = true ↔ 3 ∈ chosen)
    (hhas5 : has5 = true ↔ 5 ∈ chosen)
    (hcount : count = chosen.length)
    (heNum : eNum = prodList chosen)
    (heDen : eDen = prodPredList chosen)
    (hcheck : checkSmoothnessDFS certs fuel rest chosen has3 has5 count eNum eDen mask bit = true) :
    False := by
  induction rest generalizing chosen has3 has5 count eNum eDen mask bit with
  | nil =>
    unfold checkSmoothnessDFS at hcheck
    dsimp only at hcheck
    have h3_dvd : has3 = true → 3 ∣ N := fun h =>
      Nat.dvd_of_mem_primeFactors (hchosen_pf 3 (hhas3.mp h))
    have h3_cop : has3 = false → N.gcd 3 = 1 := fun h => by
      have h3_not : 3 ∉ chosen := fun hc => by have := hhas3.mpr hc; rw [h] at this; cases this
      have h3_ndvd : ¬ (3 ∣ N) := fun hd => by
        have h3_pf : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, h_qpn.1.ne'⟩
        rcases hcov 3 h3_pf with hc | hr
        · exact h3_not hc
        · cases hr
      exact ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_ndvd).symm.gcd_eq_one
    cases hceil :
        cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && !(memNat 3 [])) (isEulerCeilingExceeded false eNum eDen) false) with
    | true =>
      have hceil' : isEulerCeilingExceeded has3 (prodList chosen) (prodPredList chosen) = true := by
        rw [← heNum, ← heDen]
        cases has3 with
        | true => simpa using hceil
        | false => simpa [memNat] using hceil
      exact euler_ceil_contra h_qpn hchosen_nd hchosen_pf h3_dvd h3_cop hceil'
    | false =>
      rw [hceil, cond_false] at hcheck
      cases hfloor :
          Nat.ble (Nat.mul eNum (prodList [])) (Nat.mul 2 (Nat.mul eDen (prodPredList []))) with
      | true =>
        simp only [Nat.ble_eq, nat_mul_eq] at hfloor
        rw [heNum, heDen] at hfloor
        exact euler_floor_contra h_qpn hchosen_nd hrest_nd hdisj
          (fun p hp => Nat.prime_of_mem_primeFactors (hchosen_pf p hp)) hrest_pr hcov hfloor
      | false =>
        rw [hfloor, cond_false] at hcheck
        cases homega :
            cond has3 (Nat.blt (Nat.add count ([] : List ℕ).length)
                UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && !(memNat 3 []))
                (cond (!has5 && !(memNat 5 []))
                  (Nat.blt (Nat.add count ([] : List ℕ).length)
                    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count ([] : List ℕ).length)
                    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
        | true =>
          have hcard_le : N.primeFactors.card ≤ chosen.length := by
            have hsub : N.primeFactors ⊆ chosen.toFinset := fun p hp =>
              List.mem_toFinset.mpr ((hcov p hp).resolve_right (by simp))
            calc N.primeFactors.card
                ≤ chosen.toFinset.card := Finset.card_le_card hsub
              _ ≤ chosen.length := List.toFinset_card_le chosen
          cases h3b : has3 with
          | true =>
            rw [h3b] at homega
            simp only [cond_true, Nat.blt_eq, nat_add_eq, List.length_nil, add_zero,
              UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at homega
            have h7 := qpn_div_3_omega_bound h_qpn (h3_dvd h3b)
            omega
          | false =>
            have hcop3 := h3_cop h3b
            cases h5b : has5 with
            | true =>
              rw [h3b, h5b] at homega
              simp only [memNat, Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_and,
                cond_false, cond_true, Nat.blt_eq, nat_add_eq, List.length_nil, add_zero,
                UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
              have h9 := qpn_coprime_3_omega_ge_9 h_qpn hcop3
              omega
            | false =>
              rw [h3b, h5b] at homega
              simp only [memNat, Bool.not_false, Bool.and_self, cond_false, cond_true,
                Nat.blt_eq, nat_add_eq, List.length_nil, add_zero] at homega
              have h5_not : 5 ∉ chosen := fun hc => by
                have := hhas5.mpr hc; rw [h5b] at this; cases this
              have h5_ndvd : ¬ (5 ∣ N) := fun hd => by
                have h5_pf : 5 ∈ N.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨by decide, hd, h_qpn.1.ne'⟩
                rcases hcov 5 h5_pf with hc | hr
                · exact h5_not hc
                · cases hr
              have hcop15 : N.gcd 15 = 1 := by
                have h5c : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5_ndvd
                exact Nat.Coprime.mul_right hcop3 h5c.symm
              have h15 := qpn_coprime_15_omega_bound h_qpn hcop15
              omega
        | false =>
          rw [homega, cond_false] at hcheck
          cases hlu : lookupBTree mask certs with
          | none => rw [hlu] at hcheck; cases hcheck
          | some sc =>
            rw [hlu] at hcheck
            dsimp only at hcheck
            unfold checkSubsetStraddle at hcheck
            cases hbuild : buildInitEntries has3 chosen chosen sc.initExps with
            | none => rw [hbuild] at hcheck; cases hcheck
            | some entries =>
              rw [hbuild] at hcheck
              dsimp only at hcheck
              obtain ⟨hv, hmap⟩ := buildInitEntries_sound h_qpn h3_dvd hchosen_pf hchosen_nd
                hchosen_pf hbuild
              have hfull : (entries.map Entry.p).toFinset = N.primeFactors := by
                rw [hmap]
                ext p
                simp only [List.mem_toFinset]
                exact ⟨hchosen_pf p, fun hp => (hcov p hp).resolve_right (by simp)⟩
              exact checkStraddle_sound h_qpn h3_dvd hchosen_pf hv hfull hcheck
  | cons p ps ih =>
    unfold checkSmoothnessDFS at hcheck
    dsimp only at hcheck
    have h3_dvd : has3 = true → 3 ∣ N := fun h =>
      Nat.dvd_of_mem_primeFactors (hchosen_pf 3 (hhas3.mp h))
    have hno3_cop : (!has3 && !(memNat 3 (p :: ps))) = true → N.gcd 3 = 1 := fun h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have h3_not_c : 3 ∉ chosen := fun hc => by
        have := hhas3.mpr hc; rw [h.1] at this; cases this
      have h3_not_r : 3 ∉ p :: ps := not_mem_of_memNat_false h.2
      have h3_ndvd : ¬ (3 ∣ N) := fun hd => by
        have h3_pf : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, h_qpn.1.ne'⟩
        rcases hcov 3 h3_pf with hc | hr
        · exact h3_not_c hc
        · exact h3_not_r hr
      exact ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_ndvd).symm.gcd_eq_one
    cases hceil :
        cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && !(memNat 3 (p :: ps))) (isEulerCeilingExceeded false eNum eDen) false) with
    | true =>
      cases h3b : has3 with
      | true =>
        rw [h3b, cond_true, heNum, heDen] at hceil
        exact euler_ceil_contra (has3 := true) h_qpn hchosen_nd hchosen_pf
          (fun _ => h3_dvd h3b) (fun h => by cases h) hceil
      | false =>
        rw [h3b, cond_false] at hceil
        cases hno3 : (!false && !(memNat 3 (p :: ps))) with
        | true =>
          rw [hno3, cond_true, heNum, heDen] at hceil
          have hcop3 := hno3_cop (by simpa [h3b] using hno3)
          exact euler_ceil_contra (has3 := false) h_qpn hchosen_nd hchosen_pf
            (fun h => by cases h) (fun _ => hcop3) hceil
        | false => rw [hno3, cond_false] at hceil; cases hceil
    | false =>
      rw [hceil, cond_false] at hcheck
      cases hfloor :
          Nat.ble (Nat.mul eNum (prodList (p :: ps)))
            (Nat.mul 2 (Nat.mul eDen (prodPredList (p :: ps)))) with
      | true =>
        simp only [Nat.ble_eq, nat_mul_eq] at hfloor
        rw [heNum, heDen] at hfloor
        exact euler_floor_contra h_qpn hchosen_nd hrest_nd hdisj
          (fun q hq => Nat.prime_of_mem_primeFactors (hchosen_pf q hq)) hrest_pr hcov hfloor
      | false =>
        rw [hfloor, cond_false] at hcheck
        cases homega :
            cond has3 (Nat.blt (Nat.add count (p :: ps).length)
                UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && !(memNat 3 (p :: ps)))
                (cond (!has5 && !(memNat 5 (p :: ps)))
                  (Nat.blt (Nat.add count (p :: ps).length)
                    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count (p :: ps).length)
                    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
        | true =>
          have hcard_le : N.primeFactors.card ≤ chosen.length + (p :: ps).length := by
            have hsub : N.primeFactors ⊆ (chosen ++ (p :: ps)).toFinset := fun q hq => by
              rw [List.mem_toFinset, List.mem_append]; exact hcov q hq
            calc N.primeFactors.card
                ≤ (chosen ++ (p :: ps)).toFinset.card := Finset.card_le_card hsub
              _ ≤ (chosen ++ (p :: ps)).length := List.toFinset_card_le _
              _ = chosen.length + (p :: ps).length := List.length_append
          cases h3b : has3 with
          | true =>
            rw [h3b, cond_true] at homega
            simp only [Nat.blt_eq, nat_add_eq,
              UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at homega
            have h7 := qpn_div_3_omega_bound h_qpn (h3_dvd h3b)
            omega
          | false =>
            rw [h3b, cond_false] at homega
            cases hno3 : (!false && !(memNat 3 (p :: ps))) with
            | false => rw [hno3, cond_false] at homega; cases homega
            | true =>
              rw [hno3, cond_true] at homega
              have hcop3 := hno3_cop (by simpa [h3b] using hno3)
              cases hno5 : (!has5 && !(memNat 5 (p :: ps))) with
              | true =>
                rw [hno5, cond_true] at homega
                simp only [Nat.blt_eq, nat_add_eq] at homega
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hno5
                have h5_not_c : 5 ∉ chosen := fun hc => by
                  have := hhas5.mpr hc; rw [hno5.1] at this; cases this
                have h5_not_r : 5 ∉ p :: ps := not_mem_of_memNat_false hno5.2
                have h5_ndvd : ¬ (5 ∣ N) := fun hd => by
                  have h5_pf : 5 ∈ N.primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨by decide, hd, h_qpn.1.ne'⟩
                  rcases hcov 5 h5_pf with hc | hr
                  · exact h5_not_c hc
                  · exact h5_not_r hr
                have hcop15 : N.gcd 15 = 1 := by
                  have h5c : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5_ndvd
                  exact Nat.Coprime.mul_right hcop3 h5c.symm
                have h15 := qpn_coprime_15_omega_bound h_qpn hcop15
                omega
              | false =>
                rw [hno5, cond_false] at homega
                simp only [Nat.blt_eq, nat_add_eq,
                  UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
                have h9 := qpn_coprime_3_omega_ge_9 h_qpn hcop3
                omega
        | false =>
          rw [homega, cond_false] at hcheck
          simp only [Bool.and_eq_true] at hcheck
          have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hrest_nd).1
          have hps_nd : ps.Nodup := (List.nodup_cons.mp hrest_nd).2
          have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hrest_pr q (List.mem_cons_of_mem p hq)
          by_cases hp_in : p ∈ N.primeFactors
          · refine ih hps_nd
              (List.nodup_cons.mpr ⟨hdisj p List.mem_cons_self, hchosen_nd⟩)
              (fun q hq hmem => by
                rcases List.mem_cons.mp hmem with rfl | hc
                · exact hp_not_ps hq
                · exact hdisj q (List.mem_cons_of_mem p hq) hc)
              hps_pr
              (fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hc
                · exact hp_in
                · exact hchosen_pf q hc)
              (fun q hq => by
                rcases hcov q hq with hc | hr
                · exact Or.inl (List.mem_cons_of_mem p hc)
                · rcases List.mem_cons.mp hr with rfl | hps
                  · exact Or.inl List.mem_cons_self
                  · exact Or.inr hps)
              (by
                rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hhas3]
                exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                  fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
              (by
                rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hhas5]
                exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                  fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
              (by simp [hcount])
              (by unfold prodList; simp only [nat_mul_eq, heNum, mul_comm])
              (by unfold prodPredList; simp only [nat_mul_eq, nat_sub_eq, heDen, mul_comm])
              hcheck.1
          · refine ih hps_nd hchosen_nd
              (fun q hq => hdisj q (List.mem_cons_of_mem p hq))
              hps_pr hchosen_pf
              (fun q hq => by
                rcases hcov q hq with hc | hr
                · exact Or.inl hc
                · rcases List.mem_cons.mp hr with rfl | hps
                  · exact absurd hq hp_in
                  · exact Or.inr hps)
              hhas3 hhas5 hcount heNum heDen hcheck.2

/-! ### Part 7: Main Soundness Theorem -/

/-- Pure-kernel soundness theorem for `verifySmoothnessBound`:
    if `verifySmoothnessBound B primes fuel certs = true`, then every quasiperfect
    number `N` has a prime factor `p ≥ B`. -/
@[ualbf_core_theorem]
theorem verifySmoothnessBound_sound (B : ℕ) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SubsetStraddleCert)
    (hcheck : verifySmoothnessBound B primes fuel certs = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  unfold verifySmoothnessBound at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hnd, hpr, hcov_pool⟩ := checkOddPrimePool_sound hcheck.1
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  have hcov : ∀ p ∈ N.primeFactors, p ∈ ([] : List ℕ) ∨ p ∈ primes := fun p hp =>
    Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp) (h_no p hp))
  exact checkSmoothnessDFS_sound h_qpn hnd List.nodup_nil (by simp) hpr (by simp) hcov
    (by simp) (by simp) rfl rfl rfl hcheck.2

end UALBF.QPN.SmoothnessStraddle
