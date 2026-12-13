import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.AbundancyBound
import Quasiperfect.Coprime3Omega9Cert
import Quasiperfect.HagisCohen
import Quasiperfect.HagisCohenCert
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.ValuationOrderCert
/-!
# Soundness Proof for the Pure-Kernel Smoothness-Straddle Verifier

Proves `verifySmoothnessBound_sound` and `verifySmoothnessBoundSharded_sound`,
bridging the zero-Mathlib reflective `Bool` checkers in
`UALBF.QPN.SmoothnessStraddleCore` to unconditional lower bounds on `P^+(N)` for
every quasiperfect number `N`:

```lean
theorem verifySmoothnessBound_sound (B : ℕ) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SubsetStraddleCert)
    (hcheck : verifySmoothnessBound B primes fuel certs = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p

theorem verifySmoothnessBoundSharded_sound (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SubsetStraddleCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSmoothnessSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p
```

Every rule is backed strictly by existing proven Lean 4 theorems:
- Certified 70-prime valuation floors: `ValuationOrderCert.improvedPrimeFloorTable_sound`,
  `ValuationOrderCert.improvedPrimeFloorTable_valid`
- Partitioned Euler ceilings: `AbundancyBound.qpn_totient_bound_div_3`,
  `AbundancyBound.qpn_totient_bound_coprime_3`, `AbundancyBound.prefix_euler_prod_le_totient_ratio`
- Omega lower bounds: `HagisCohen.qpn_div_3_omega_bound`,
  `HagisCohen.qpn_coprime_3_omega_ge_9`, `PrasadSunitha.qpn_coprime_15_omega_bound`
- Internal straddling & relational exclusions: `Valuation.val_3_ge_4`, `Valuation.val_3_mod_12`,
  `Valuation.val_3_ge_6_of_div_33`, `Valuation.val_7_ge_4_of_div_19`
- Local exponent filters: `Valuation.qpn_exp_mod8_3`, `Valuation.qpn_exp_mod8_5`,
  `Valuation.qpn_exp_mod8_1`, `Valuation.qpn_exp_mod3_rule`, `Valuation.val_ge_6_of_mod8_5`,
  `HagisCohen.qpn_exp_ne_of_coprime`, `HagisCohen.qpn_exp_ne_of_cattaneo`
- Early overflow & straddling leaves: `HagisCohen.qpn_abundant_contra`,
  `HagisCohen.sigma_pp_mono`, `HagisCohen.sigma_pp_lt_euler`, `HagisCohen.sigma_split`

Zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessStraddle

open UALBF
open UALBF.Pure.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Soundness of Pure-Kernel Primality, Compositeness, and Fast Sigma -/

lemma not_prime_of_isComposite {n : ℕ} (h : isComposite n = true) : ¬ n.Prime :=
  UALBF.Pure.ReflectivePrimitives.not_prime_of_isComposite h

lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : q.Prime :=
  UALBF.Pure.ReflectivePrimitives.prime_of_isPrimeBool h

private lemma sigma_prime_pow_mul_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [sigma_pp_eq_geom hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow_ge : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have hmul : p ^ (e + 1) * (p - 1) = p ^ (e + 2) - p ^ (e + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [hmul]
    have hle : p ^ (e + 1) ≤ p ^ (e + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have he2 : e + 1 + 1 = e + 2 := by omega
    rw [he2]
    omega

private lemma sigmaPPFast_eq_sigma {p e : ℕ} (hp : p.Prime) :
    sigmaPPFast p e = sigma (p ^ e) := by
  unfold sigmaPPFast
  simp only [nat_div_eq, nat_sub_eq, nat_pow_eq, nat_add_eq]
  have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [← sigma_prime_pow_mul_pred hp e, Nat.mul_div_cancel _ hpm1]

private lemma sigmaPPFast_mul_eq_sigma {p e : ℕ} (hp : p.Prime) :
    Nat.div (Nat.sub (Nat.mul (Nat.pow p e) p) 1) (Nat.sub p 1) = sigma (p ^ e) := by
  simp only [nat_div_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq]
  rw [← pow_succ]
  have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [← sigma_prime_pow_mul_pred hp e, Nat.mul_div_cancel _ hpm1]

/-! ### Part 2: Pool Completeness Soundness -/

private lemma mem_of_memNat {x : ℕ} {xs : List ℕ} (h : memNat x xs = true) : x ∈ xs :=
  UALBF.Pure.ReflectivePrimitives.memNat_iff.mp h

private lemma strictlyIncreasing_props {lo : ℕ} {xs : List ℕ}
    (h : isStrictlyIncreasingFrom lo xs = true) :
    xs.Nodup ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo < x := by
  induction xs generalizing lo with
  | nil => exact ⟨List.nodup_nil, List.Pairwise.nil, by simp⟩
  | cons p ps ih =>
    unfold isStrictlyIncreasingFrom at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hnodup, hpw, hgt⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hp => by have := hgt p hp; omega, hnodup⟩,
      List.pairwise_cons.mpr ⟨hgt, hpw⟩, ?_⟩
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
    primes.Pairwise (· < ·) ∧
    (∀ p ∈ primes, p.Prime) ∧
    (∀ p : ℕ, p.Prime → p % 2 = 1 → p < B → p ∈ primes) := by
  unfold checkOddPrimePool at h
  simp only [Bool.and_eq_true, nat_div_eq, nat_sub_eq] at h
  obtain ⟨hnodup, hpw, _⟩ := strictlyIncreasing_props h.1.1
  have hpr := allOddPrimesLt_sound h.1.2
  refine ⟨hnodup, hpw, fun p hp => (hpr p hp).1, ?_⟩
  intro p hp hp_odd hp_lt
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt_bound : p < 3 + 2 * ((B - 2) / 2) := by omega
  exact allOddCoveredAux_sound (by decide) h.2 p hp hp_odd hp_ge3 hlt_bound

/-! ### Part 3: Certified Valuation Floors Soundness (`ValuationOrderCert`) -/

private lemma checkFloorTable_mem {table : List PrimeFloorEntry}
    (h : checkFloorTable table = true) :
    ∀ e ∈ table, checkPrimeFloor e = true := by
  induction table with
  | nil => simp
  | cons hd tl ih =>
    unfold checkFloorTable at h
    rw [Pure.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hhd
      · exact ih h e htl
    · cases h

private lemma checkPrimeFloor_even {e : PrimeFloorEntry} (h : checkPrimeFloor e = true) :
    2 ∣ e.floor := by
  unfold checkPrimeFloor at h
  cases h1 : ValuationOrder.isPrimeSmall e.p <;> rw [h1] at h
  · simp at h
  · simp only [cond_true] at h
    cases h2 : Nat.beq (Nat.mod e.p 2) 1 <;> rw [h2] at h
    · simp at h
    · simp only [cond_true] at h
      cases h3 : Nat.ble 2 e.floor <;> rw [h3] at h
      · simp at h
      · simp only [cond_true] at h
        cases h4 : Nat.beq (Nat.mod e.floor 2) 0 <;> rw [h4] at h
        · simp at h
        · rw [Nat.beq_eq, nat_mod_eq] at h4
          exact Nat.dvd_of_mod_eq_zero h4

private lemma lookupImprovedFloorAux_spec (p : ℕ) :
    ∀ table : List PrimeFloorEntry,
      lookupImprovedFloorAux p table = 2 ∨
      ∃ e ∈ table, e.p = p ∧ e.floor = lookupImprovedFloorAux p table
  | [] => Or.inl rfl
  | e :: rest => by
    unfold lookupImprovedFloorAux
    cases h1 : Nat.beq e.p p with
    | true =>
      simp only [cond_true]
      exact Or.inr ⟨e, List.mem_cons_self, Nat.beq_eq.mp h1, rfl⟩
    | false =>
      simp only [cond_false]
      cases h2 : Nat.blt p e.p with
      | true => exact Or.inl rfl
      | false =>
        simp only [cond_false]
        rcases lookupImprovedFloorAux_spec p rest with htwo | ⟨e', hmem, hep, hef⟩
        · exact Or.inl htwo
        · exact Or.inr ⟨e', List.mem_cons_of_mem e hmem, hep, hef⟩

private lemma lookupImprovedFloor_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    lookupImprovedFloor p ≤ N.factorization p ∧ 2 ∣ lookupImprovedFloor p := by
  unfold lookupImprovedFloor
  rcases lookupImprovedFloorAux_spec p improvedPrimeFloorTable with htwo | ⟨e, hmem, hep, hef⟩
  · rw [htwo]
    exact ⟨qpn_factorization_ge_two h_qpn hp, dvd_refl 2⟩
  · rw [← hef]
    have hle : e.floor ≤ N.factorization p := by
      rw [← hep]
      exact improvedPrimeFloorTable_sound e hmem h_qpn (hep.symm ▸ hp)
    have hev : 2 ∣ e.floor :=
      checkPrimeFloor_even (checkFloorTable_mem improvedPrimeFloorTable_valid e hmem)
    exact ⟨hle, hev⟩

private lemma minExpFor_sound {N p : ℕ} {has3 : Bool}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N) :
    minExpFor has3 p ≤ N.factorization p ∧ 2 ∣ minExpFor has3 p := by
  unfold minExpFor
  obtain ⟨hf0_le, hf0_ev⟩ := lookupImprovedFloor_sound h_qpn hp
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  dsimp only
  have hmf :
      let m8 := Nat.mod p 8
      let mf :=
        cond (Nat.beq m8 5) 6
          (cond (Nat.beq m8 1 && has3 && Nat.beq (Nat.mod p 3) 1) 8
            (cond (Nat.beq m8 3 || (has3 && Nat.beq (Nat.mod p 3) 1)) 4 2))
      mf ≤ N.factorization p ∧ 2 ∣ mf := by
    dsimp only
    cases hm5 : Nat.beq (Nat.mod p 8) 5 with
    | true =>
      simp only [cond_true]
      rw [Nat.beq_eq, nat_mod_eq] at hm5
      exact ⟨val_ge_6_of_mod8_5 h_qpn hp hm5, by decide⟩
    | false =>
      simp only [cond_false]
      cases hm1 : (Nat.beq (Nat.mod p 8) 1 && has3 && Nat.beq (Nat.mod p 3) 1) with
      | true =>
        simp only [cond_true]
        simp only [Bool.and_eq_true, Nat.beq_eq, nat_mod_eq] at hm1
        have h8 := qpn_exp_mod8_1 h_qpn hp hm1.1.1
        have hmod3 := qpn_exp_mod3_rule h_qpn (h3 hm1.1.2) hp hm1.2
        exact ⟨by omega, by decide⟩
      | false =>
        simp only [cond_false]
        cases hm34 : (Nat.beq (Nat.mod p 8) 3 || (has3 && Nat.beq (Nat.mod p 3) 1)) with
        | true =>
          simp only [cond_true]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, nat_mod_eq] at hm34
          rcases hm34 with h83 | ⟨h3t, hp3⟩
          · have h4 := qpn_exp_mod8_3 h_qpn hp h83
            exact ⟨by omega, by decide⟩
          · have hmod3 := qpn_exp_mod3_rule h_qpn (h3 h3t) hp hp3
            exact ⟨by omega, by decide⟩
        | false =>
          simp only [cond_false]
          exact ⟨hge2, dvd_refl 2⟩
  cases Nat.ble (lookupImprovedFloor p) _ with
  | true => exact hmf
  | false => exact ⟨hf0_le, hf0_ev⟩

/-! ### Part 4: Exact Arithmetic & ValidEntries Invariants -/

private lemma prodList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodList xs = ∏ p ∈ xs.toFinset, p := by
  induction xs with
  | nil => simp [Pure.ReflectivePrimitives.prodList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [Pure.ReflectivePrimitives.prodList, nat_mul_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot)]
    exact congrArg (p * ·) (ih hnd)

private lemma prodPredList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodPredList xs = ∏ p ∈ xs.toFinset, (p - 1) := by
  induction xs with
  | nil => simp [Pure.ReflectivePrimitives.prodPredList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [Pure.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot)]
    exact congrArg ((p - 1) * ·) (ih hnd)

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
  nodup : (entries.map (·.p)).Nodup
  mem_pf : ∀ ent ∈ entries, ent.p ∈ N.primeFactors
  exp_le : ∀ ent ∈ entries, ent.e ≤ N.factorization ent.p
  exp_even : ∀ ent ∈ entries, 2 ∣ ent.e
  fixed_eq : ∀ ent ∈ entries, ent.fixed = true → N.factorization ent.p = ent.e

private def ValidEntries.toShared {N : ℕ} {entries : List Entry}
    (hv : ValidEntries N entries) :
    UALBF.QPN.ReflectiveCertSoundness.ValidEntries N entries :=
  ⟨hv.nodup, fun x hx => ⟨hv.mem_pf x hx, hv.exp_le x hx, hv.fixed_eq x hx⟩⟩

private lemma lNumOfFast_eq {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    lNumOfFast entries = lNumOf entries := by
  induction entries with
  | nil => rfl
  | cons ent rest ih =>
    have hp : ent.p.Prime := Nat.prime_of_mem_primeFactors (hv.mem_pf ent (by simp))
    have hv' : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (by simp [he])
      exp_le := fun e he => hv.exp_le e (by simp [he])
      fixed_eq := fun e he hf => hv.fixed_eq e (by simp [he]) hf
      exp_even := fun e he => hv.exp_even e (by simp [he])
    }
    simp only [lNumOfFast, lNumOf, UALBF.QPN.ReflectiveCertCore.lNumOf, nat_mul_eq,
      sigmaPPFast_eq_sigma hp, UALBF.Pure.ReflectivePrimitives.sigmaPP_eq_sigma hp, ih hv']

private lemma uNumOfFast_eq {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    uNumOfFast entries = uNumOf entries := by
  induction entries with
  | nil => rfl
  | cons ent rest ih =>
    have hp : ent.p.Prime := Nat.prime_of_mem_primeFactors (hv.mem_pf ent (by simp))
    have hv' : ValidEntries N rest := {
      nodup := (List.nodup_cons.mp hv.nodup).2
      mem_pf := fun e he => hv.mem_pf e (by simp [he])
      exp_le := fun e he => hv.exp_le e (by simp [he])
      fixed_eq := fun e he hf => hv.fixed_eq e (by simp [he]) hf
      exp_even := fun e he => hv.exp_even e (by simp [he])
    }
    simp only [uNumOfFast, uNumOf, UALBF.QPN.ReflectiveCertCore.uNumOf, nat_mul_eq,
      sigmaPPFast_eq_sigma hp, UALBF.Pure.ReflectivePrimitives.sigmaPP_eq_sigma hp, ih hv']

private lemma lNumOf_lDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    lNumOf entries * prodPow N (entries.map (·.p)).toFinset ≤
      lDenOf entries * prodSigma N (entries.map (·.p)).toFinset :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.2.1

private lemma uDenOf_pos {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    0 < uDenOf entries :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.1

private lemma prodSigma_uDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    prodSigma N (entries.map (·.p)).toFinset * uDenOf entries ≤
      prodPow N (entries.map (·.p)).toFinset * uNumOf entries :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.2.2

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
      rw [← sigmaPPFast_eq_sigma hp_prime]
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
      rw [← sigmaPPFast_eq_sigma hp_prime]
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
    (updateEntry idx e' f' entries).map (·.p) = entries.map (·.p) := by
  induction entries generalizing idx with
  | nil => simp [ReflectiveCertCore.updateEntry]
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i =>
      simp only [ReflectiveCertCore.updateEntry, List.map_cons]
      exact congrArg (x.p :: ·) ih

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
        simp only [ReflectiveCertCore.updateEntry, List.mem_cons] at hx
        rcases hx with rfl | hxa
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem a hxa)
      | succ i =>
        intro x hx
        simp only [ReflectiveCertCore.updateEntry, List.mem_cons] at hx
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
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors)
    (hcheck : checkStraddle has3 primesInS entries fuel t = true) :
    False := by
  induction fuel generalizing entries t with
  | zero => simp [checkStraddle] at hcheck
  | succ fuel ih =>
    cases t with
    | starve =>
      unfold checkStraddle at hcheck
      rw [uNumOfFast_eq hv] at hcheck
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
      rw [lNumOfFast_eq hv] at hcheck
      simp only [Nat.blt_eq, nat_add_eq, nat_mul_eq] at hcheck
      have hT : (entries.map (·.p)).toFinset ⊆ N.primeFactors := by rw [hfull]
      have hlo := lNumOf_lDenOf_le hv
      have hpMin : lDenOf entries ≤ N := by
        have h1 := (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.1
        rw [hfull, prodPow_full h_qpn.1.ne'] at h1
        exact h1
      have hlD_pos : 0 < lDenOf entries := by
        by_contra h0
        have hzd : lDenOf entries = 0 := by omega
        rw [hzd, zero_mul] at hlo
        have hpp_pos : 0 < prodPow N (entries.map (·.p)).toFinset := prodPow_pos _ hT
        have hzn : lNumOf entries = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hlo) with h | h
          · exact h
          · omega
        omega
      have h1 : 2 * lDenOf entries < lNumOf entries := by omega
      have h2 : lDenOf entries < (lNumOf entries - 2 * lDenOf entries) * lDenOf entries := by
        have hge2 : 2 ≤ lNumOf entries - 2 * lDenOf entries := by omega
        calc lDenOf entries
            < 2 * lDenOf entries := by omega
          _ ≤ (lNumOf entries - 2 * lDenOf entries) * lDenOf entries :=
              Nat.mul_le_mul_right _ hge2
      exact qpn_abundant_contra h_qpn hT hlo hpMin h1 h2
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
            have hfull_lo : (updateEntry idx ent.e true entries |>.map (·.p)).toFinset =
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
            have hfull_hi : (updateEntry idx nextE false entries |>.map (·.p)).toFinset =
                N.primeFactors := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2

private lemma buildInitEntries_sound {N : ℕ} {has3 v3Fixed4 v7Fixed2 : Bool}
    {primesInS ps : List ℕ} {initExps : List (ℕ × List ExpWitness)} {entries : List Entry}
    (h_qpn : IsQuasiperfect N)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hps_nodup : ps.Nodup)
    (hps_pf : ∀ p ∈ ps, p ∈ N.primeFactors)
    (hv3 : 3 ∈ ps → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                    (v3Fixed4 = false → 12 ≤ N.factorization 3))
    (hv7 : 7 ∈ ps → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                   (v7Fixed2 = false → 4 ≤ N.factorization 7))
    (hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 primesInS ps initExps = some entries) :
    ValidEntries N entries ∧ entries.map (·.p) = ps := by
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
      dsimp only at hbuild
      have hp_pf : p ∈ N.primeFactors := hps_pf p List.mem_cons_self
      -- Analyze entryOpt
      set entryOpt : Option Entry :=
        cond (Nat.beq p 3)
          (cond v3Fixed4
            (cond (Nat.beq e0 4 && wits.isEmpty)
              (some { p := 3, e := 4, fixed := true }) none)
            (cond (Nat.ble 12 e0 && checkExpGap has3 primesInS 3 12 e0 wits)
              (some { p := 3, e := e0, fixed := false }) none))
          (cond (Nat.beq p 7 && !has3)
            (cond v7Fixed2
              (cond (Nat.beq e0 2 && wits.isEmpty)
                (some { p := 7, e := 2, fixed := true }) none)
              (cond (Nat.ble 4 e0 && checkExpGap has3 primesInS 7 4 e0 wits)
                (some { p := 7, e := e0, fixed := false }) none))
            (let baseE := minExpFor has3 p
             cond (Nat.ble baseE e0 && checkExpGap has3 primesInS p baseE e0 wits)
               (some { p := p, e := e0, fixed := false }) none)) with hentOpt_def
      cases hentOpt : entryOpt with
      | none => rw [hentOpt] at hbuild; cases hbuild
      | some ent =>
        rw [hentOpt] at hbuild
        cases hrec : buildInitEntries has3 v3Fixed4 v7Fixed2 primesInS ps ws with
        | none => rw [hrec] at hbuild; cases hbuild
        | some rest =>
          rw [hrec] at hbuild
          simp only [Option.some.injEq] at hbuild
          subst hbuild
          obtain ⟨hv_rest, hmap_rest⟩ :=
            ih (List.nodup_cons.mp hps_nodup).2
               (fun q hq => hps_pf q (List.mem_cons_of_mem p hq))
               (fun h3m => hv3 (List.mem_cons_of_mem p h3m))
               (fun h7m => hv7 (List.mem_cons_of_mem p h7m))
               hrec
          have hent_props : ent.p = p ∧ ent.e ≤ N.factorization p ∧ 2 ∣ ent.e ∧
              (ent.fixed = true → N.factorization p = ent.e) := by
            rw [hentOpt_def] at hentOpt
            cases hp3 : Nat.beq p 3 with
            | true =>
              have hp_eq : p = 3 := Nat.beq_eq.mp hp3
              subst hp_eq
              rw [hp3, cond_true] at hentOpt
              have hv3_self := hv3 List.mem_cons_self
              cases hv3f : v3Fixed4 with
              | true =>
                rw [hv3f, cond_true] at hentOpt
                cases hc : (Nat.beq e0 4 && wits.isEmpty) with
                | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                | true =>
                  rw [hc, cond_true, Option.some.injEq] at hentOpt
                  subst hentOpt
                  have h4 := hv3_self.1 hv3f
                  exact ⟨rfl, by dsimp only; omega, by decide, fun _ => h4⟩
              | false =>
                rw [hv3f, cond_false] at hentOpt
                cases hc : (Nat.ble 12 e0 && checkExpGap has3 primesInS 3 12 e0 wits) with
                | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                | true =>
                  rw [hc, cond_true, Option.some.injEq] at hentOpt
                  subst hentOpt
                  simp only [Bool.and_eq_true] at hc
                  have h12 := hv3_self.2 hv3f
                  obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h12 h3 hS hc.2
                  exact ⟨rfl, hle, hev, fun h => by cases h⟩
            | false =>
              rw [hp3, cond_false] at hentOpt
              cases hp7 : (Nat.beq p 7 && !has3) with
              | true =>
                rw [hp7, cond_true] at hentOpt
                simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7
                rcases hp7 with ⟨rfl, hno3⟩
                have hv7_self := hv7 List.mem_cons_self hno3
                cases hv7f : v7Fixed2 with
                | true =>
                  rw [hv7f, cond_true] at hentOpt
                  cases hc : (Nat.beq e0 2 && wits.isEmpty) with
                  | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                  | true =>
                    rw [hc, cond_true, Option.some.injEq] at hentOpt
                    subst hentOpt
                    have h2 := hv7_self.1 hv7f
                    exact ⟨rfl, by dsimp only; omega, dvd_refl 2, fun _ => h2⟩
                | false =>
                  rw [hv7f, cond_false] at hentOpt
                  cases hc : (Nat.ble 4 e0 && checkExpGap has3 primesInS 7 4 e0 wits) with
                  | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                  | true =>
                    rw [hc, cond_true, Option.some.injEq] at hentOpt
                    subst hentOpt
                    simp only [Bool.and_eq_true] at hc
                    have h4 := hv7_self.2 hv7f
                    obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h4 h3 hS hc.2
                    exact ⟨rfl, hle, hev, fun h => by cases h⟩
              | false =>
                rw [hp7, cond_false] at hentOpt
                dsimp only at hentOpt
                cases hc : (Nat.ble (minExpFor has3 p) e0 &&
                    checkExpGap has3 primesInS p (minExpFor has3 p) e0 wits) with
                | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                | true =>
                  rw [hc, cond_true, Option.some.injEq] at hentOpt
                  subst hentOpt
                  simp only [Bool.and_eq_true] at hc
                  obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_qpn hp_pf h3
                  obtain ⟨hle, hev⟩ :=
                    checkExpGap_sound h_qpn hp_pf hbase_ev hbase_le h3 hS hc.2
                  exact ⟨rfl, hle, hev, fun h => by cases h⟩
          obtain ⟨hent_p, hent_le, hent_ev, hent_fix⟩ := hent_props
          refine ⟨{
            nodup := by
              simp only [List.map_cons, hent_p, hmap_rest]
              exact hps_nodup
            mem_pf := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hp_pf
              · exact hv_rest.mem_pf x hx'
            exp_le := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hent_le
              · exact hv_rest.exp_le x hx'
            exp_even := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hent_ev
              · exact hv_rest.exp_even x hx'
            fixed_eq := fun x hx hfix => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hent_fix hfix
              · exact hv_rest.fixed_eq x hx' hfix
          }, by simp only [List.map_cons, hent_p, hmap_rest]⟩

/-! ### Part 6: Upgraded Reflective DFS & Skeleton Soundness -/

private lemma euler_floor_contra {N uNum uDen : ℕ} {chosen rest : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hrest_nd : rest.Nodup)
    (hdisj : ∀ p ∈ rest, p ∉ chosen)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hu_pos : 0 < uDen)
    (hu_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum)
    (hfloor : uNum * prodList rest ≤ 2 * (uDen * prodPredList rest)) :
    False := by
  have hsub_c : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hsub_r : N.primeFactors \ chosen.toFinset ⊆ rest.toFinset := by
    intro p hp
    rw [Finset.mem_sdiff, List.mem_toFinset] at hp
    rw [List.mem_toFinset]
    exact (hcov p hp.1).resolve_left hp.2
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have htail_euler :
      prodSigma N (N.primeFactors \ chosen.toFinset) * prodPredList rest ≤
      prodPow N (N.primeFactors \ chosen.toFinset) * prodList rest := by
    rw [prodList_eq_finset hrest_nd, prodPredList_eq_finset hrest_nd]
    have h1 := qpn_tail_prod_euler (N := N) (T := chosen.toFinset)
    have h2 : (∏ p ∈ rest.toFinset \ (N.primeFactors \ chosen.toFinset), (p - 1)) ≤
        (∏ p ∈ rest.toFinset \ (N.primeFactors \ chosen.toFinset), p) := by
      apply Finset.prod_le_prod'
      intro p _
      omega
    rw [← Finset.prod_sdiff hsub_r, ← Finset.prod_sdiff hsub_r]
    have hmul := Nat.mul_le_mul h1 h2
    linarith
  have hcomb : sigma N * (uDen * prodPredList rest) ≤ N * (uNum * prodList rest) := by
    rw [sigma_split hN_ne hsub_c]
    have hps := prodPow_split hN_ne hsub_c
    have hmul := Nat.mul_le_mul hu_bound htail_euler
    calc prodSigma N chosen.toFinset * prodSigma N (N.primeFactors \ chosen.toFinset) *
          (uDen * prodPredList rest)
        = (prodSigma N chosen.toFinset * uDen) *
          (prodSigma N (N.primeFactors \ chosen.toFinset) * prodPredList rest) := by ring
      _ ≤ (prodPow N chosen.toFinset * uNum) *
          (prodPow N (N.primeFactors \ chosen.toFinset) * prodList rest) := hmul
      _ = (prodPow N chosen.toFinset * prodPow N (N.primeFactors \ chosen.toFinset)) *
          (uNum * prodList rest) := by ring
      _ = N * (uNum * prodList rest) := by rw [← hps]
  rw [h_qpn.2] at hcomb
  have hpos : 0 < uDen * prodPredList rest :=
    Nat.mul_pos hu_pos (Pure.ReflectivePrimitives.prodPredList_pos (fun q hq => (hrest_pr q hq).two_le))
  have _ := hchosen_nd
  have _ := hdisj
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
    exact_mod_cast Pure.ReflectivePrimitives.prodPredList_pos (fun q hq => (hpr q hq).two_le)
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

private lemma early_overflow_contra {N lNum lDen : ℕ} {chosen : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hl_den_le : lDen ≤ prodPow N chosen.toFinset)
    (hl_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset)
    (hovf : isEarlyOverflow lNum lDen = true) :
    False := by
  unfold isEarlyOverflow at hovf
  simp only [Nat.blt_eq, nat_add_eq, nat_mul_eq] at hovf
  have hsub : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hlD_pos : 0 < lDen := by
    by_contra h0
    have hzd : lDen = 0 := by omega
    rw [hzd, zero_mul] at hl_bound
    have hpp_pos : 0 < prodPow N chosen.toFinset := prodPow_pos _ hsub
    have hzn : lNum = 0 := by
      rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hl_bound) with h | h
      · exact h
      · omega
    omega
  have hlDen_le_N : lDen ≤ N := by
    have hsplit := prodPow_split h_qpn.1.ne' hsub
    have hpos : 0 < prodPow N (N.primeFactors \ chosen.toFinset) :=
      prodPow_pos _ Finset.sdiff_subset
    have hle : prodPow N chosen.toFinset ≤ N := by
      calc prodPow N chosen.toFinset
          = prodPow N chosen.toFinset * 1 := (mul_one _).symm
        _ ≤ prodPow N chosen.toFinset * prodPow N (N.primeFactors \ chosen.toFinset) :=
            Nat.mul_le_mul_left _ hpos
        _ = N := hsplit.symm
    exact le_trans hl_den_le hle
  have h1 : 2 * lDen < lNum := by omega
  have h2 : lDen < (lNum - 2 * lDen) * lDen := by
    have hge2 : 2 ≤ lNum - 2 * lDen := by omega
    calc lDen
        < 2 * lDen := by omega
      _ ≤ (lNum - 2 * lDen) * lDen := Nat.mul_le_mul_right _ hge2
  exact qpn_abundant_contra h_qpn hsub hl_bound hlDen_le_N h1 h2

/-- Bundled soundness invariant for a DFS / skeleton state relative to a quasiperfect `N`. -/
private structure ValidDFSState (N : ℕ)
    (rest : List ℕ) (sufNum sufDen remLen : ℕ) (chosen : List ℕ)
    (has3 has5 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen : ℕ) : Prop where
  rest_nd : rest.Nodup
  rest_pw : rest.Pairwise (· < ·)
  chosen_nd : chosen.Nodup
  chosen_lt_rest : ∀ c ∈ chosen, ∀ r ∈ rest, c < r
  disj : ∀ p ∈ rest, p ∉ chosen
  rest_pr : ∀ p ∈ rest, p.Prime
  chosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors
  cov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest
  has3_iff : has3 = true ↔ 3 ∈ chosen
  has5_iff : has5 = true ↔ 5 ∈ chosen
  v3_spec : 3 ∈ chosen → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                         (v3Fixed4 = false → 12 ≤ N.factorization 3)
  v7_spec : 7 ∈ chosen → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                        (v7Fixed2 = false → 4 ≤ N.factorization 7)
  v3f_has3 : v3Fixed4 = true → 3 ∈ chosen
  v7f_has7 : v7Fixed2 = true → 7 ∈ chosen ∧ has3 = false
  count_eq : count = chosen.length
  eNum_eq : eNum = prodList chosen
  eDen_eq : eDen = prodPredList chosen
  sufNum_eq : sufNum = prodList rest
  sufDen_eq : sufDen = prodPredList rest
  remLen_eq : remLen = rest.length
  uDen_pos : 0 < uDen
  u_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum
  lDen_le : lDen ≤ prodPow N chosen.toFinset
  l_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset

private lemma not_mem_of_lt_head {q p : ℕ} {ps : List ℕ}
    (hpw : (p :: ps).Pairwise (· < ·)) (hlt : q < p) : q ∉ p :: ps := by
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hps
  · omega
  · have := (List.pairwise_cons.mp hpw).1 q hps
    omega

private lemma coprime_of_not_mem_rest_chosen {N q : ℕ} {rest chosen : List ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hnc : q ∉ chosen) (hnr : q ∉ rest) :
    Nat.Coprime N q := by
  have hndvd : ¬ (q ∣ N) := fun hd => by
    have hq_pf : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, h_qpn.1.ne'⟩
    rcases hcov q hq_pf with hc | hr
    · exact hnc hc
    · exact hnr hr
  exact ((hq.coprime_iff_not_dvd).mpr hndvd).symm

/-- Shared pruning contradiction helper used by both `checkSmoothnessDFS_sound` and
    `checkSmoothnessSkeletonAux_sound`. -/
private lemma dfs_pruning_contra {N : ℕ}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidDFSState N rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let ceilP := cond has3 (isEulerCeilingExceeded true eNum eDen)
                   (cond no3 (isEulerCeilingExceeded false eNum eDen) false)
    let floorP := Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))
    let maxCount := Nat.add count remLen
    let omegaP := cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
                    (cond no3
                      (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                        (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                      false)
    let ovfP := isEarlyOverflow lNum lDen
    (ceilP = true ∨ floorP = true ∨ omegaP = true ∨ ovfP = true) → False := by
  intro no3 no5 ceilP floorP maxCount omegaP ovfP hpruned
  have h3_dvd : has3 = true → 3 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
  have hno3_cop : no3 = true → N.gcd 3 = 1 := fun h => by
    change (!has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p) = true at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h3_not_c : 3 ∉ chosen := fun hc => by
      have := hv.has3_iff.mpr hc; rw [h.1] at this; cases this
    have h3_not_r : 3 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 3 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact (coprime_of_not_mem_rest_chosen h_qpn Nat.prime_three hv.cov h3_not_c h3_not_r).gcd_eq_one
  rcases hpruned with hceil | hfloor | homega | hovf
  · -- 1. Euler ceiling
    change cond has3 (isEulerCeilingExceeded true eNum eDen)
      (cond no3 (isEulerCeilingExceeded false eNum eDen) false) = true at hceil
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
      exact euler_ceil_contra (has3 := true) h_qpn hv.chosen_nd hv.chosen_pf
        (fun _ => h3_dvd h3b) (fun h => by cases h) hceil
    | false =>
      rw [h3b, cond_false] at hceil
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at hceil; cases hceil
      | true =>
        rw [hn3, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
        exact euler_ceil_contra (has3 := false) h_qpn hv.chosen_nd hv.chosen_pf
          (fun h => by cases h) (fun _ => hno3_cop hn3) hceil
  · -- 2. Euler floor
    change Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) = true at hfloor
    simp only [Nat.ble_eq, nat_mul_eq] at hfloor
    rw [hv.sufNum_eq, hv.sufDen_eq] at hfloor
    exact euler_floor_contra h_qpn hv.chosen_nd hv.rest_nd hv.disj hv.rest_pr hv.chosen_pf
      hv.cov hv.uDen_pos hv.u_bound hfloor
  · -- 3. Omega lower bounds
    have hcard_le : N.primeFactors.card ≤ chosen.length + rest.length := by
      have hsub : N.primeFactors ⊆ (chosen ++ rest).toFinset := fun q hq => by
        rw [List.mem_toFinset, List.mem_append]; exact hv.cov q hq
      calc N.primeFactors.card
          ≤ (chosen ++ rest).toFinset.card := Finset.card_le_card hsub
        _ ≤ (chosen ++ rest).length := List.toFinset_card_le _
        _ = chosen.length + rest.length := List.length_append
    change cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
      (cond no3
        (cond no5 (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
          (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
        false) = true at homega
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true] at homega
      simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
        UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at homega
      have h7 := qpn_div_3_omega_bound h_qpn (h3_dvd h3b)
      omega
    | false =>
      rw [h3b, cond_false] at homega
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at homega; cases homega
      | true =>
        rw [hn3, cond_true] at homega
        have hcop3 := hno3_cop hn3
        cases hn5 : no5 with
        | true =>
          rw [hn5, cond_true] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at homega
          dsimp only [no5] at hn5
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn5
          have h5_not_c : 5 ∉ chosen := fun hc => by
            have := hv.has5_iff.mpr hc; rw [hn5.1] at this; cases this
          have h5_not_r : 5 ∉ rest := by
            cases rest with
            | nil => simp
            | cons p ps =>
              have hlt : 5 < p := Nat.blt_eq.mp hn5.2
              exact not_mem_of_lt_head hv.rest_pw hlt
          have h5c : Nat.Coprime N 5 :=
            coprime_of_not_mem_rest_chosen h_qpn (by decide) hv.cov h5_not_c h5_not_r
          have hcop15 : N.gcd 15 = 1 :=
            (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3) h5c).gcd_eq_one
          have h15 := qpn_coprime_15_omega_bound h_qpn hcop15
          omega
        | false =>
          rw [hn5, cond_false] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
            UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
          have h9 := qpn_coprime_3_omega_ge_9 h_qpn hcop3
          omega
  · -- 4. Early lower-bound overflow
    exact early_overflow_contra h_qpn hv.chosen_pf hv.lDen_le hv.l_bound hovf

/-- Step helper: updates `ValidDFSState` when excluding `p` (when `p ∉ N.primeFactors`). -/
private lemma validDFSState_exclude {N p : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidDFSState N (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_not : p ∉ N.primeFactors) :
    ValidDFSState N ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      chosen has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := hv.chosen_nd
    chosen_lt_rest := fun c hc r hr => hv.chosen_lt_rest c hc r (List.mem_cons_of_mem p hr)
    disj := fun q hq => hv.disj q (List.mem_cons_of_mem p hq)
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := hv.chosen_pf
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl hc
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact absurd hq hp_not
        · exact Or.inr hps
    has3_iff := hv.has3_iff
    has5_iff := hv.has5_iff
    v3_spec := hv.v3_spec
    v7_spec := hv.v7_spec
    v3f_has3 := hv.v3f_has3
    v7f_has7 := hv.v7f_has7
    count_eq := hv.count_eq
    eNum_eq := hv.eNum_eq
    eDen_eq := hv.eDen_eq
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [Pure.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [Pure.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := hv.uDen_pos
    u_bound := hv.u_bound
    lDen_le := hv.lDen_le
    l_bound := hv.l_bound
  }

/-- Generic include step for `p ∈ N.primeFactors` with supplied upper/lower factors. -/
private lemma validDFSState_include_gen {N p uP uQ lP lQ : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 has3' has5' v3Fixed4' v7Fixed2' : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidDFSState N (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_in : p ∈ N.primeFactors)
    (hhas3' : has3' = true ↔ 3 ∈ p :: chosen)
    (hhas5' : has5' = true ↔ 5 ∈ p :: chosen)
    (hv3' : 3 ∈ p :: chosen → (v3Fixed4' = true → N.factorization 3 = 4) ∧
                              (v3Fixed4' = false → 12 ≤ N.factorization 3))
    (hv7' : 7 ∈ p :: chosen → has3' = false → (v7Fixed2' = true → N.factorization 7 = 2) ∧
                                              (v7Fixed2' = false → 4 ≤ N.factorization 7))
    (hv3f' : v3Fixed4' = true → 3 ∈ p :: chosen)
    (hv7f' : v7Fixed2' = true → 7 ∈ p :: chosen ∧ has3' = false)
    (huQ_pos : 0 < uQ)
    (hu_step : sigma (p ^ N.factorization p) * uQ ≤ p ^ N.factorization p * uP)
    (hlQ_le : lQ ≤ p ^ N.factorization p)
    (hl_step : lP * p ^ N.factorization p ≤ lQ * sigma (p ^ N.factorization p)) :
    ValidDFSState N ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      (p :: chosen) has3' has5' v3Fixed4' v7Fixed2'
      (Nat.add count 1) (Nat.mul eNum p) (Nat.mul eDen (Nat.sub p 1))
      (Nat.mul uNum uP) (Nat.mul uDen uQ) (Nat.mul lNum lP) (Nat.mul lDen lQ) := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_not_fin : p ∉ chosen.toFinset := by simpa [List.mem_toFinset] using hp_not_c
  have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hv.rest_nd).1
  have hP_ins : prodPow N (p :: chosen).toFinset =
      p ^ N.factorization p * prodPow N chosen.toFinset := by
    simp only [List.toFinset_cons, prodPow, Finset.prod_insert hp_not_fin]
  have hS_ins : prodSigma N (p :: chosen).toFinset =
      sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset := by
    simp only [List.toFinset_cons, prodSigma, Finset.prod_insert hp_not_fin]
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := List.nodup_cons.mpr ⟨hp_not_c, hv.chosen_nd⟩
    chosen_lt_rest := fun c hc r hr => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.pairwise_cons.mp hv.rest_pw).1 r hr
      · exact hv.chosen_lt_rest c hc' r (List.mem_cons_of_mem p hr)
    disj := fun q hq hmem => by
      rcases List.mem_cons.mp hmem with rfl | hc
      · exact hp_not_ps hq
      · exact hv.disj q (List.mem_cons_of_mem p hq) hc
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hc
      · exact hp_in
      · exact hv.chosen_pf q hc
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl (List.mem_cons_of_mem p hc)
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hps
    has3_iff := hhas3'
    has5_iff := hhas5'
    v3_spec := hv3'
    v7_spec := hv7'
    v3f_has3 := hv3f'
    v7f_has7 := hv7f'
    count_eq := by simp [hv.count_eq]
    eNum_eq := by simp only [Pure.ReflectivePrimitives.prodList, nat_mul_eq, hv.eNum_eq, mul_comm]
    eDen_eq := by
      simp only [Pure.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, hv.eDen_eq, mul_comm]
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [Pure.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [Pure.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.uDen_pos huQ_pos
    u_bound := by
      rw [hS_ins, hP_ins]
      simp only [nat_mul_eq]
      calc sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset * (uDen * uQ)
          = (sigma (p ^ N.factorization p) * uQ) * (prodSigma N chosen.toFinset * uDen) := by ring
        _ ≤ (p ^ N.factorization p * uP) * (prodPow N chosen.toFinset * uNum) :=
            Nat.mul_le_mul hu_step hv.u_bound
        _ = p ^ N.factorization p * prodPow N chosen.toFinset * (uNum * uP) := by ring
    lDen_le := by
      rw [hP_ins]
      simp only [nat_mul_eq]
      calc lDen * lQ = lQ * lDen := mul_comm _ _
        _ ≤ p ^ N.factorization p * prodPow N chosen.toFinset := Nat.mul_le_mul hlQ_le hv.lDen_le
    l_bound := by
      rw [hP_ins, hS_ins]
      simp only [nat_mul_eq]
      calc lNum * lP * (p ^ N.factorization p * prodPow N chosen.toFinset)
          = (lP * p ^ N.factorization p) * (lNum * prodPow N chosen.toFinset) := by ring
        _ ≤ (lQ * sigma (p ^ N.factorization p)) * (lDen * prodSigma N chosen.toFinset) :=
            Nat.mul_le_mul hl_step hv.l_bound
        _ = lDen * lQ * (sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset) := by ring
  }

/-- Shared branching dispatch: given `ValidDFSState` on `p :: ps`, reduces a 3-way or 2-way
    conjunction of branch checks to whichever branch holds for `N`. -/
private lemma dfs_branch_step {N p : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidDFSState N (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (P : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Bool → Bool → Bool →
         ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hstep :
      let pm1 := Nat.sub p 1
      let nextSufNum := Nat.div sufNum p
      let nextSufDen := Nat.div sufDen pm1
      let nextRemLen := Nat.sub remLen 1
      let nextBit := Nat.mul bit 2
      let nextMask := Nat.add mask bit
      let nextCount := Nat.add count 1
      let nextENum := Nat.mul eNum p
      let nextEDen := Nat.mul eDen pm1
      (cond (Nat.beq p 3)
        (P ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 true false
           nextCount nextENum nextEDen
           (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
           (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
         P ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 false false
           nextCount nextENum nextEDen
           (Nat.mul uNum 3) (Nat.mul uDen 2)
           (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
         P ps nextSufNum nextSufDen nextRemLen chosen false has5 false false
           count eNum eDen uNum uDen lNum lDen mask nextBit)
        (cond (Nat.beq p 7 && !has3)
          (P ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 v3Fixed4 true
             nextCount nextENum nextEDen
             (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
             (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
           P ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 v3Fixed4 false
             nextCount nextENum nextEDen
             (Nat.mul uNum 7) (Nat.mul uDen 6)
             (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
           P ps nextSufNum nextSufDen nextRemLen chosen false has5 v3Fixed4 false
             count eNum eDen uNum uDen lNum lDen mask nextBit)
          (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
           let incOk :=
             cond forbidden true
               (let e0 := minExpFor has3 p
                let powP := Nat.pow p e0
                let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                P ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3 (has5 || Nat.beq p 5)
                  v3Fixed4 v7Fixed2 nextCount nextENum nextEDen
                  (Nat.mul uNum p) (Nat.mul uDen pm1)
                  (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
           incOk &&
           P ps nextSufNum nextSufDen nextRemLen chosen has3 has5 v3Fixed4 v7Fixed2
             count eNum eDen uNum uDen lNum lDen mask nextBit))) = true)
    (hrec : ∀ {sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld m b},
      ValidDFSState N ps sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld →
      P ps sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld m b = true → False) :
    False := by
  dsimp only at hstep
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  cases hp3 : Nat.beq p 3 with
  | true =>
    have hp_eq : p = 3 := Nat.beq_eq.mp hp3
    subst hp_eq
    rw [hp3, cond_true] at hstep
    simp only [Bool.and_eq_true] at hstep
    have hhas3_f : has3 = false := by
      cases h3b : has3 with
      | false => rfl
      | true => exact absurd (hv.has3_iff.mp h3b) hp_not_c
    have hv3f_f : v3Fixed4 = false := by
      cases h : v3Fixed4 with
      | false => rfl
      | true => exact absurd (hv.v3f_has3 h) hp_not_c
    have hv7f_f : v7Fixed2 = false := by
      cases h : v7Fixed2 with
      | false => rfl
      | true =>
        have hlt := hv.chosen_lt_rest 7 (hv.v7f_has7 h).1 3 List.mem_cons_self
        omega
    by_cases h3_in : 3 ∈ N.primeFactors
    · have hge4 := val_3_ge_4 h_qpn h3_in
      have hmod12 := val_3_mod_12 h_qpn h3_in
      by_cases hv3_eq4 : N.factorization 3 = 4
      · have hsig4 : sigma (3 ^ N.factorization 3) = SIGMA_3_4 := by
          rw [hv3_eq4, sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow4 : 3 ^ N.factorization 3 = POW_3_4 := by rw [hv3_eq4]; decide
        have hv' := validDFSState_include_gen (uP := SIGMA_3_4) (uQ := POW_3_4)
          (lP := SIGMA_3_4) (lQ := POW_3_4)
          (has3' := true) (has5' := has5) (v3Fixed4' := true) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨fun _ => hv3_eq4, fun h => by cases h⟩)
          (fun _ h => by cases h)
          (fun _ => List.mem_cons_self)
          (fun h => by cases h)
          (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _)
          (by rw [hpow4])
          (by rw [hsig4, hpow4]; exact le_refl _)
        exact hrec hv' hstep.1.1
      · have hv3_ge12 : 12 ≤ N.factorization 3 := by omega
        have hsig12 : SIGMA_3_12 = sigma (3 ^ 12) := by
          rw [sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow12 : POW_3_12 = 3 ^ 12 := by decide
        have hv' := validDFSState_include_gen (uP := 3) (uQ := 2)
          (lP := SIGMA_3_12) (lQ := POW_3_12)
          (has3' := true) (has5' := has5) (v3Fixed4' := false) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨(fun h => by cases h), fun _ => hv3_ge12⟩)
          (fun _ h => by cases h)
          (fun h => by cases h)
          (fun h => by cases h)
          (by decide)
          (le_of_lt (sigma_pp_lt_euler Nat.prime_three))
          (by rw [hpow12]; exact Nat.pow_le_pow_right (by decide) hv3_ge12)
          (by rw [hsig12, hpow12]; exact sigma_pp_mono Nat.prime_three hv3_ge12)
        exact hrec hv' hstep.1.2
    · have hv' := validDFSState_exclude hv h3_in
      rw [hhas3_f, hv3f_f, hv7f_f] at hv'
      exact hrec hv' hstep.2
  | false =>
    rw [hp3, cond_false] at hstep
    have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hp3; cases hp3
    cases hp7 : (Nat.beq p 7 && !has3) with
    | true =>
      rw [hp7, cond_true] at hstep
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7 hstep
      rcases hp7 with ⟨rfl, hhas3_f⟩
      have hv7f_f : v7Fixed2 = false := by
        cases h : v7Fixed2 with
        | false => rfl
        | true => exact absurd (hv.v7f_has7 h).1 hp_not_c
      by_cases h7_in : 7 ∈ N.primeFactors
      · have hge2 := qpn_factorization_ge_two h_qpn h7_in
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
        by_cases hv7_eq2 : N.factorization 7 = 2
        · have hsig2 : sigma (7 ^ N.factorization 7) = SIGMA_7_2 := by
            rw [hv7_eq2, sigma_pp_eq_geom (by decide)]; decide
          have hpow2 : 7 ^ N.factorization 7 = POW_7_2 := by rw [hv7_eq2]; decide
          have hv' := validDFSState_include_gen (uP := SIGMA_7_2) (uQ := POW_7_2)
            (lP := SIGMA_7_2) (lQ := POW_7_2)
            (has3' := false) (has5' := has5) (v3Fixed4' := v3Fixed4) (v7Fixed2' := true)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨fun _ => hv7_eq2, fun h => by cases h⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun _ => ⟨List.mem_cons_self, rfl⟩)
            (by decide)
            (by rw [hsig2, hpow2]; exact le_refl _)
            (by rw [hpow2])
            (by rw [hsig2, hpow2]; exact le_refl _)
          exact hrec hv' hstep.1.1
        · have hv7_ge4 : 4 ≤ N.factorization 7 := by omega
          have hsig4 : SIGMA_7_4 = sigma (7 ^ 4) := by
            rw [sigma_pp_eq_geom (by decide)]; decide
          have hpow4 : POW_7_4 = 7 ^ 4 := by decide
          have hv' := validDFSState_include_gen (uP := 7) (uQ := 6)
            (lP := SIGMA_7_4) (lQ := POW_7_4)
            (has3' := false) (has5' := has5) (v3Fixed4' := v3Fixed4) (v7Fixed2' := false)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨(fun h => by cases h), fun _ => hv7_ge4⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun h => by cases h)
            (by decide)
            (le_of_lt (sigma_pp_lt_euler (by decide)))
            (by rw [hpow4]; exact Nat.pow_le_pow_right (by decide) hv7_ge4)
            (by rw [hsig4, hpow4]; exact sigma_pp_mono (by decide) hv7_ge4)
          exact hrec hv' hstep.1.2
      · have hv' := validDFSState_exclude hv h7_in
        rw [hhas3_f, hv7f_f] at hv'
        exact hrec hv' hstep.2
    | false =>
      rw [hp7, cond_false] at hstep
      simp only [Bool.and_eq_true] at hstep
      by_cases hp_in : p ∈ N.primeFactors
      · cases hforb : ((Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)) with
        | true =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hforb
          rcases hforb with ⟨rfl, hv3f⟩ | ⟨rfl, hv7f⟩
          · have h3_in : 3 ∈ chosen := hv.v3f_has3 hv3f
            have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 h3_in)
            have h11_dvd : 11 ∣ N := Nat.dvd_of_mem_primeFactors hp_in
            have h33_dvd : 33 ∣ N := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd h11_dvd
            have hge6 := val_3_ge_6_of_div_33 h_qpn h33_dvd
            have heq4 := (hv.v3_spec h3_in).1 hv3f
            omega
          · obtain ⟨h7_in, hno3⟩ := hv.v7f_has7 hv7f
            have h7_dvd : 7 ∣ N := Nat.dvd_of_mem_primeFactors (hv.chosen_pf 7 h7_in)
            have h19_dvd : 19 ∣ N := Nat.dvd_of_mem_primeFactors hp_in
            have hge4 := val_7_ge_4_of_div_19 h_qpn h7_dvd h19_dvd
            have heq2 := (hv.v7_spec h7_in hno3).1 hv7f
            omega
        | false =>
          rw [hforb, cond_false] at hstep
          have h3_dvd : has3 = true → 3 ∣ N := fun h =>
            Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
          obtain ⟨he0_le, _⟩ := minExpFor_sound h_qpn hp_in h3_dvd
          have hp_ne7_when_no3 : has3 = false → p ≠ 7 := fun hno3 heq => by
            subst heq; simp [hno3] at hp7
          have hpm1_pos : 0 < Nat.sub p 1 := by simp only [nat_sub_eq]; have := hp_pr.two_le; omega
          have hsig_eq : Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1) =
              sigma (p ^ minExpFor has3 p) := sigmaPPFast_mul_eq_sigma hp_pr
          have hv' := validDFSState_include_gen
            (uP := p) (uQ := Nat.sub p 1)
            (lP := Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1))
            (lQ := Nat.pow p (minExpFor has3 p))
            (has3' := has3) (has5' := has5 || Nat.beq p 5)
            (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2)
            hv hp_in
            (by rw [List.mem_cons, hv.has3_iff]; exact ⟨Or.inr, fun h => h.elim (fun he => absurd he.symm hp_ne3) id⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has5_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (fun he => hp_ne3 he.symm)))
            (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left
              (fun he => hp_ne7_when_no3 hno3 he.symm)) hno3)
            (fun h => List.mem_cons_of_mem p (hv.v3f_has3 h))
            (fun h => ⟨List.mem_cons_of_mem p (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
            hpm1_pos
            (by simp only [nat_sub_eq]; exact le_of_lt (sigma_pp_lt_euler hp_pr))
            (by simp only [nat_pow_eq]; exact Nat.pow_le_pow_right hp_pr.pos he0_le)
            (by rw [hsig_eq]; simp only [nat_pow_eq]; exact sigma_pp_mono hp_pr he0_le)
          exact hrec hv' hstep.1
      · exact hrec (validDFSState_exclude hv hp_in) hstep.2

private lemma checkSmoothnessDFS_sound
    {N fuel : ℕ} {certs : BTree SubsetStraddleCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidDFSState N rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck : checkSmoothnessDFS certs fuel rest sufNum sufDen remLen chosen
                has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction rest generalizing sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | nil =>
    unfold checkSmoothnessDFS at hcheck
    dsimp only at hcheck
    have hcontra := dfs_pruning_contra h_qpn hv
    dsimp only at hcontra
    cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
        (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
        cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
            (cond (!has3 && true)
              (cond (!has5 && true)
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false) with
        | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
        | false =>
          rw [h3, cond_false] at hcheck
          cases h4 : isEarlyOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            cases hlu : lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
            | none => rw [hlu] at hcheck; cases hcheck
            | some sc =>
              rw [hlu] at hcheck
              dsimp only at hcheck
              unfold checkSubsetStraddle at hcheck
              cases hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps with
              | none => rw [hbuild] at hcheck; cases hcheck
              | some entries =>
                rw [hbuild] at hcheck
                dsimp only at hcheck
                have h3_dvd : has3 = true → 3 ∣ N := fun h =>
                  Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
                obtain ⟨hv_ent, hmap⟩ := buildInitEntries_sound h_qpn h3_dvd hv.chosen_pf
                  hv.chosen_nd hv.chosen_pf hv.v3_spec hv.v7_spec hbuild
                have hfull : (entries.map (·.p)).toFinset = N.primeFactors := by
                  rw [hmap]
                  ext q
                  simp only [List.mem_toFinset]
                  exact ⟨hv.chosen_pf q, fun hq => (hv.cov q hq).resolve_right (by simp)⟩
                exact checkStraddle_sound h_qpn h3_dvd hv.chosen_pf hv_ent hfull hcheck
  | cons p ps ih =>
    unfold checkSmoothnessDFS at hcheck
    dsimp only at hcheck
    have hcontra := dfs_pruning_contra h_qpn hv
    dsimp only at hcontra
    cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
        (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
        cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
            (cond (!has3 && Nat.blt 3 p)
              (cond (!has5 && Nat.blt 5 p)
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false) with
        | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
        | false =>
          rw [h3, cond_false] at hcheck
          cases h4 : isEarlyOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            exact dfs_branch_step h_qpn hv (checkSmoothnessDFS certs fuel) hcheck
              (fun hv' hrec => ih hv' hrec)

/-! ### Part 7: Prefix-Sharded Skeleton Soundness -/

private lemma beqNatList_eq {xs ys : List ℕ} (h : beqNatList xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [beqNatList] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [beqNatList] at h
    | cons b bs =>
      unfold beqNatList at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

private lemma beqShardState_eq {a b : ShardState} (h : beqShardState a b = true) : a = b := by
  cases a; cases b
  unfold beqShardState at h
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  rw [beqNatList_eq h1, beqNatList_eq h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private lemma memShardSpec_sound {st : ShardState} {specs : List SmoothnessShardSpec}
    (h : memShardSpec st specs = true) :
    ∃ sp ∈ specs, st = sp.state := by
  induction specs with
  | nil => simp [memShardSpec] at h
  | cons sp rest ih =>
    unfold memShardSpec at h
    cases heq : beqShardState st sp.state with
    | true => exact ⟨sp, List.mem_cons_self, beqShardState_eq heq⟩
    | false =>
      rw [heq, cond_false] at h
      obtain ⟨sp', hmem, hst⟩ := ih h
      exact ⟨sp', List.mem_cons_of_mem sp hmem, hst⟩

private lemma checkSmoothnessSkeletonAux_sound
    {N fuel depth : ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SubsetStraddleCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true)
    (hv : ValidDFSState N rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkSmoothnessSkeletonAux specs depth rest sufNum sufDen remLen chosen
               has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkSmoothnessSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := dfs_pruning_contra h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSmoothnessShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSmoothnessDFS_sound h_qpn hv hsh
    | cons p ps =>
      have hcontra := dfs_pruning_contra h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSmoothnessShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSmoothnessDFS_sound h_qpn hv hsh
  | succ d ih =>
    unfold checkSmoothnessSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := dfs_pruning_contra h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              cases hskel
    | cons p ps =>
      have hcontra := dfs_pruning_contra h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              exact dfs_branch_step h_qpn hv (checkSmoothnessSkeletonAux specs d) hskel
                (fun hv' hrec => ih hv' hrec)

/-! ### Part 8: Main Soundness Theorems -/

private lemma validDFSState_root {N B : ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors, p < B) :
    ValidDFSState N primes (prodList primes) (prodPredList primes) primes.length
      [] false false false false 0 1 1 1 1 1 1 := by
  obtain ⟨hnd, hpw, hpr, hcov_pool⟩ := checkOddPrimePool_sound hpool
  refine {
    rest_nd := hnd
    rest_pw := hpw
    chosen_nd := List.nodup_nil
    chosen_lt_rest := by simp
    disj := by simp
    rest_pr := hpr
    chosen_pf := by simp
    cov := fun p hp =>
      Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp) (h_all_lt p hp))
    has3_iff := by simp
    has5_iff := by simp
    v3_spec := by simp
    v7_spec := by simp
    v3f_has3 := by simp
    v7f_has7 := by simp
    count_eq := rfl
    eNum_eq := rfl
    eDen_eq := rfl
    sufNum_eq := rfl
    sufDen_eq := rfl
    remLen_eq := rfl
    uDen_pos := Nat.one_pos
    u_bound := by simp [prodSigma, prodPow]
    lDen_le := by simp [prodPow]
    l_bound := by simp [prodSigma, prodPow]
  }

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
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessDFS_sound h_qpn (validDFSState_root h_qpn hcheck.1 h_no) hcheck.2

/-- Pure-kernel soundness theorem for prefix-sharded smoothness-straddle verification:
    if `checkOddPrimePool B primes = true`, `checkSmoothnessSkeleton primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSmoothnessShard`, then every quasiperfect
    number `N` has a prime factor `p ≥ B`. -/
@[ualbf_core_theorem]
theorem verifySmoothnessBoundSharded_sound (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SubsetStraddleCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSmoothnessSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessSkeletonAux_sound h_qpn hshards
    (validDFSState_root h_qpn hpool h_no) hskel

end UALBF.QPN.SmoothnessStraddle
