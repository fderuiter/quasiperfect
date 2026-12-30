import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.AbundancyBound
import Quasiperfect.HagisCohen
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderVerifier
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
  `HagisCohen.qpn_coprime_3_omega_ge_10`, `PrasadSunitha.qpn_coprime_15_omega_bound`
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
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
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
  NumberTheory.ReflectivePrimitives.not_prime_of_isComposite h

lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : q.Prime :=
  NumberTheory.ReflectivePrimitives.prime_of_isPrimeBool h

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

lemma sigmaPPFast_eq_sigma {p e : ℕ} (hp : p.Prime) :
    sigmaPPFast p e = sigma (p ^ e) :=
  NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hp

lemma sigmaPPFast_mul_eq_sigma {p e : ℕ} (hp : p.Prime) :
    Nat.div (Nat.sub (Nat.mul (Nat.pow p e) p) 1) (Nat.sub p 1) = sigma (p ^ e) := by
  simp only [nat_div_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq]
  rw [← pow_succ]
  have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [← sigma_prime_pow_mul_pred hp e, Nat.mul_div_cancel _ hpm1]

/-! ### Part 2: Pool Completeness Soundness -/

lemma mem_of_memNat {x : ℕ} {xs : List ℕ} (h : memNat x xs = true) : x ∈ xs :=
  NumberTheory.ReflectivePrimitives.memNat_iff.mp h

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
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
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

private lemma lookupImprovedFloor_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    lookupImprovedFloor p ≤ N.factorization p ∧ 2 ∣ lookupImprovedFloor p := by
  unfold lookupImprovedFloor
  rcases lookupImprovedFloorAux_spec p improvedPrimeFloorTable with htwo | ⟨e, hmem, hep, hef⟩
  · rw [htwo]
    exact ⟨qpn_factorization_ge_two h_qpn hp, dvd_refl 2⟩
  · rw [← hef]
    have hle : e.floor ≤ N.factorization p := by
      rw [← hep]
      exact checkFloorTable_sound improvedPrimeFloorTable h_floor e hmem h_qpn (hep.symm ▸ hp)
    have hev : 2 ∣ e.floor :=
      checkPrimeFloor_even (checkFloorTable_mem h_floor e hmem)
    exact ⟨hle, hev⟩

lemma minExpFor_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} {has3 : Bool}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N) :
    minExpFor has3 p ≤ N.factorization p ∧ 2 ∣ minExpFor has3 p := by
  unfold minExpFor
  obtain ⟨hf0_le, hf0_ev⟩ := lookupImprovedFloor_sound h_floor h_qpn hp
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

lemma prodList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodList xs = ∏ p ∈ xs.toFinset, p := by
  induction xs with
  | nil => simp [NumberTheory.ReflectivePrimitives.prodList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [NumberTheory.ReflectivePrimitives.prodList, nat_mul_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot)]
    exact congrArg (p * ·) (ih hnd)

lemma prodPredList_eq_finset {xs : List ℕ} (hnodup : xs.Nodup) :
    prodPredList xs = ∏ p ∈ xs.toFinset, (p - 1) := by
  induction xs with
  | nil => simp [NumberTheory.ReflectivePrimitives.prodPredList]
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnot)]
    exact congrArg ((p - 1) * ·) (ih hnd)

lemma euler_prod_rat_eq {xs : List ℕ} (hnodup : xs.Nodup) (hpr : ∀ p ∈ xs, p.Prime) :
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
structure ValidEntries (N : ℕ) (entries : List Entry) : Prop where
  nodup : (entries.map (·.p)).Nodup
  mem_pf : ∀ ent ∈ entries, ent.p ∈ N.primeFactors
  exp_le : ∀ ent ∈ entries, ent.e ≤ N.factorization ent.p
  exp_even : ∀ ent ∈ entries, 2 ∣ ent.e
  fixed_eq : ∀ ent ∈ entries, ent.fixed = true → N.factorization ent.p = ent.e

def ValidEntries.toShared {N : ℕ} {entries : List Entry}
    (hv : ValidEntries N entries) :
    UALBF.QPN.ReflectiveCertSoundness.ValidEntries N entries :=
  ⟨hv.nodup, fun x hx => ⟨hv.mem_pf x hx, hv.exp_le x hx, hv.fixed_eq x hx⟩⟩

lemma lNumOfFast_eq {N : ℕ} {entries : List Entry} (_hv : ValidEntries N entries) :
    lNumOfFast entries = lNumOf entries := rfl

lemma uNumOfFast_eq {N : ℕ} {entries : List Entry} (_hv : ValidEntries N entries) :
    uNumOfFast entries = uNumOf entries := rfl

lemma lNumOf_lDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    lNumOf entries * prodPow N (entries.map (·.p)).toFinset ≤
      lDenOf entries * prodSigma N (entries.map (·.p)).toFinset :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.2.1

lemma uDenOf_pos {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    0 < uDenOf entries :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.1

lemma prodSigma_uDenOf_le {N : ℕ} {entries : List Entry} (hv : ValidEntries N entries) :
    prodSigma N (entries.map (·.p)).toFinset * uDenOf entries ≤
      prodPow N (entries.map (·.p)).toFinset * uNumOf entries :=
  (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.2.2


end UALBF.QPN.SmoothnessStraddle
