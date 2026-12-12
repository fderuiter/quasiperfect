import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import UALBF.Basic
import UALBF.Pure.Arithmetic
import UALBF.Pure.MultiplicativeOrder
import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.QPN.Valuation
import UALBF.QPN.ValuationOrderCore

/-!
# Pure-Kernel Certified 70-Prime Valuation Floor Table

Proves soundness of the zero-Mathlib reflective witness checker in
`UALBF.QPN.ValuationOrderCore` (`checkFloorTable_sound`), certifies all 70
improved prime valuation floors in `bounds_manifest.json` via pure kernel
`decide` (zero `native_decide`, zero `sorry`, zero custom axioms), and exports
the flagship unconditional prime floors (`val_11_ge_16`, `val_19_ge_16`,
`val_23_ge_4`, `val_29_ge_22`, `val_37_ge_30`).
-/

namespace UALBF.QPN.ValuationOrderCert

open UALBF
open UALBF.Pure.Arithmetic
open UALBF.Pure.MultiplicativeOrder
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder

/-! ### Part 1: Pure-Init Primitive Normalization Helpers -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
private lemma nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
private lemma nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
private lemma cond_eq_ite {α : Type*} (b : Bool) (t f : α) :
    cond b t f = if b = true then t else f := by
  cases b <;> rfl

/-! ### Part 2: Soundness of `isPrimeSmall`, `modPow`, and `checkPrimalityCert` -/

private lemma noDivRange_sound (n k d : Nat) (h : noDivRange n k d = true) :
    ∀ x, d ≤ x → x < d + 2 ^ k → x * x ≤ n → ¬ (x ∣ n) := by
  induction k generalizing d with
  | zero =>
    intro x hx1 hx2 hxsq hdvd
    have hxeq : x = d := by simp at hx2; omega
    subst hxeq
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_beq_eq_beq, nat_mod_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      omega
    · have hmod : n % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at h
  | succ k' ih =>
    intro x hx1 hx2 hxsq hdvd
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have hdd : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
      omega
    · rw [cond_eq_ite] at h
      split at h
      · rename_i hleft
        have hshift : Nat.add d (Nat.shiftLeft 1 k') = d + 2 ^ k' := by
          simp [Nat.shiftLeft_eq]
        rw [hshift] at h
        by_cases hmid : x < d + 2 ^ k'
        · exact ih d hleft x hx1 hmid hxsq hdvd
        · have hge : d + 2 ^ k' ≤ x := Nat.le_of_not_lt hmid
          have hlt2 : x < (d + 2 ^ k') + 2 ^ k' := by
            have : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
            omega
          exact ih (d + 2 ^ k') h x hge hlt2 hxsq hdvd
      · simp at h

private lemma isPrimeSmall_sound (n : Nat) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall TRIAL_DIV_THRESHOLD at h
  rw [cond_eq_ite, nat_blt_eq_decide] at h
  split at h
  · simp at h
  · rename_i hge2
    simp only [decide_eq_true_eq, not_lt] at hge2
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hsmall
      simp only [decide_eq_true_eq] at hsmall
      by_contra hnp
      obtain ⟨p, hp, hpdvd, hpsq⟩ := lemma_composite_has_prime_factor_le_sqrt n (by omega) hnp
      have hp2 : 2 ≤ p := hp.two_le
      have hplt : p < 2 + 2 ^ 10 := by
        by_contra hge
        have : 1026 ≤ p := by omega
        have : 1026 * 1026 ≤ p * p := Nat.mul_le_mul this this
        omega
      exact noDivRange_sound n 10 2 h p hp2 hplt hpsq hpdvd
    · simp at h

private lemma modPowAux_sound (m fuel b e acc : Nat) (hm : 0 < m)
    (hacc : acc < m) (he : e < 2 ^ fuel) :
    modPowAux m fuel b e acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | succ fuel' ih =>
    unfold modPowAux
    rw [cond_eq_ite, nat_beq_eq_beq]
    split
    · rename_i he0
      simp only [beq_iff_eq] at he0
      subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · rename_i hne0
      have he_half : e / 2 < 2 ^ fuel' := by
        have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
        omega
      set acc' := cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc
      have hacc' : acc' < m := by
        dsimp [acc']
        rw [cond_eq_ite]
        split
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2) acc' hacc' he_half]
      have hpow_b : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        calc (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
          _ = (b ^ 2) ^ (e / 2) % m := by rw [pow_two]
          _ = b ^ (2 * (e / 2)) % m := by rw [← pow_mul]
      dsimp [acc']
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_div_eq]
      split
      · rename_i hodd
        simp only [beq_iff_eq] at hodd
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hbpow : b * b ^ (2 * (e / 2)) = b ^ e := by
          rw [← pow_succ', ← he_eq]
        calc (acc * b % m * ((b * b % m) ^ (e / 2))) % m
            = ((acc * b % m) % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc * b % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hpow_b]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * (b * b ^ (2 * (e / 2)))) % m := by rw [mul_assoc]
          _ = (acc * b ^ e) % m := by rw [hbpow]
      · rename_i heven
        simp only [beq_iff_eq] at heven
        have he_eq : e = 2 * (e / 2) := by omega
        calc (acc * ((b * b % m) ^ (e / 2))) % m
            = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hpow_b]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← he_eq]

private lemma modPow_sound (b e m : Nat) (hm : 1 < m) :
    modPow b e m = b ^ e % m := by
  unfold modPow
  rw [cond_eq_ite, nat_beq_eq_beq]
  have hm0 : (m == 0) = false := by simp; omega
  rw [if_neg (by simp [hm0])]
  have h1lt : 1 % m < m := Nat.mod_lt 1 (by omega)
  have hlog : e < 2 ^ (Nat.log2 e + 1) := by
    by_cases he : e = 0
    · subst he; norm_num
    · exact Nat.lt_log2_self
  rw [nat_add_eq, nat_mod_eq, nat_mod_eq,
    modPowAux_sound m (Nat.log2 e + 1) (b % m) e (1 % m) (by omega) h1lt hlog]
  rw [Nat.mod_eq_of_lt hm, one_mul, ← Nat.pow_mod]

private lemma prodPrimePows_mem_dvd (factors : List (Nat × Nat)) (q : Nat) (hq : q.Prime)
    (hdvd : q ∣ prodPrimePows factors)
    (hall : ∀ pe ∈ factors, pe.1.Prime) :
    ∃ pe ∈ factors, pe.1 = q := by
  induction factors with
  | nil =>
    simp [prodPrimePows] at hdvd
    exact absurd hdvd hq.ne_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [prodPrimePows, nat_mul_eq, nat_pow_eq] at hdvd
    rcases hq.dvd_mul.mp hdvd with hd1 | hd2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hd1
      have hp : p.Prime := hall (p, e) (by simp)
      have heq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      exact ⟨(p, e), by simp, heq.symm⟩
    · obtain ⟨pe', hmem, hpeq⟩ := ih hd2 (fun x hx => hall x (by simp [hx]))
      exact ⟨pe', by simp [hmem], hpeq⟩

mutual
  /-- Soundness of the pure-Init Pocklington / trial-division primality certificate checker. -/
  @[ualbf_core_theorem]
  theorem checkPrimalityCert_sound :
      ∀ cert : PrimalityCert, checkPrimalityCert cert = true → cert.target.Prime
    | .smallPrime n, h => isPrimeSmall_sound n h
    | .pocklington n a f r factors subCerts, h => by
      unfold checkPrimalityCert at h
      simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i hn
        split at h
        · rename_i hfr
          split at h
          · rename_i hrf
            split at h
            · rename_i hprod
              split at h
              · rename_i hpow
                have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
                have hpow' : a ^ (n - 1) % n = 1 := by
                  rw [← modPow_sound a (n - 1) n hn]; exact hpow
                refine lemma_pocklington_certificate n a f r hn hfr.symm hrf hpow' ?_
                intro q ⟨hq_prime, hq_dvd⟩
                rw [← hprod] at hq_dvd
                obtain ⟨pe, hmem, hpeq⟩ :=
                  prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
                have hspec := hfacs pe hmem
                rw [hpeq] at hspec
                exact hspec.2
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

  private theorem checkPocklingtonFactors_sound (n a : Nat) :
      ∀ (factors : List (Nat × Nat)) (subCerts : List PrimalityCert),
        1 < n →
        checkPocklingtonFactors n a factors subCerts = true →
        ∀ pe ∈ factors, pe.1.Prime ∧
          (a ^ ((n - 1) / pe.1) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / pe.1) % n - 1) n = 1)
    | [], [], _, _, _, hmem => by simp at hmem
    | (q, e) :: fs, c :: cs, hn, h, pe, hmem => by
      unfold checkPocklingtonFactors at h
      simp only [cond_eq_ite, nat_ble_eq_decide, nat_beq_eq_beq, nat_div_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i _he1
        split at h
        · rename_i htarget
          split at h
          · rename_i hc
            have hq_prime : q.Prime := by
              rw [← htarget]; exact checkPrimalityCert_sound c hc
            split at h
            · rename_i hne1
              split at h
              · rename_i hgcd
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | htail
                · refine ⟨hq_prime, ?_, ?_⟩
                  · rw [← modPow_sound a ((n - 1) / q) n hn]
                    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne1
                    exact hne1
                  · rw [← modPow_sound a ((n - 1) / q) n hn]
                    exact hgcd
                · exact checkPocklingtonFactors_sound n a fs cs hn h pe htail
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | [], _ :: _, _, h, _, _ => by simp [checkPocklingtonFactors] at h
    | _ :: _, [], _, h, _, _ => by simp [checkPocklingtonFactors] at h
end

/-! ### Part 3: Soundness of `checkExpWitness`, `checkPrimeFloor`, and `checkFloorTable` -/

private lemma checkExpWitness_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (w : ExpWitness) (h : checkExpWitness p w = true) :
    N.factorization p ≠ w.v := by
  unfold checkExpWitness at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_sub_eq, nat_add_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  split at h
  · rename_i htarget
    split at h
    · rename_i hcert
      have hq_prime : w.q.Prime := by
        rw [← htarget]; exact checkPrimalityCert_sound w.qCert hcert
      split at h
      · rename_i hq_bad
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hq_dvd_sigma : w.q ∣ sigma (p ^ w.v) := by
          split at h
          · rename_i hsub
            have hdvd_sub : w.q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hsub
            have hdvd_v : w.q ∣ w.v + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
            exact (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq_prime hdvd_sub).mpr
              hdvd_v
          · rename_i hnsub
            have hndvd_sub : ¬ (w.q ∣ p - 1) := fun hd => hnsub (Nat.mod_eq_zero_of_dvd hd)
            have hpow : p ^ (w.v + 1) % w.q = 1 := by
              rw [← modPow_sound p (w.v + 1) w.q hq_prime.one_lt]
              exact beq_iff_eq.mp h
            exact prime_dvd_sigma_prime_pow_of_mod_pow_eq_one hp_prime hq_prime hndvd_sub hpow
        intro hval
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
        have hwv_eq : w.v = 2 * k := by omega
        rw [hwv_eq] at hq_dvd_sigma
        have hne := qpn_not_exact_val_of_prime_dvd_sigma h_qpn hp hq_prime hq_bad hq_dvd_sigma
        exact hne hk
      · simp at h
    · simp at h
  · simp at h

private lemma allowedMod8_of_qpn {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    allowedMod8 p (N.factorization p) = true := by
  unfold allowedMod8
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq]
  split
  · rename_i h1
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact qpn_exp_mod8_1 h_qpn hp (beq_iff_eq.mp h1)
  · split
    · rename_i h3
      simp only [beq_iff_eq]
      exact qpn_exp_mod8_3 h_qpn hp (beq_iff_eq.mp h3)
    · split
      · rename_i h5
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact qpn_exp_mod8_5 h_qpn hp (beq_iff_eq.mp h5)
      · rfl

private lemma checkWitnessesLoop_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ (steps v : Nat) (ws : List ExpWitness),
      checkWitnessesLoop p steps v ws = true →
      v % 2 = 0 →
      v ≤ N.factorization p →
      v + 2 * steps ≤ N.factorization p
  | 0, v, _, _, _, hle => by omega
  | steps + 1, v, ws, h, hveven, hle => by
    unfold checkWitnessesLoop at h
    rw [cond_eq_ite] at h
    have hstep_le : v + 2 ≤ N.factorization p := by
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      by_cases heq : N.factorization p = v
      · exfalso
        have hallow : allowedMod8 p v = true := by
          rw [← heq]; exact allowedMod8_of_qpn h_qpn hp
        rw [if_pos hallow] at h
        cases ws with
        | nil => simp at h
        | cons w rest =>
          simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
          split at h
          · rename_i hwv
            split at h
            · rename_i hchk
              exact checkExpWitness_sound h_qpn hp w hchk (heq.trans hwv.symm)
            · simp at h
          · simp at h
      · omega
    split at h
    · cases ws with
      | nil => simp at h
      | cons w rest =>
        simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
        split at h
        · split at h
          · have hih := checkWitnessesLoop_sound h_qpn hp steps (v + 2) rest h (by omega) hstep_le
            omega
          · simp at h
        · simp at h
    · have hih := checkWitnessesLoop_sound h_qpn hp steps (v + 2) ws h (by omega) hstep_le
      omega

/-- Soundness of `checkPrimeFloor`: every certified entry proves `e.floor ≤ N.factorization e.p`
    for every quasiperfect number `N` divisible by `e.p`. -/
@[ualbf_core_theorem]
theorem checkPrimeFloor_sound (e : PrimeFloorEntry) (h : checkPrimeFloor e = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : e.p ∈ N.primeFactors) :
    e.floor ≤ N.factorization e.p := by
  unfold checkPrimeFloor at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_div_eq, nat_sub_eq,
    decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · split at h
    · split at h
      · rename_i hge2
        split at h
        · rename_i heven
          have hge2_N := qpn_factorization_ge_two h_qpn hp
          have hloop :=
            checkWitnessesLoop_sound h_qpn hp ((e.floor - 2) / 2) 2 e.witnesses h (by decide) hge2_N
          omega
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- Soundness of `checkFloorTable`: every entry in a certified floor table yields an
    unconditional valuation lower bound `e.floor ≤ N.factorization e.p`. -/
@[ualbf_core_theorem]
theorem checkFloorTable_sound (table : List PrimeFloorEntry) (h : checkFloorTable table = true) :
    ∀ e ∈ table, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p := by
  induction table with
  | nil =>
    intro e hmem
    simp at hmem
  | cons hd tl ih =>
    unfold checkFloorTable at h
    rw [cond_eq_ite] at h
    split at h
    · rename_i hhd
      intro e hmem N h_qpn hp
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact checkPrimeFloor_sound e hhd h_qpn hp
      · exact ih h e htail h_qpn hp
    · simp at h

private lemma hasFloor_mem (p floor : Nat) :
    ∀ table : List PrimeFloorEntry, hasFloor p floor table = true →
      ∃ e ∈ table, e.p = p ∧ e.floor = floor
  | [], h => by simp [hasFloor] at h
  | hd :: tl, h => by
    unfold hasFloor at h
    simp only [cond_eq_ite, Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
    split at h
    · rename_i hmatch
      exact ⟨hd, by simp, hmatch.1, hmatch.2⟩
    · obtain ⟨e, hmem, hp, hf⟩ := hasFloor_mem p floor tl h
      exact ⟨e, by simp [hmem], hp, hf⟩

/-! ### Part 4: Pure-Kernel Certification of All 70 Improved Manifest Primes -/

/-- Pure-kernel verification of all 70 improved prime floors in `bounds_manifest.json`
    (zero `native_decide`, zero `sorry`, zero custom axioms). -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_valid :
    checkFloorTable improvedPrimeFloorTable = true := by
  decide

/-- The certified improved floor table covers exactly 70 primes from `bounds_manifest.json`. -/
theorem improvedPrimeFloorTable_length :
    improvedPrimeFloorTable.length = 70 := by
  decide

/-- Master soundness theorem for the 70-prime improved valuation floor table. -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_sound :
    ∀ e ∈ improvedPrimeFloorTable, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p :=
  checkFloorTable_sound improvedPrimeFloorTable improvedPrimeFloorTable_valid

/-- Lookup soundness for any `(p, floor)` certified in `improvedPrimeFloorTable`. -/
@[ualbf_core_theorem]
theorem hasFloor_improvedPrimeFloorTable_sound {p floor : ℕ}
    (h : hasFloor p floor improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    floor ≤ N.factorization p := by
  obtain ⟨e, hmem, hep, hef⟩ := hasFloor_mem p floor improvedPrimeFloorTable h
  rw [← hef, ← hep]
  exact improvedPrimeFloorTable_sound e hmem h_qpn (hep.symm ▸ hp)

/-! ### Part 5: Highlighted Exported Prime Valuation Floors -/

/-- Pure-kernel certified floor for `p = 11`: `11 ∣ N → v_11(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_11

/-- Pure-kernel certified floor for `p = 19`: `19 ∣ N → v_19(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_19

/-- Pure-kernel certified floor for `p = 23`: `23 ∣ N → v_23(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem val_23_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_23 : 23 ∈ N.primeFactors) :
    N.factorization 23 ≥ 4 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_23

/-- Pure-kernel certified floor for `p = 29`: `29 ∣ N → v_29(N) ≥ 22`. -/
@[ualbf_core_theorem]
theorem val_29_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_29 : 29 ∈ N.primeFactors) :
    N.factorization 29 ≥ 22 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_29

/-- Pure-kernel certified floor for `p = 37`: `37 ∣ N → v_37(N) ≥ 30`. -/
@[ualbf_core_theorem]
theorem val_37_ge_30 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_37 : 37 ∈ N.primeFactors) :
    N.factorization 37 ≥ 30 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_37

end UALBF.QPN.ValuationOrderCert
