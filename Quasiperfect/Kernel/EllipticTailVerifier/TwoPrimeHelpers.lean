import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.EllipticClosure
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.Soundness.ContextBase
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderVerifier

/-!
# Two-Prime `EllipticTailCert` Helper Soundness Lemmas

Proves pure-kernel soundness for the leaf-level two-prime checkers in
`Quasiperfect/Kernel/EllipticTailCore.lean`:
- `isPrimeSmall_complete_of_lt`: completeness of `isPrimeSmall` below `1026^2`.
- `checkSuperCriticalFloor_sound`: super-critical valuation-floor overflow & `33 ∣ N`.
- `checkTwoPrimePair_sound`: finite pair refutation via `two_prime_tail_min_pow_bound`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open NumberTheory.PrimalityCert
open UALBF.Certificate
open UALBF.Certificate.Soundness (sigmaPrimePow_eq_sigma)
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.EllipticClosure
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

lemma cond_false_true_tp {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

lemma isPrimeSmall_complete_of_lt {p : ℕ} (hp : p.Prime) (hlt : p < 1052676) :
    isPrimeSmall p = true := by
  have hbool : isPrimeBool p = true := isPrimeBool_complete hp
  have hp2 : 2 ≤ p := hp.two_le
  unfold isPrimeSmall NumberTheory.ReflectivePrimitives.isPrimeSmall
  have hblt2 : Nat.blt p 2 = false := by
    simp only [nat_blt_eq_decide, decide_eq_false_iff_not, not_lt]; exact hp2
  have hbltT : Nat.blt p TRIAL_DIV_THRESHOLD = true := by
    simp only [nat_blt_eq_decide, decide_eq_true_eq]
    exact hlt
  rw [hblt2, hbltT]
  dsimp only [cond]
  unfold isPrimeBool NumberTheory.ReflectivePrimitives.isPrimeBool at hbool
  have hble1 : Nat.ble p 1 = false := by
    simp only [nat_ble_eq_decide, decide_eq_false_iff_not, not_le]; omega
  rw [hble1] at hbool
  dsimp only [cond] at hbool
  by_cases hp_eq2 : p = 2
  · subst hp_eq2; decide
  · have hbeq2 : Nat.beq p 2 = false := by
      simp only [nat_beq_eq_beq, beq_eq_false_iff_ne]; exact hp_eq2
    rw [hbeq2, hbltT] at hbool
    exact hbool

/-! ### Super-Critical Valuation-Floor Soundness -/

lemma modPrimeFloor_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    modPrimeFloor div3 p ≤ N.factorization p := by
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  unfold modPrimeFloor
  by_cases h5 : p % 8 = 5
  · have hb : Nat.beq (Nat.mod p 8) 5 = true := by
      simp only [nat_beq_eq_beq, nat_mod_eq, beq_iff_eq]; exact h5
    rw [hb]; exact val_ge_6_of_mod8_5 h_qpn hp h5
  · have hb5 : Nat.beq (Nat.mod p 8) 5 = false := by
      simp only [nat_beq_eq_beq, nat_mod_eq, beq_eq_false_iff_ne]; exact h5
    rw [hb5]; dsimp only [cond]
    by_cases h24 : (div3 && Nat.beq (Nat.mod p 8) 1 && Nat.beq (Nat.mod p 3) 1) = true
    · rw [h24]; dsimp only [cond]
      simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h24
      have h8 := qpn_exp_mod8_1 h_qpn hp h24.1.2
      have h3 := qpn_exp_mod3_rule h_qpn (hdiv3 h24.1.1) hp h24.2
      omega
    · have hb24 : (div3 && Nat.beq (Nat.mod p 8) 1 && Nat.beq (Nat.mod p 3) 1) = false :=
        Bool.eq_false_iff.mpr h24
      rw [hb24]; dsimp only [cond]
      by_cases h15 : (div3 && Nat.beq (Nat.mod p 15) 1) = true
      · rw [h15]; dsimp only [cond]
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h15
        have h3 := qpn_exp_mod3_rule h_qpn (hdiv3 h15.1) hp (by omega)
        have h5_dvd : 5 ∣ p - 1 := by have := hp_prime.one_le; omega
        have hnot5 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp
          (by decide) (Or.inl (by decide)) h5_dvd
        have hne4 : N.factorization p ≠ 4 := fun h4 => hnot5 (by rw [h4])
        omega
      · have hb15 : (div3 && Nat.beq (Nat.mod p 15) 1) = false := Bool.eq_false_iff.mpr h15
        rw [hb15]; dsimp only [cond]
        by_cases h38 : p % 8 = 3
        · have hb3 : Nat.beq (Nat.mod p 8) 3 = true := by
            simp only [nat_beq_eq_beq, nat_mod_eq, beq_iff_eq]; exact h38
          rw [hb3]; dsimp only [cond]
          have hmod4 := qpn_exp_mod8_3 h_qpn hp h38
          omega
        · have hb3 : Nat.beq (Nat.mod p 8) 3 = false := by
            simp only [nat_beq_eq_beq, nat_mod_eq, beq_eq_false_iff_ne]; exact h38
          rw [hb3]; dsimp only [cond]
          by_cases h31 : (div3 && Nat.beq (Nat.mod p 3) 1) = true
          · rw [h31]
            simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h31
            exact qpn_exp_ge_four_of_mod h_qpn (hdiv3 h31.1) hp (Or.inr (Or.inr h31.2))
          · have hb31 : (div3 && Nat.beq (Nat.mod p 3) 1) = false := Bool.eq_false_iff.mpr h31
            rw [hb31]; exact hge2

private lemma certifiedFloorLookup_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ table : List PrimeFloorEntry,
      (∀ e ∈ table, e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p) →
      certifiedFloorLookup p table ≤ N.factorization p
  | [], _ => qpn_factorization_ge_two h_qpn hp
  | e :: rest, hsound => by
    unfold certifiedFloorLookup
    by_cases heq : e.p = p
    · have hb : Nat.beq e.p p = true := by simp only [nat_beq_eq_beq, beq_iff_eq]; exact heq
      rw [hb]; dsimp only [cond]
      rw [← heq]; exact hsound e (by simp) (heq.symm ▸ hp)
    · have hb : Nat.beq e.p p = false := by
        simp only [nat_beq_eq_beq, beq_eq_false_iff_ne]; exact heq
      rw [hb]; dsimp only [cond]
      exact certifiedFloorLookup_le_factorization h_qpn hp rest
        (fun e' he' => hsound e' (by simp [he']))

private lemma minPrimeFloor_le_factorization
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    minPrimeFloor div3 p ≤ N.factorization p := by
  unfold minPrimeFloor
  have hm := modPrimeFloor_le_factorization h_qpn div3 hdiv3 hp
  have hc := certifiedFloorLookup_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => checkFloorTable_sound improvedPrimeFloorTable h_floor e he h_qpn hmem)
  cases hcmp : Nat.ble (modPrimeFloor div3 p) (certifiedFloorLookup p improvedPrimeFloorTable)
  · simpa [hcmp] using hm
  · simpa [hcmp] using hc

theorem checkSuperCriticalFloor_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D p : ℕ}
    (hD : sigma (m0 ^ 2) = D) (hp : p.Prime) (hcop_p : Nat.Coprime m0 p)
    (h : checkSuperCriticalFloor m0 D p = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hqp hb hcop_q h_qpn
  unfold checkSuperCriticalFloor at h
  dsimp only at h
  by_cases h33 : (Nat.beq (Nat.mod m0 3) 0 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_mod_eq, beq_iff_eq,
      beq_eq_false_iff_ne] at h33
    rcases h33 with ⟨⟨h3mod, hp11⟩, h729⟩
    subst hp11
    have h3_dvd : 3 ∣ m0 := Nat.dvd_of_mod_eq_zero h3mod
    have h3_lt : ¬ (3 ^ 6 ∣ m0) := fun hd => h729 (Nat.mod_eq_zero_of_dvd hd)
    exact qpn_two_prime_tail_supercritical_div33 hq ha h3_dvd h3_lt hcop_q h_qpn
  · have hb33 : (Nat.beq (Nat.mod m0 3) 0 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0)) = false :=
      Bool.eq_false_iff.mpr h33
    rw [hb33] at h
    dsimp only [cond] at h
    simp only [nat_ble_eq_decide, nat_mul_eq, nat_pow_eq, decide_eq_true_eq] at h
    have hdiv3 : Nat.beq (Nat.mod m0 3) 0 = true → 3 ∣ m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      intro h3m
      simp only [nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h3m
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mod_eq_zero h3m) (by decide)) _) _
    have hp_mem : p ∈ (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _,
        Nat.ne_of_gt h_qpn.1⟩
    set e := minPrimeFloor (Nat.beq (Nat.mod m0 3) 0) p
    have he : e ≤ (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)).factorization p :=
      minPrimeFloor_le_factorization h_floor h_qpn _ hdiv3 hp_mem
    have hsig_eq : sigma (m0 ^ 2 * p ^ e) = D * sigmaPP p e := by
      rw [← hD, NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hp]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul ((hcop_p.pow_left 2).pow_right e)
    have hov : 2 * (m0 ^ 2 * p ^ e) ≤ sigma (m0 ^ 2 * p ^ e) := by
      rw [hsig_eq]
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at h
      linarith
    exact qpn_two_prime_tail_supercritical_floor_overflow hp hq (Ne.symm hqp) hb
      hcop_p hcop_q h_qpn he hov

/-! ### Finite Pair Soundness (`checkTwoPrimePair`) -/

private lemma sigma_prime_pow_step {p k : ℕ} (hp : p.Prime) :
    (sigma (p ^ (2 * k)) * p + 1) * p + 1 = sigma (p ^ (2 * (k + 1))) := by
  rw [← sigmaPrimePow_eq_sigma hp (2 * k), ← sigmaPrimePow_eq_sigma hp (2 * (k + 1))]
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2]
  simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq]

private lemma checkTwoPrimeBranch_sound {m0 D p q bound : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m0 p) (hcop_q : Nat.Coprime m0 q) :
    ∀ (fuel k : ℕ),
      checkTwoPrimeBranch m0 D p q bound (p ^ (2 * k)) (p ^ k) (sigma (p ^ (2 * k))) fuel = true →
      ∀ a : ℕ, k ≤ a → p ^ (2 * a) < bound →
        ∀ b : ℕ, 1 ≤ b → ¬ IsQuasiperfect ((m0 * p ^ a) ^ 2 * q ^ (2 * b)) := by
  intro fuel
  induction fuel with
  | zero => intro k h; simp [checkTwoPrimeBranch] at h
  | succ fuel ih =>
    intro k h a hka hlt b hb h_qpn
    unfold checkTwoPrimeBranch at h
    have hk_lt : p ^ (2 * k) < bound := by
      have hle : p ^ (2 * k) ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hblt : Nat.blt (p ^ (2 * k)) bound = true := by
      simp only [nat_blt_eq_decide, decide_eq_true_eq]; exact hk_lt
    rw [hblt] at h
    dsimp only [cond] at h
    rcases cond_false_true_tp h with ⟨hok, hnext⟩
    rcases eq_or_lt_of_le hka with rfl | hkl
    · set m1 := m0 * p ^ k
      have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hp.pos)
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      have hcop_m1_q : Nat.Coprime m1 q := hcop_q.mul_left (hcop_pq.pow_left k)
      have hD1 : sigma (m1 ^ 2) = D * sigma (p ^ (2 * k)) := by
        have hm1sq : m1 ^ 2 = m0 ^ 2 * p ^ (2 * k) := by
          dsimp only [m1]; rw [mul_pow, ← pow_mul, mul_comm k 2]
        rw [hm1sq, ← hD]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul ((hcop_p.pow_left 2).pow_right (2 * k))
      by_cases hov : 2 * (m1 * m1) ≤ D * sigma (p ^ (2 * k))
      · have hqb_gt1 : 1 < q ^ (2 * b) := by
          calc 1 < q := hq.one_lt
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (2 * b) := Nat.pow_le_pow_right hq.pos (by omega)
        have hlt_u := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm1_pos) hqb_gt1 rfl
          ((hcop_m1_q.pow_left 2).pow_right (2 * b))
        have hsq : m1 * m1 = m1 ^ 2 := (pow_two m1).symm
        rw [hsq] at hov; rw [hD1] at hlt_u; omega
      · have hbov : Nat.ble (Nat.mul 2 (Nat.mul (Nat.mul m0 (p ^ k)) (Nat.mul m0 (p ^ k))))
            (Nat.mul D (sigma (p ^ (2 * k)))) = false := by
          simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le]
          exact Nat.lt_of_not_ge hov
        rw [hbov] at hok
        dsimp only [cond] at hok
        obtain ⟨_, hdvd_norm, _, hdvd_cof, _, _⟩ :=
          qpn_one_prime_tail_norm_split_cofactor hq hb hcop_m1_q h_qpn
        rw [hD1] at hdvd_norm hdvd_cof
        exact checkOnePrimeCand_sound hok hb hcop_m1_q hdvd_cof hdvd_norm
    · have hp2_eq : Nat.mul (p ^ (2 * k)) (Nat.mul p p) = p ^ (2 * (k + 1)) := by
        simp only [nat_mul_eq]
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
      have hp1_eq : Nat.mul (p ^ k) p = p ^ (k + 1) := by simp only [nat_mul_eq, pow_succ]
      have hsig_eq : Nat.add (Nat.mul (Nat.add (Nat.mul (sigma (p ^ (2 * k))) p) 1) p) 1 =
          sigma (p ^ (2 * (k + 1))) := by
        simpa only [nat_add_eq, nat_mul_eq] using sigma_prime_pow_step hp (k := k)
      rw [hp2_eq, hp1_eq, hsig_eq] at hnext
      exact ih (k + 1) hnext a (by omega) hlt b hb h_qpn

theorem checkTwoPrimePair_sound {m0 D p q : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m0 p) (hcop_q : Nat.Coprime m0 q)
    (h : checkTwoPrimePair m0 D p q = true) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkTwoPrimePair at h
  dsimp only at h
  rcases cond_false_true_tp h with ⟨hA, hB⟩
  have hp2 : Nat.mul p p = p ^ (2 * 1) := by simp [pow_two]
  have hq2 : Nat.mul q q = q ^ (2 * 1) := by simp [pow_two]
  have hsigP2 : Nat.add (Nat.add (Nat.mul p p) p) 1 = sigma (p ^ (2 * 1)) := by
    rw [← sigmaPrimePow_eq_sigma hp 2]
    simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq]; ring
  have hsigQ2 : Nat.add (Nat.add (Nat.mul q q) q) 1 = sigma (q ^ (2 * 1)) := by
    rw [← sigmaPrimePow_eq_sigma hq 2]
    simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq]; ring
  rw [hsigP2, hp2] at hA
  conv at hA => arg 1; arg 7; rw [show p = p ^ 1 from (pow_one p).symm]
  rw [hsigQ2, hq2] at hB
  conv at hB => arg 1; arg 7; rw [show q = q ^ 1 from (pow_one q).symm]
  refine qpn_two_prime_tail_pair_closure_of_finite_check hp hq hpq hcop_p hcop_q ?_ ?_
  · intro a ha hlt b hb
    rw [hD] at hlt
    exact checkTwoPrimeBranch_sound hm0_pos hD hp hq hpq hcop_p hcop_q 64 1 hA a ha hlt b hb
  · intro b hb hlt a ha
    rw [hD] at hlt
    exact checkTwoPrimeBranch_sound hm0_pos hD hq hp (Ne.symm hpq) hcop_q hcop_p 64 1 hB b hb hlt a ha

end UALBF.Certificate.EllipticTailCert
