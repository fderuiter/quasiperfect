import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import NumberTheory.Attributes
import Quasiperfect.Basic
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.SigmaSmoothness139Core
/-!
# Soundness Verifier for Pure-Kernel `P^+(σ(N)) ≥ 139` Small-Prime Exclusion

Proves that the zero-Mathlib sharded pure-kernel `rfl` certificate
`UALBF.QPN.SigmaSmoothness139.allOddRange_ok` implies that among all 6,542 odd
primes `3 ≤ p ≤ 65538` and all 9 odd primes `r ∈ R(Q_{<139})`, the ONLY pairs
`(p, r)` for which `σ(p^(r - 1))` is `D_r`-smooth are `(7, 3)` and `(3, 5)`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness139Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness139

private lemma sigma_pp_eq_geom' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_pp_mul_sub_one'' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [sigma_pp_eq_geom' hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
  zify [hp1, hpow]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

private lemma stripPrime_dvd (q fuel v : ℕ) : stripPrime q fuel v ∣ v := by
  induction fuel generalizing v with
  | zero => exact dvd_refl v
  | succ fuel ih =>
    unfold stripPrime
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_div_eq]
    split
    · rename_i hm
      simp only [beq_iff_eq] at hm
      exact dvd_trans (ih (v / q)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hm))
    · exact dvd_refl v

private lemma stripList_dvd (ds : List ℕ) (v : ℕ) : stripList ds v ∣ v := by
  induction ds generalizing v with
  | nil => exact dvd_refl v
  | cons q qs ih =>
    unfold stripList
    exact dvd_trans (ih (stripPrime q 150 v)) (stripPrime_dvd q 150 v)

private lemma allNotDvd_sound {ds : List ℕ} {v : ℕ} (h : allNotDvd ds v = true) :
    ∀ q ∈ ds, ¬ (q ∣ v) := by
  induction ds with
  | nil => intro _ hq; cases hq
  | cons q qs ih =>
    unfold allNotDvd at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq] at h
    split at h
    · cases h
    · rename_i hne
      simp only [beq_iff_eq] at hne
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · intro hdvd
        exact hne (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h x hmem

private lemma allNotDvdSigmaMod_sound {p r : ℕ} {ds : List ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) (hds : ∀ q ∈ ds, q.Prime)
    (h : allNotDvdSigmaMod p r ds = true) :
    ∀ q ∈ ds, ¬ (q ∣ sigma (p ^ (r - 1))) := by
  induction ds with
  | nil => intro _ hq; cases hq
  | cons q qs ih =>
    unfold allNotDvdSigmaMod at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq] at h
    have hq : q.Prime := hds q (List.mem_cons_self ..)
    haveI : Fact q.Prime := ⟨hq⟩
    by_cases hok :
        (if (p % q == 1) = true then !(r % q == 0)
         else !(SigmaSmoothness139.modPow p r q == 1)) = true
    · rw [if_pos hok] at h
      intro x hx
      rcases List.mem_cons.mp hx with hxq | hmem
      · subst hxq
        intro hdvd
        by_cases hmod1 : p % x = 1
        · simp only [beq_iff_eq, hmod1, ↓reduceIte, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hok
          have hp_zmod : (p : ZMod x) = 1 := by
            have hdiv := Nat.div_add_mod p x
            rw [hmod1] at hdiv
            have hcast : ((x * (p / x) + 1 : ℕ) : ZMod x) = (p : ZMod x) := by rw [hdiv]
            push_cast at hcast
            simp only [ZMod.natCast_self, zero_mul, zero_add] at hcast
            exact hcast.symm
          have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod x) = (r : ZMod x) := by
            rw [sigma_pp_eq_geom' hp, Nat.sub_add_cancel hr]
            push_cast
            simp [hp_zmod]
          have hsig_zero : (sigma (p ^ (r - 1)) : ZMod x) = 0 :=
            (ZMod.natCast_eq_zero_iff _ x).mpr hdvd
          rw [hsig_zmod] at hsig_zero
          have hq_dvd_r : x ∣ r := (ZMod.natCast_eq_zero_iff r x).mp hsig_zero
          exact hok (Nat.mod_eq_zero_of_dvd hq_dvd_r)
        · simp only [beq_iff_eq, hmod1, ↓reduceIte, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hok
          have hq_dvd_pow : x ∣ p ^ r - 1 := by
            have hmul := sigma_pp_mul_sub_one'' (e := r - 1) hp
            rw [Nat.sub_add_cancel hr] at hmul
            rw [← hmul]
            exact dvd_mul_of_dvd_left hdvd (p - 1)
          have hpow_ge : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.one_lt.le
          have hmod_pow : p ^ r % x = 1 := by
            obtain ⟨k, hk⟩ := hq_dvd_pow
            have heq : p ^ r = x * k + 1 := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.one_lt]
          dsimp only [SigmaSmoothness139.modPow] at hok
          rw [modPow_sound p r x hq.one_lt] at hok
          exact hok hmod_pow
      · exact ih (fun y hy => hds y (List.mem_cons_of_mem _ hy)) h x hmem
    · rw [if_neg hok] at h
      cases h

private lemma checkNotSmooth_sound {p r : ℕ} {ds : List ℕ}
    (hp : p.Prime) (hr : 3 ≤ r) (hds : ∀ q ∈ ds, q.Prime)
    (h : checkNotSmooth p r ds = true) :
    ¬ (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ ds) := by
  intro h_smooth
  have hsig_gt1 : 1 < sigma (p ^ (r - 1)) := by
    rw [sigma_pp_eq_geom' hp]
    have h0 : 0 ∈ Finset.range (r - 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (r - 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r - 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => p ^ k) hsub
      (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hsum
    have := hp.two_le
    omega
  have hsig_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by omega
  unfold checkNotSmooth at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i hmod
    have hmin_prime : (sigma (p ^ (r - 1))).minFac.Prime :=
      Nat.minFac_prime (by omega)
    have hmin_dvd : (sigma (p ^ (r - 1))).minFac ∣ sigma (p ^ (r - 1)) :=
      Nat.minFac_dvd _
    have hmin_mem : (sigma (p ^ (r - 1))).minFac ∈ (sigma (p ^ (r - 1))).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd, hsig_ne0⟩
    exact allNotDvdSigmaMod_sound hp (by omega) hds hmod _ (h_smooth _ hmin_mem) hmin_dvd
  · simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at h
    rcases h with ⟨hv_gt1, hnotdvd⟩
    set v := stripList ds (SigmaSmoothness139.sigmaPP p (Nat.sub r 1))
    have hv_dvd : v ∣ sigma (p ^ (r - 1)) := by
      have h1 := stripList_dvd ds (SigmaSmoothness139.sigmaPP p (Nat.sub r 1))
      dsimp only [v]
      rw [nat_sub_eq] at h1 ⊢
      dsimp only [SigmaSmoothness139.sigmaPP] at h1 ⊢
      rw [sigmaPP_eq_sigma hp] at h1 ⊢
      exact h1
    have hmin_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd_v : v.minFac ∣ v := Nat.minFac_dvd v
    have hmin_dvd_sig : v.minFac ∣ sigma (p ^ (r - 1)) := dvd_trans hmin_dvd_v hv_dvd
    have hmin_mem : v.minFac ∈ (sigma (p ^ (r - 1))).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd_sig, hsig_ne0⟩
    exact allNotDvd_sound hnotdvd v.minFac (h_smooth v.minFac hmin_mem) hmin_dvd_v

private lemma DForR_primes {r : ℕ} (hr : r ∈ R139) : ∀ q ∈ DForR r, q.Prime := by
  simp only [R139, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro q hq
     simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma R139_ge_3 {r : ℕ} (hr : r ∈ R139) : 3 ≤ r := by
  simp only [R139, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma checkPrimeRs_sound {p : ℕ} {rs : List ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R139)
    (h : checkPrimeRs p rs = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons r rs ih =>
    unfold checkPrimeRs at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq] at h
    have hr_mem : r ∈ R139 := hrs_sub r (List.mem_cons_self ..)
    by_cases hex : (((p == 7) && (r == 3)) || ((p == 3) && (r == 5))) = true
    · rw [if_pos hex, if_pos rfl] at h
      intro r' hr' hsmooth
      rcases List.mem_cons.mp hr' with rfl | hrest
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        exact hex
      · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
    · rw [if_neg hex] at h
      by_cases hns : checkNotSmooth p r (DForR r) = true
      · rw [if_pos hns] at h
        intro r' hr' hsmooth
        rcases List.mem_cons.mp hr' with rfl | hrest
        · exact False.elim
            (checkNotSmooth_sound hp (R139_ge_3 hr_mem) (DForR_primes hr_mem) hns hsmooth)
        · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
      · rw [if_neg hns] at h
        cases h

private lemma checkOddCandidate_sound {p : ℕ} (hp : p.Prime)
    (h : checkOddCandidate p = true) :
    ∀ r ∈ R139, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  unfold checkOddCandidate at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i hcomp
    exact False.elim (not_prime_of_isComposite hcomp hp)
  · exact checkPrimeRs_sound hp (fun _ hr => hr) h

private lemma checkOddTree_sound {lo d k : ℕ}
    (h : checkOddTree lo d = true) (hk : k < 2 ^ d) :
    checkOddCandidate (lo + 2 * k) = true := by
  induction d generalizing lo k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [checkOddTree] using h
  | succ d ih =>
    unfold checkOddTree at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hleft
      by_cases hlt : k < 2 ^ d
      · exact ih hleft hlt
      · have hshift : Nat.shiftLeft 1 (Nat.add d 1) = 2 ^ (d + 1) := by
          simp [Nat.shiftLeft_eq]
        rw [nat_add_eq, hshift] at h
        have hk' : k - 2 ^ d < 2 ^ d := by
          rw [pow_succ] at hk
          omega
        have hres := ih h hk'
        have heq : lo + 2 ^ (d + 1) + 2 * (k - 2 ^ d) = lo + 2 * k := by
          rw [pow_succ]
          omega
        rwa [heq] at hres
    · cases h

/-- Exhaustive pure-kernel small-prime classification below `P_cut = 16^4 + 3 = 65539`
    parameterized by the verified odd-tree certificate `h_ok : checkOddTree 3 15 = true`:
    for every odd prime `3 ≤ p < 65539` and every `r ∈ R(Q_{<139})`, if
    `σ(p^(r - 1))` is `D_r`-smooth, then `(p, r) = (7, 3)` or `(p, r) = (3, 5)`. -/
theorem sigma_smoothness_139_small_primes_of_cert
    (h_ok : checkOddTree 3 15 = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < 65539)
    (hr : r ∈ R139)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.odd_of_ne_two hne2 with ⟨m, hm⟩
    omega
  set k := (p - 3) / 2
  have hk_lt : k < 2 ^ (14 + 1) := by omega
  have hp_eq : 3 + 2 * k = p := by omega
  have hcand : checkOddCandidate p = true := by
    rw [← hp_eq]
    exact checkOddTree_sound h_ok hk_lt
  exact checkOddCandidate_sound hp hcand r hr h_smooth

end UALBF.QPN.SigmaSmoothness139Verifier
