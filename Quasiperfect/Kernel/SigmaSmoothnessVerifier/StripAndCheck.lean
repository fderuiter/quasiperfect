import Mathlib.Tactic.NormNum.Prime
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.FactorBounds
/-!
# Soundness of Stripping, Bucket Checkers, and Parameterized Odd-Tree Ranges

Proves soundness of `stripPrime`, `stripList`, `allNotDvd`, `checkR3`, `checkR5`,
`checkNotSmooth281`, `checkPrimeRs`, `checkOddCandidate`, `checkOddTree`, and
the parameterized odd-range theorem `checkOddTree_range_sound` wired into
`RefutationTree` via `LeafPlugin.sigmaSmoothnessRange`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness281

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

lemma strip_fallback_sound {s : ℕ} {ds : List ℕ} (hs_ne0 : s ≠ 0)
    (h : (Nat.blt 1 (stripList ds s) && allNotDvd ds (stripList ds s)) = true) :
    ¬ (∀ q ∈ s.primeFactors, q ∈ ds) := by
  intro h_smooth
  simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at h
  rcases h with ⟨hv_gt1, hnotdvd⟩
  set v := stripList ds s
  have hv_dvd : v ∣ s := stripList_dvd ds s
  have hmin_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd_v : v.minFac ∣ v := Nat.minFac_dvd v
  have hmin_dvd_s : v.minFac ∣ s := dvd_trans hmin_dvd_v hv_dvd
  have hmin_mem : v.minFac ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd_s, hs_ne0⟩
  exact allNotDvd_sound hnotdvd v.minFac (h_smooth v.minFac hmin_mem) hmin_dvd_v

lemma prodFactorBoundMod_eq_list_prod (p r : ℕ) (ds : List ℕ) :
    prodFactorBoundMod p r ds = (ds.map (factorBoundMod p r)).prod := by
  induction ds with
  | nil => rfl
  | cons q qs ih =>
    unfold prodFactorBoundMod
    simp only [nat_mul_eq, List.map_cons, List.prod_cons, ih]

private lemma DForR281_primes {r : ℕ} (hr : r ∈ R281) : ∀ q ∈ DForR281 r, q.Prime := by
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro q hq
     simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       norm_num)

private lemma DForR281_nodup {r : ℕ} (hr : r ∈ R281) : (DForR281 r).Nodup := by
  have hdec : ∀ x ∈ R281, (DForR281 x).Nodup := by decide
  exact hdec r hr

private lemma R281_prime {r : ℕ} (hr : r ∈ R281) : r.Prime := by
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma R281_ge_3 {r : ℕ} (hr : r ∈ R281) : 3 ≤ r := by
  have hdec : ∀ x ∈ R281, 3 ≤ x := by decide
  exact hdec r hr

private lemma checkR3_sound {p : ℕ} (hp : p.Prime) (h : checkR3 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ DForR281 3) := by
  have hs_eq : 1 + (p + p * p) = sigma (p ^ 2) := (sigma_sq_eq hp).symm
  have hs_ne0 : sigma (p ^ 2) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 3); omega
  unfold checkR3 at h
  simp only [Bool.cond_eq_ite, nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  split at h
  · rename_i hbound
    intro h_smooth
    simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hbound
    have hprod_eq :
        factorBoundDirect (sigma (p ^ 2)) 3 *
          (factorBoundDirect (sigma (p ^ 2)) 19 *
          (factorBoundDirect (sigma (p ^ 2)) 43 *
          (factorBoundDirect (sigma (p ^ 2)) 67 *
          (factorBoundDirect (sigma (p ^ 2)) 73 *
          (factorBoundDirect (sigma (p ^ 2)) 97 *
          (factorBoundDirect (sigma (p ^ 2)) 139 *
          (factorBoundDirect (sigma (p ^ 2)) 163 *
          (factorBoundDirect (sigma (p ^ 2)) 193 *
          (factorBoundDirect (sigma (p ^ 2)) 211 *
           factorBoundDirect (sigma (p ^ 2)) 241))))))))) =
        ((DForR281 3).map (factorBoundDirect (sigma (p ^ 2)))).prod := by
      simp [DForR281]
    rw [hprod_eq] at hbound
    have hle := list_prod_bound_ge_smooth hs_ne0
      (DForR281_nodup (by decide : 3 ∈ R281)) h_smooth
      (fun q hq => factorBoundDirect_sound (DForR281_primes (by decide : 3 ∈ R281) q hq))
      hbound.1
    exact absurd hle (not_le.mpr hbound.2)
  · exact strip_fallback_sound hs_ne0 h

private lemma checkR5_sound {p : ℕ} (hp : p.Prime) (h : checkR5 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ DForR281 5) := by
  have hs_eq : 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) = sigma (p ^ 4) :=
    (sigma_pow4_eq hp).symm
  have hs_ne0 : sigma (p ^ 4) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 5); omega
  unfold checkR5 at h
  simp only [Bool.cond_eq_ite, nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  split at h
  · rename_i hbound
    intro h_smooth
    simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hbound
    have hprod_eq :
        factorBoundDirect (sigma (p ^ 4)) 11 *
          (factorBoundDirect (sigma (p ^ 4)) 41 *
          (factorBoundDirect (sigma (p ^ 4)) 131 *
          (factorBoundDirect (sigma (p ^ 4)) 211 *
          (factorBoundDirect (sigma (p ^ 4)) 241 *
           factorBoundDirect (sigma (p ^ 4)) 251)))) =
        ((DForR281 5).map (factorBoundDirect (sigma (p ^ 4)))).prod := by
      simp [DForR281]
    rw [hprod_eq] at hbound
    have hle := list_prod_bound_ge_smooth hs_ne0
      (DForR281_nodup (by decide : 5 ∈ R281)) h_smooth
      (fun q hq => factorBoundDirect_sound (DForR281_primes (by decide : 5 ∈ R281) q hq))
      hbound.1
    exact absurd hle (not_le.mpr hbound.2)
  · exact strip_fallback_sound hs_ne0 h

private lemma checkNotSmooth281_sound {p r : ℕ}
    (hp : p.Prime) (hr_mem : r ∈ R281)
    (h : checkNotSmooth281 p r = true) :
    ¬ (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) := by
  have hr_prime : r.Prime := R281_prime hr_mem
  have hr3 : 3 ≤ r := R281_ge_3 hr_mem
  have hs_gt : p * p < sigma (p ^ (r - 1)) := sigma_pp_gt_sq hp hr3
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by omega
  unfold checkNotSmooth281 at h
  split at h
  · exact checkR3_sound hp h
  · exact checkR5_sound hp h
  · simp only [Bool.cond_eq_ite] at h
    split at h
    · rename_i hbound
      intro h_smooth
      simp only [Bool.and_eq_true, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq,
        decide_eq_true_eq] at hbound
      rw [prodFactorBoundMod_eq_list_prod] at hbound
      have hle := list_prod_bound_ge_smooth hs_ne0 (DForR281_nodup hr_mem) h_smooth
        (fun q hq => factorBoundMod_sound hp hr_prime hr3 (DForR281_primes hr_mem q hq))
        hbound.1
      exact absurd (le_trans hle hbound.2) (not_le.mpr hs_gt)
    · have hsig : SigmaSmoothness281.sigmaPP p (Nat.sub r 1) = sigma (p ^ (r - 1)) := by
        dsimp only [SigmaSmoothness281.sigmaPP]
        rw [nat_sub_eq, sigmaPP_eq_sigma hp]
      rw [hsig] at h
      exact strip_fallback_sound hs_ne0 h

private lemma checkPrimeRs_sound {p : ℕ} {rs : List ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R281)
    (h : checkPrimeRs p rs = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons r rs ih =>
    unfold checkPrimeRs at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq] at h
    have hr_mem : r ∈ R281 := hrs_sub r (List.mem_cons_self ..)
    by_cases hex : (((p == 7) && (r == 3)) || ((p == 3) && (r == 5))) = true
    · rw [if_pos hex, if_pos rfl] at h
      intro r' hr' hsmooth
      rcases List.mem_cons.mp hr' with rfl | hrest
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        exact hex
      · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
    · rw [if_neg hex] at h
      by_cases hns : checkNotSmooth281 p r = true
      · rw [if_pos hns] at h
        intro r' hr' hsmooth
        rcases List.mem_cons.mp hr' with rfl | hrest
        · exact False.elim (checkNotSmooth281_sound hp hr_mem hns hsmooth)
        · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
      · rw [if_neg hns] at h
        cases h

lemma checkOddCandidate_sound {rs : List ℕ} {p : ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R281)
    (h : checkOddCandidate rs p = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  unfold checkOddCandidate at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i hcomp
    exact False.elim (not_prime_of_isSmallComp31 hcomp hp)
  · exact checkPrimeRs_sound hp hrs_sub h

lemma checkOddTree_sound {rs : List ℕ} {lo d k : ℕ}
    (h : checkOddTree rs lo d = true) (hk : k < 2 ^ d) :
    checkOddCandidate rs (lo + 2 * k) = true := by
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

/-- Parameterized soundness theorem for any odd-integer binary-tree range check
    `checkOddTree rs lo depth = true` over buckets `rs ⊆ R281`. -/
theorem checkOddTree_range_sound {rs : List ℕ} {lo depth : ℕ}
    (hrs_sub : ∀ r ∈ rs, r ∈ R281)
    (h_lo_ge3 : 3 ≤ lo)
    (h_lo_odd : lo % 2 = 1)
    (h : checkOddTree rs lo depth = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : lo ≤ p) (hp_lt : p < lo + 2 * 2 ^ depth)
    (hr : r ∈ rs)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.odd_of_ne_two hne2 with ⟨m, hm⟩
    omega
  set k := (p - lo) / 2
  have hk_lt : k < 2 ^ depth := by omega
  have hp_eq : lo + 2 * k = p := by omega
  have hcand : checkOddCandidate rs p = true := by
    rw [← hp_eq]
    exact checkOddTree_sound h hk_lt
  exact checkOddCandidate_sound hp hrs_sub hcand r hr h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
