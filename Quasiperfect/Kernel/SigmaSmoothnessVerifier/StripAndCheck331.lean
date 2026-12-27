import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck
/-!
# Soundness of `B = 331` GCD Stripping, Bucket Checkers, and Wheel-30 Ranges

Proves soundness of `stripGcd`, `checkR3_331`, `checkR5_331`, `checkNotSmooth331`,
`checkPrimeRs331`, `checkPrimeList331`, `checkWheelCand331`, `checkBlock30_331`,
`checkWheelTree331`, and `checkWheelSpan331` wired into polymorphic `RefutationTree`
via `SigmaSmoothness331Leaf`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness281

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | q :: qs, h => by
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod hp hqs
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private lemma not_prime_of_gcd_M_comp_gt_one {p : ℕ} (hp_ge : 200 ≤ p)
    (hgcd : 1 < Nat.gcd p M_comp_199) : ¬ p.Prime := by
  intro hp
  have hdvd_p : Nat.gcd p M_comp_199 ∣ p := Nat.gcd_dvd_left p M_comp_199
  have hgcd_eq : Nat.gcd p M_comp_199 = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left (by omega)
  have hp_dvd_M : p ∣ smallPrimes199.prod := by
    have hM : M_comp_199 = smallPrimes199.prod := rfl
    rw [← hM, ← hgcd_eq]
    exact Nat.gcd_dvd_right p M_comp_199
  obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod hp hp_dvd_M
  have hq_bounds : ∀ x ∈ smallPrimes199, 0 < x ∧ x < 200 := by decide
  obtain ⟨hq_pos, hq_lt⟩ := hq_bounds q hq_mem
  have hp_le : p ≤ q := Nat.le_of_dvd hq_pos hp_dvd_q
  omega

private lemma stripGcd_exists_coprime_dvd {M fuel v : ℕ} (h : stripGcd M fuel v = true) :
    ∃ d, d ∣ v ∧ 1 < d ∧ Nat.gcd d M = 1 := by
  induction fuel generalizing v with
  | zero => cases h
  | succ fuel ih =>
    unfold stripGcd at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide, nat_div_eq] at h
    split at h
    · rename_i hg1
      simp only [beq_iff_eq] at hg1
      simp only [decide_eq_true_eq] at h
      exact ⟨v, dvd_refl v, h, hg1⟩
    · obtain ⟨d, hd_dvd, hd_gt1, hd_gcd⟩ := ih h
      exact ⟨d, dvd_trans hd_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v M)), hd_gt1, hd_gcd⟩

lemma stripGcd_sound {s M fuel : ℕ} {ds : List ℕ} (hs_ne0 : s ≠ 0)
    (hM : ∀ q ∈ ds, q ∣ M) (h : stripGcd M fuel s = true) :
    ¬ (∀ q ∈ s.primeFactors, q ∈ ds) := by
  intro h_smooth
  obtain ⟨d, hd_dvd, hd_gt1, hd_gcd⟩ := stripGcd_exists_coprime_dvd h
  have hmin_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
  have hmin_dvd_s : d.minFac ∣ s := dvd_trans hmin_dvd_d hd_dvd
  have hmin_mem : d.minFac ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd_s, hs_ne0⟩
  have hmin_dvd_M : d.minFac ∣ M := hM d.minFac (h_smooth d.minFac hmin_mem)
  have hmin_dvd_gcd : d.minFac ∣ Nat.gcd d M := Nat.dvd_gcd hmin_dvd_d hmin_dvd_M
  rw [hd_gcd] at hmin_dvd_gcd
  have hle : d.minFac ≤ 1 := Nat.le_of_dvd (by decide) hmin_dvd_gcd
  have := hmin_prime.two_le
  omega

private lemma DForR331_primes {r : ℕ} (hr : r ∈ R331) : ∀ q ∈ DForR331 r, q.Prime := by
  simp only [R331, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro q hq
     simp only [DForR331, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       norm_num)

private lemma DForR331_nodup {r : ℕ} (hr : r ∈ R331) : (DForR331 r).Nodup := by
  have hdec : ∀ x ∈ R331, (DForR331 x).Nodup := by decide
  exact hdec r hr

private lemma R331_prime {r : ℕ} (hr : r ∈ R331) : r.Prime := by
  simp only [R331, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma R331_ge_3 {r : ℕ} (hr : r ∈ R331) : 3 ≤ r := by
  have hdec : ∀ x ∈ R331, 3 ≤ x := by decide
  exact hdec r hr

private lemma checkR3_331_sound {p : ℕ} (hp : p.Prime) (h : checkR3_331 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ DForR331 3) := by
  have hs_eq : 1 + (p + p * p) = sigma (p ^ 2) := (sigma_sq_eq hp).symm
  have hs_ne0 : sigma (p ^ 2) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 3); omega
  unfold checkR3_331 at h
  simp only [nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  have hM : ∀ q ∈ DForR331 3, q ∣ M_r3_331 := by decide
  exact stripGcd_sound hs_ne0 hM h

private lemma checkR5_331_sound {p : ℕ} (hp : p.Prime) (h : checkR5_331 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ DForR331 5) := by
  have hs_eq : 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) = sigma (p ^ 4) :=
    (sigma_pow4_eq hp).symm
  have hs_ne0 : sigma (p ^ 4) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 5); omega
  unfold checkR5_331 at h
  simp only [nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  have hM : ∀ q ∈ DForR331 5, q ∣ M_r5_331 := by decide
  exact stripGcd_sound hs_ne0 hM h

private lemma checkNotSmooth331_sound {p r : ℕ}
    (hp : p.Prime) (hr_mem : r ∈ R331)
    (h : checkNotSmooth331 p r = true) :
    ¬ (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) := by
  have hr_prime : r.Prime := R331_prime hr_mem
  have hr3 : 3 ≤ r := R331_ge_3 hr_mem
  have hs_gt : p * p < sigma (p ^ (r - 1)) := sigma_pp_gt_sq hp hr3
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by omega
  unfold checkNotSmooth331 at h
  split at h
  · exact checkR3_331_sound hp h
  · exact checkR5_331_sound hp h
  · simp only [Bool.cond_eq_ite] at h
    split at h
    · rename_i hbound
      intro h_smooth
      simp only [Bool.and_eq_true, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq,
        decide_eq_true_eq] at hbound
      rw [prodFactorBoundMod_eq_list_prod] at hbound
      have hle := list_prod_bound_ge_smooth hs_ne0 (DForR331_nodup hr_mem) h_smooth
        (fun q hq => factorBoundMod_sound hp hr_prime hr3 (DForR331_primes hr_mem q hq))
        hbound.1
      exact absurd (le_trans hle hbound.2) (not_le.mpr hs_gt)
    · have hsig : SigmaSmoothness281.sigmaPP p (Nat.sub r 1) = sigma (p ^ (r - 1)) := by
        dsimp only [SigmaSmoothness281.sigmaPP]
        rw [nat_sub_eq, sigmaPP_eq_sigma hp]
      rw [hsig] at h
      exact strip_fallback_sound hs_ne0 h

lemma checkPrimeRs331_sound {p : ℕ} {rs : List ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R331)
    (h : checkPrimeRs331 p rs = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons r rs ih =>
    unfold checkPrimeRs331 at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq] at h
    have hr_mem : r ∈ R331 := hrs_sub r (List.mem_cons_self ..)
    by_cases hex : ((((p == 7) && (r == 3)) || ((p == 17) && (r == 3))) || ((p == 3) && (r == 5))) = true
    · rw [if_pos hex, if_pos rfl] at h
      intro r' hr' hsmooth
      rcases List.mem_cons.mp hr' with rfl | hrest
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        rcases hex with (h7 | h17) | h3
        · exact Or.inl h7
        · exact Or.inr (Or.inl h17)
        · exact Or.inr (Or.inr h3)
      · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
    · rw [if_neg hex] at h
      by_cases hns : checkNotSmooth331 p r = true
      · rw [if_pos hns] at h
        intro r' hr' hsmooth
        rcases List.mem_cons.mp hr' with rfl | hrest
        · exact False.elim (checkNotSmooth331_sound hp hr_mem hns hsmooth)
        · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
      · rw [if_neg hns] at h
        cases h

lemma checkPrimeList331_sound {rs ps : List ℕ} (h : checkPrimeList331 rs ps = true) :
    ∀ p ∈ ps, checkPrimeRs331 p rs = true := by
  induction ps with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
    unfold checkPrimeList331 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hp_ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hp_ok
      · exact ih h x hrest
    · cases h

lemma checkWheelCand331_sound {rs : List ℕ} {p : ℕ}
    (hp : p.Prime) (hp_ge : 200 ≤ p) (hrs_sub : ∀ r ∈ rs, r ∈ R331)
    (h : checkWheelCand331 rs p = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  unfold checkWheelCand331 at h
  simp only [Bool.cond_eq_ite, nat_blt_eq_decide, decide_eq_true_eq] at h
  split at h
  · rename_i hgcd
    exact False.elim (not_prime_of_gcd_M_comp_gt_one hp_ge hgcd hp)
  · exact checkPrimeRs331_sound hp hrs_sub h

lemma checkBlock30_331_sound {rs : List ℕ} {b p : ℕ}
    (hp : p.Prime) (hp_gt5 : 5 < p)
    (hb : p / 30 = b)
    (h : checkBlock30_331 rs b = true) :
    checkWheelCand331 rs p = true := by
  unfold checkBlock30_331 at h
  simp only [Bool.cond_eq_ite, nat_mul_eq, nat_add_eq] at h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  rename_i h1 h7 h11 h13 h17 h19 h23
  have h2 : ¬ (2 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ (3 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h5 : ¬ (5 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hmod2 : p % 2 ≠ 0 := fun hm => h2 (Nat.dvd_of_mod_eq_zero hm)
  have hmod3 : p % 3 ≠ 0 := fun hm => h3 (Nat.dvd_of_mod_eq_zero hm)
  have hmod5 : p % 5 ≠ 0 := fun hm => h5 (Nat.dvd_of_mod_eq_zero hm)
  have hdiv : 30 * b + p % 30 = p := by rw [← hb]; exact Nat.div_add_mod p 30
  have hlt : p % 30 < 30 := Nat.mod_lt p (by decide)
  have hmod : ∀ r ∈ Finset.range 30, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 →
      r = 1 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by decide
  have hrem := hmod (p % 30) (Finset.mem_range.mpr hlt) (by omega) (by omega) (by omega)
  rcases hrem with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [← hdiv, hm]
  · exact h1
  · exact h7
  · exact h11
  · exact h13
  · exact h17
  · exact h19
  · exact h23
  · exact h

lemma checkWheelTree331_sound {rs : List ℕ} {lo d k : ℕ}
    (h : checkWheelTree331 rs lo d = true) (hk : k < 2 ^ d) :
    checkBlock30_331 rs (lo + k) = true := by
  induction d generalizing lo k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [checkWheelTree331] using h
  | succ d ih =>
    unfold checkWheelTree331 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hleft
      by_cases hlt : k < 2 ^ d
      · exact ih hleft hlt
      · have hshift : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
        rw [nat_add_eq, hshift] at h
        have hk' : k - 2 ^ d < 2 ^ d := by rw [pow_succ] at hk; omega
        have hres := ih h hk'
        have heq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rwa [heq] at hres
    · cases h

lemma checkWheelSpan331_sound {rs : List ℕ} {lo d n k : ℕ}
    (h : checkWheelSpan331 rs lo d n = true) (hk : k < n * 2 ^ d) :
    checkBlock30_331 rs (lo + k) = true := by
  induction n generalizing lo k with
  | zero => simp at hk
  | succ n ih =>
    unfold checkWheelSpan331 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hhead
      by_cases hlt : k < 2 ^ d
      · exact checkWheelTree331_sound hhead hlt
      · have hshift : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
        rw [nat_add_eq, hshift] at h
        have hk' : k - 2 ^ d < n * 2 ^ d := by rw [Nat.succ_mul] at hk; omega
        have hres := ih h hk'
        have heq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rwa [heq] at hres
    · cases h

/-- Parameterized soundness theorem for any wheel-30 binary-tree range check
    `checkWheelTree331 rs lo depth = true` over buckets `rs ⊆ R331` with `lo ≥ 7`. -/
theorem checkWheelTree331_range_sound {rs : List ℕ} {lo depth : ℕ}
    (hrs_sub : ∀ r ∈ rs, r ∈ R331) (hlo : 7 ≤ lo)
    (h : checkWheelTree331 rs lo depth = true)
    {p r : ℕ} (hp : p.Prime) (hp_ge : 30 * lo ≤ p) (hp_lt : p < 30 * (lo + 2 ^ depth))
    (hr : r ∈ rs)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  set k := p / 30 - lo
  have hk_lt : k < 2 ^ depth := by omega
  have hb : p / 30 = lo + k := by omega
  have hblk := checkWheelTree331_sound h hk_lt
  have hcand := checkBlock30_331_sound hp (by omega) hb hblk
  exact checkWheelCand331_sound hp (by omega) hrs_sub hcand r hr h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
