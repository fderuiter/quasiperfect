import Quasiperfect.Kernel.SigmaSmoothness367Core
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck331
/-!
# Soundness of `B = 367` Mod-8 Wheel-30 Checkers and Bucket Soundness

Proves soundness of:
- `checkBlock30Mod8` (modes `0`, `1`, `2`, `3`), `checkWheelTreeMod8`, and `checkWheelSpanMod8`
- Mod-8 residue restriction lemmas for `r ∈ {3, 5, 7, 11}` under `q ≡ 1, 3 (mod 8)` smoothness
- `checkR3_367`, `checkR5_367`, `checkNotSmooth367`, `checkPrimeRs367`, `checkPrimeList367`,
  and `checkWheelCand367`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness281

/-! ### Mod-8 Smoothness Residue Restrictions for `r ∈ {3, 5, 7, 11}` -/

private lemma prod_mod_8_in_1_3_of_pf {m : ℕ} (hm : m ≠ 0)
    (hpf : ∀ q ∈ m.primeFactors, q % 8 = 1 ∨ q % 8 = 3) :
    m % 8 = 1 ∨ m % 8 = 3 := by
  have hprod : m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hm).symm
  rw [hprod]
  clear hprod hm
  generalize m.primeFactors = s at hpf ⊢
  induction s using Finset.induction with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mod := hpf a (Finset.mem_insert_self a s)
    have hs_mod := ih (fun q hq => hpf q (Finset.mem_insert_of_mem hq))
    have ha_pow : a ^ m.factorization a % 8 = 1 ∨ a ^ m.factorization a % 8 = 3 := by
      rcases ha_mod with h1 | h3
      · left; rw [Nat.pow_mod, h1]; norm_num
      · rw [Nat.pow_mod, h3]
        have h3p : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
          intro n; induction n with
          | zero => left; simp
          | succ n ihn => rw [pow_succ]; rcases ihn with h | h <;> [right; left] <;> omega
        exact h3p (m.factorization a)
    rcases ha_pow with h1 | h1 <;> rcases hs_mod with h2 | h2 <;>
      [left; right; right; left] <;> rw [Nat.mul_mod, h1, h2]

private lemma DForR367_mod_8 {r : ℕ} (hr : r ∈ R367) :
    ∀ q ∈ DForR367 r, q % 8 = 1 ∨ q % 8 = 3 := by
  have hdec : ∀ x ∈ R367, ∀ q ∈ DForR367 x, q % 8 = 1 ∨ q % 8 = 3 := by decide
  exact hdec r hr

lemma prime_mod_8_of_sigma_r3_smooth {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (h_smooth : ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ DForR367 3) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hs_ne0 : sigma (p ^ 2) ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (sigma_pp_gt_sq hp (by decide : 3 ≤ 3)))
  have h13 := prod_mod_8_in_1_3_of_pf hs_ne0
    (fun q hq => DForR367_mod_8 (by decide : 3 ∈ R367) q (h_smooth q hq))
  rw [sigma_sq_eq hp] at h13
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpm with h | h | h | h
  · exact Or.inl h
  · exfalso
    have : (1 + (p + p * p)) % 8 = (1 + (p % 8 + (p % 8) * (p % 8))) % 8 := by
      rw [Nat.add_mod, Nat.add_mod p, Nat.mul_mod, h]
    rw [h] at this; omega
  · exfalso
    have : (1 + (p + p * p)) % 8 = (1 + (p % 8 + (p % 8) * (p % 8))) % 8 := by
      rw [Nat.add_mod, Nat.add_mod p, Nat.mul_mod, h]
    rw [h] at this; omega
  · exact Or.inr h

lemma prime_mod_8_of_sigma_r5_smooth {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (h_smooth : ∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ DForR367 5) :
    p % 8 = 3 ∨ p % 8 = 7 := by
  have hs_ne0 : sigma (p ^ 4) ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (sigma_pp_gt_sq hp (by decide : 3 ≤ 5)))
  have h13 := prod_mod_8_in_1_3_of_pf hs_ne0
    (fun q hq => DForR367_mod_8 (by decide : 5 ∈ R367) q (h_smooth q hq))
  rw [sigma_pow4_eq hp] at h13
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpm with h | h | h | h
  · exfalso
    have hsq : p * p % 8 = 1 := by rw [Nat.mul_mod, h]
    have hcu : p * p * p % 8 = 1 := by rw [Nat.mul_mod, hsq, h]
    have hq4 : p * p * (p * p) % 8 = 1 := by rw [Nat.mul_mod, hsq]
    omega
  · exact Or.inl h
  · exfalso
    have hsq : p * p % 8 = 1 := by rw [Nat.mul_mod, h]
    have hcu : p * p * p % 8 = 5 := by rw [Nat.mul_mod, hsq, h]
    have hq4 : p * p * (p * p) % 8 = 1 := by rw [Nat.mul_mod, hsq]
    omega
  · exact Or.inr h

private lemma sigma_pp_mod_8_of_odd {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    sigma (p ^ (r - 1)) % 8 = (∑ k ∈ Finset.range r, (p % 8) ^ k) % 8 := by
  have hsig : sigma (p ^ (r - 1)) = ∑ k ∈ Finset.range r, p ^ k := by
    unfold sigma
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rcases r with _ | r
    · omega
    · rfl
  rw [hsig]
  clear hsig hp hr
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ← Nat.add_mod]

lemma prime_mod_8_of_sigma_r7_smooth {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (h_smooth : ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ DForR367 7) :
    p % 8 = 5 ∨ p % 8 = 7 := by
  have hs_ne0 : sigma (p ^ 6) ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (sigma_pp_gt_sq hp (by decide : 3 ≤ 7)))
  have h13 := prod_mod_8_in_1_3_of_pf hs_ne0
    (fun q hq => DForR367_mod_8 (by decide : 7 ∈ R367) q (h_smooth q hq))
  have hmod := sigma_pp_mod_8_of_odd (r := 7) hp (by decide)
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpm with h | h | h | h
  · rw [h] at hmod; norm_num [Finset.sum_range_succ] at hmod; omega
  · rw [h] at hmod; norm_num [Finset.sum_range_succ] at hmod; omega
  · exact Or.inl h
  · exact Or.inr h

lemma prime_mod_8_of_sigma_r11_smooth {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (h_smooth : ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ DForR367 11) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hs_ne0 : sigma (p ^ 10) ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (sigma_pp_gt_sq hp (by decide : 3 ≤ 11)))
  have h13 := prod_mod_8_in_1_3_of_pf hs_ne0
    (fun q hq => DForR367_mod_8 (by decide : 11 ∈ R367) q (h_smooth q hq))
  have hmod := sigma_pp_mod_8_of_odd (r := 11) hp (by decide)
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpm with h | h | h | h
  · exact Or.inl h
  · rw [h] at hmod; norm_num [Finset.sum_range_succ] at hmod; omega
  · rw [h] at hmod; norm_num [Finset.sum_range_succ] at hmod; omega
  · exact Or.inr h

/-! ### Soundness of `B = 367` Bucket Checkers -/

private lemma DForR367_primes {r : ℕ} (hr : r ∈ R367) : ∀ q ∈ DForR367 r, q.Prime := by
  simp only [R367, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro q hq
     simp only [DForR367, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       norm_num)

private lemma DForR367_nodup {r : ℕ} (hr : r ∈ R367) : (DForR367 r).Nodup := by
  have hdec : ∀ x ∈ R367, (DForR367 x).Nodup := by decide
  exact hdec r hr

private lemma R367_prime {r : ℕ} (hr : r ∈ R367) : r.Prime := by
  simp only [R367, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma R367_ge_3 {r : ℕ} (hr : r ∈ R367) : 3 ≤ r := by
  have hdec : ∀ x ∈ R367, 3 ≤ x := by decide
  exact hdec r hr

private lemma checkR3_367_sound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h : checkR3_367 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ DForR367 3) := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  unfold checkR3_367 at h
  simp only [Bool.cond_eq_ite, Bool.or_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h
  split at h
  · rename_i hm
    intro h_smooth
    have h17 := prime_mod_8_of_sigma_r3_smooth hp hp_odd h_smooth
    omega
  · have hs_eq : 1 + (p + p * p) = sigma (p ^ 2) := (sigma_sq_eq hp).symm
    have hs_ne0 : sigma (p ^ 2) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 3); omega
    simp only [nat_add_eq, nat_mul_eq] at h
    rw [hs_eq] at h
    have hM : ∀ q ∈ DForR367 3, q ∣ M_r3_367 := by decide
    exact stripGcd_sound hs_ne0 hM h

private lemma checkR5_367_sound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h : checkR5_367 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ DForR367 5) := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  unfold checkR5_367 at h
  simp only [Bool.cond_eq_ite, Bool.or_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h
  split at h
  · rename_i hm
    intro h_smooth
    have h37 := prime_mod_8_of_sigma_r5_smooth hp hp_odd h_smooth
    omega
  · have hs_eq : 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) = sigma (p ^ 4) :=
      (sigma_pow4_eq hp).symm
    have hs_ne0 : sigma (p ^ 4) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 5); omega
    simp only [nat_add_eq, nat_mul_eq] at h
    rw [hs_eq] at h
    have hM : ∀ q ∈ DForR367 5, q ∣ M_r5_367 := by decide
    exact stripGcd_sound hs_ne0 hM h

private lemma checkNotSmooth367_sound {p r : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hr_mem : r ∈ R367)
    (h : checkNotSmooth367 p r = true) :
    ¬ (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) := by
  have hr_prime : r.Prime := R367_prime hr_mem
  have hr3 : 3 ≤ r := R367_ge_3 hr_mem
  have hs_gt : p * p < sigma (p ^ (r - 1)) := sigma_pp_gt_sq hp hr3
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by omega
  unfold checkNotSmooth367 at h
  split at h
  · exact checkR3_367_sound hp hp3 h
  · exact checkR5_367_sound hp hp3 h
  · simp only [Bool.cond_eq_ite] at h
    split at h
    · rename_i hbound
      intro h_smooth
      simp only [Bool.and_eq_true, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq,
        decide_eq_true_eq] at hbound
      rw [prodFactorBoundMod_eq_list_prod] at hbound
      have hle := list_prod_bound_ge_smooth hs_ne0 (DForR367_nodup hr_mem) h_smooth
        (fun q hq => factorBoundMod_sound hp hr_prime hr3 (DForR367_primes hr_mem q hq))
        hbound.1
      exact absurd (le_trans hle hbound.2) (not_le.mpr hs_gt)
    · have hsig : SigmaSmoothness281.sigmaPP p (Nat.sub r 1) = sigma (p ^ (r - 1)) := by
        dsimp only [SigmaSmoothness281.sigmaPP]
        rw [nat_sub_eq, sigmaPP_eq_sigma hp]
      rw [hsig] at h
      exact strip_fallback_sound hs_ne0 h

lemma checkPrimeRs367_sound {p : ℕ} {rs : List ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hrs_sub : ∀ r ∈ rs, r ∈ R367)
    (h : checkPrimeRs367 p rs = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons r rs ih =>
    unfold checkPrimeRs367 at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq] at h
    have hr_mem : r ∈ R367 := hrs_sub r (List.mem_cons_self ..)
    by_cases hex : (((((p == 7) && (r == 3)) || ((p == 17) && (r == 3))) ||
        ((p == 31) && (r == 3))) || ((p == 3) && (r == 5))) = true
    · rw [if_pos hex, if_pos rfl] at h
      intro r' hr' hsmooth
      rcases List.mem_cons.mp hr' with rfl | hrest
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        rcases hex with ((h7 | h17) | h31) | h3
        · exact Or.inl h7
        · exact Or.inr (Or.inl h17)
        · exact Or.inr (Or.inr (Or.inl h31))
        · exact Or.inr (Or.inr (Or.inr h3))
      · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
    · rw [if_neg hex] at h
      by_cases hns : checkNotSmooth367 p r = true
      · rw [if_pos hns] at h
        intro r' hr' hsmooth
        rcases List.mem_cons.mp hr' with rfl | hrest
        · exact False.elim (checkNotSmooth367_sound hp hp3 hr_mem hns hsmooth)
        · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
      · rw [if_neg hns] at h; cases h

lemma checkPrimeList367_sound {rs ps : List ℕ} (h : checkPrimeList367 rs ps = true) :
    ∀ p ∈ ps, checkPrimeRs367 p rs = true := by
  induction ps with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
    unfold checkPrimeList367 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hp_ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hp_ok
      · exact ih h x hrest
    · cases h

private lemma prime_dvd_list_prod_367 {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | q :: qs, h => by
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod_367 hp hqs
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

lemma checkWheelCand367_sound {rs : List ℕ} {p : ℕ}
    (hp : p.Prime) (hp_ge : 200 ≤ p) (hrs_sub : ∀ r ∈ rs, r ∈ R367)
    (h : checkWheelCand367 rs p = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  unfold checkWheelCand367 at h
  simp only [Bool.cond_eq_ite, nat_blt_eq_decide, decide_eq_true_eq] at h
  split at h
  · rename_i hgcd
    exfalso
    have hdvd_p : Nat.gcd p M_comp_199 ∣ p := Nat.gcd_dvd_left p M_comp_199
    have hgcd_eq : Nat.gcd p M_comp_199 = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left (by omega)
    have hp_dvd_M : p ∣ smallPrimes199.prod := by
      have hM : M_comp_199 = smallPrimes199.prod := rfl
      rw [← hM, ← hgcd_eq]; exact Nat.gcd_dvd_right p M_comp_199
    obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod_367 hp hp_dvd_M
    have hq_bounds : ∀ x ∈ smallPrimes199, 0 < x ∧ x < 200 := by decide
    obtain ⟨hq_pos, hq_lt⟩ := hq_bounds q hq_mem
    have hp_le : p ≤ q := Nat.le_of_dvd hq_pos hp_dvd_q
    omega
  · exact checkPrimeRs367_sound hp (by omega) hrs_sub h

/-! ### Soundness of Mod-8 Residue-Skipping Wheel-30 Checkers -/

private lemma prime_mod30_coprime {p : ℕ} (hp : p.Prime) (hp_gt5 : 5 < p) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
    p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have h2 : ¬ (2 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ (3 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h5 : ¬ (5 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hmod2 : p % 2 ≠ 0 := fun hm => h2 (Nat.dvd_of_mod_eq_zero hm)
  have hmod3 : p % 3 ≠ 0 := fun hm => h3 (Nat.dvd_of_mod_eq_zero hm)
  have hmod5 : p % 5 ≠ 0 := fun hm => h5 (Nat.dvd_of_mod_eq_zero hm)
  have hlt : p % 30 < 30 := Nat.mod_lt p (by decide)
  have hmod : ∀ r ∈ Finset.range 30, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 →
      r = 1 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by decide
  exact hmod (p % 30) (Finset.mem_range.mpr hlt) (by omega) (by omega) (by omega)

lemma checkBlock30Mod8_mode0_sound {cand : Nat → Bool} {b p : ℕ}
    (hp : p.Prime) (hp_gt5 : 5 < p) (hb : p / 30 = b)
    (h : checkBlock30Mod8 cand 0 b = true) :
    cand p = true := by
  unfold checkBlock30Mod8 at h
  simp only [Bool.and_eq_true, nat_mul_eq, nat_add_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩
  have hdiv : 30 * b + p % 30 = p := by rw [← hb]; exact Nat.div_add_mod p 30
  rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
    rw [← hdiv, hm] <;> assumption

lemma checkBlock30Mod8_mode1_sound {cand : Nat → Bool} {b p : ℕ}
    (hp : p.Prime) (hp_gt5 : 5 < p) (hb : p / 30 = b)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7)
    (h : checkBlock30Mod8 cand 1 b = true) :
    cand p = true := by
  have hdiv : 30 * b + p % 30 = p := by rw [← hb]; exact Nat.div_add_mod p 30
  unfold checkBlock30Mod8 at h
  simp only [nat_mod_eq, nat_mul_eq, nat_add_eq] at h
  have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hb4 with h0 | h1 | h2 | h3
  · rw [h0] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c1, c7⟩, c17⟩, c23⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h1] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c1, c11⟩, c17⟩, c19⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h2] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c11, c13⟩, c19⟩, c29⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h3] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c7, c13⟩, c23⟩, c29⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption

lemma checkBlock30Mod8_mode2_sound {cand : Nat → Bool} {b p : ℕ}
    (hp : p.Prime) (hp_gt5 : 5 < p) (hb : p / 30 = b)
    (hp8 : p % 8 = 3 ∨ p % 8 = 7)
    (h : checkBlock30Mod8 cand 2 b = true) :
    cand p = true := by
  have hdiv : 30 * b + p % 30 = p := by rw [← hb]; exact Nat.div_add_mod p 30
  unfold checkBlock30Mod8 at h
  simp only [nat_mod_eq, nat_mul_eq, nat_add_eq] at h
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb2 with h0 | h1
  · rw [h0] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c7, c11⟩, c19⟩, c23⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h1] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c1, c13⟩, c17⟩, c29⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption

lemma checkBlock30Mod8_mode3_sound {cand : Nat → Bool} {b p : ℕ}
    (hp : p.Prime) (hp_gt5 : 5 < p) (hb : p / 30 = b)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    (h : checkBlock30Mod8 cand 3 b = true) :
    cand p = true := by
  have hdiv : 30 * b + p % 30 = p := by rw [← hb]; exact Nat.div_add_mod p 30
  unfold checkBlock30Mod8 at h
  simp only [nat_mod_eq, nat_mul_eq, nat_add_eq] at h
  have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hb4 with h0 | h1 | h2 | h3
  · rw [h0] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c7, c13⟩, c23⟩, c29⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h1] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c1, c7⟩, c17⟩, c23⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h2] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c1, c11⟩, c17⟩, c19⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption
  · rw [h3] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨c11, c13⟩, c19⟩, c29⟩
    rcases prime_mod30_coprime hp hp_gt5 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      (try omega) <;> rw [← hdiv, hm] <;> assumption

lemma checkWheelTreeMod8_sound {cand : Nat → Bool} {mode lo d k : ℕ}
    (h : checkWheelTreeMod8 cand mode lo d = true) (hk : k < 2 ^ d) :
    checkBlock30Mod8 cand mode (lo + k) = true := by
  induction d generalizing lo k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa [checkWheelTreeMod8] using h
  | succ d ih =>
    unfold checkWheelTreeMod8 at h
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

lemma checkWheelSpanMod8_sound {cand : Nat → Bool} {mode lo d n k : ℕ}
    (h : checkWheelSpanMod8 cand mode lo d n = true) (hk : k < n * 2 ^ d) :
    checkBlock30Mod8 cand mode (lo + k) = true := by
  induction n generalizing lo k with
  | zero => simp at hk
  | succ n ih =>
    unfold checkWheelSpanMod8 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hhead
      by_cases hlt : k < 2 ^ d
      · exact checkWheelTreeMod8_sound hhead hlt
      · have hshift : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
        rw [nat_add_eq, hshift] at h
        have hk' : k - 2 ^ d < n * 2 ^ d := by rw [Nat.succ_mul] at hk; omega
        have hres := ih h hk'
        have heq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rwa [heq] at hres
    · cases h

end UALBF.QPN.SigmaSmoothness281Verifier
