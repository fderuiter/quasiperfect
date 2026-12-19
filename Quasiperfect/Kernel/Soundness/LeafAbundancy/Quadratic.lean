import Quasiperfect.Kernel.Soundness.LeafAbundancy.Helpers

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

lemma noSinglePrimeSquareSolution_sound {ctx : BranchCtx} {bound m N q : Nat}
    (hcheck : noSinglePrimeSquareSolution ctx bound m = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N)
    (hq_prime : q.Prime) (hq_odd : q % 2 = 1) (hq_ge : m ≤ q)
    (hq_not_pref : ¬ (q ∣ ctx.prefixProd))
    (hNq : N = ctx.prefixProd * (q * q)) :
    False := by
  have hcop : ctx.prefixProd.Coprime (q * q) := by
    have : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
    exact Nat.Coprime.mul_right this this
  have hsigma_q2 : sigma (q * q) = q * q + q + 1 := by
    have h1 : q * q = q ^ 2 := by ring
    rw [h1, ← sigmaPrimePow_eq_sigma hq_prime 2]
    simp [sigmaPrimePow]
    ring
  have hsigma_N : sigma N = ctx.sigmaPrefix * (q * q + q + 1) := by
    rw [hNq, hctx.prefix_sigma, ← hsigma_q2]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have hqpn_eq : ctx.sigmaPrefix * (q * q + q + 1) = 2 * (ctx.prefixProd * (q * q)) + 1 := by
    rw [← hsigma_N, ← hNq]
    exact h_qpn.2
  unfold noSinglePrimeSquareSolution at hcheck
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, natSqrt_eq_sqrt] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hs_ne0
    have hs_pos : 1 ≤ ctx.sigmaPrefix := by
      simp only [beq_iff_eq] at hs_ne0
      omega
    split at hcheck
    · rename_i hs_ge
      simp only [decide_eq_true_eq] at hs_ge
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
      have hpref_pos : 1 ≤ ctx.prefixProd := hctx.prefix_pos
      nlinarith
    · rename_i hs_lt
      simp only [decide_eq_true_eq, not_le] at hs_lt
      have hA_pos : 0 < 2 * ctx.prefixProd - ctx.sigmaPrefix := by omega
      set a := 2 * ctx.prefixProd - ctx.sigmaPrefix
      set s := ctx.sigmaPrefix
      set disc := s * s + 4 * a * (s - 1)
      have ha_eq : a * (q * q) = s * q + (s - 1) := by
        have h1 : a + s = 2 * ctx.prefixProd := by omega
        zify [hs_pos] at h1 hqpn_eq ⊢
        nlinarith
      have h2aq_ge_s : s ≤ 2 * a * q := by
        have hq1 : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
        nlinarith
      have hsq : (2 * a * q - s) * (2 * a * q - s) = disc := by
        dsimp only [disc]
        zify [h2aq_ge_s, hs_pos] at ha_eq ⊢
        nlinarith
      have hsqrt_eq : Nat.sqrt disc = 2 * a * q - s := by
        rw [← hsq, Nat.sqrt_eq]
      have hrr : (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = false := by
        simp [hsqrt_eq, hsq]
      have hsr_eq : s + Nat.sqrt disc = 2 * a * q := by
        rw [hsqrt_eq]
        omega
      have hmod0 : (!((s + Nat.sqrt disc) % (2 * a) == 0)) = false := by
        rw [hsr_eq]
        have : (2 * a * q) % (2 * a) = 0 := Nat.mul_mod_right (2 * a) q
        simp [this]
      have hq_div : (s + Nat.sqrt disc) / (2 * a) = q := by
        rw [hsr_eq]
        exact Nat.mul_div_cancel_left q (by omega)
      change (if (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = true then true
        else if (!((s + Nat.sqrt disc) % (2 * a) == 0)) = true then true
        else decide ((s + Nat.sqrt disc) / (2 * a) < m) ||
          decide (bound < ctx.prefixProd * (((s + Nat.sqrt disc) / (2 * a)) * ((s + Nat.sqrt disc) / (2 * a)))) ||
          !(isPrimeBool ((s + Nat.sqrt disc) / (2 * a)) && ((s + Nat.sqrt disc) / (2 * a)) % 2 == 1) ||
          ctx.hasExactPrime ((s + Nat.sqrt disc) / (2 * a)) ||
          ctx.excluded.any (fun p => p == ((s + Nat.sqrt disc) / (2 * a)))) = true at hcheck
      rw [hrr, hmod0, hq_div] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
      have hq_not_exact : ctx.hasExactPrime q = false := by
        cases h : ctx.hasExactPrime q
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨q', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          subst heq
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
      have hq_not_excl : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hm, heq⟩
          simp only [beq_iff_eq] at heq
          subst heq
          exact hctx.excluded_not_dvd p hm (by rw [hNq]; exact dvd_mul_of_dvd_right (dvd_mul_left p p) _)
      have hq_prime_b : isPrimeBool q = true := isPrimeBool_complete hq_prime
      have hq_odd_b : (q % 2 == 1) = true := by simp [hq_odd]
      rcases hcheck with (((h1 | h2) | (h3 | h4)) | h5) | h6
      · omega
      · rw [← hNq] at h2; omega
      · rw [hq_prime_b] at h3; exact Bool.noConfusion h3
      · rw [hq_odd_b] at h4; exact Bool.noConfusion h4
      · rw [hq_not_exact] at h5; exact Bool.noConfusion h5
      · rw [hq_not_excl] at h6; exact Bool.noConfusion h6

lemma checkTwoPrimeLoop_at {ctx : BranchCtx} {bound pStart pMax fuel p : Nat}
    (hloop : checkTwoPrimeLoop ctx bound pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold checkTwoPrimeLoop at hloop
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq,
      nat_mul_eq] at hloop
    split at hloop
    · rename_i hgt; simp only [decide_eq_true_eq] at hgt; omega
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : p = pStart
      · subst heq
        have hthis := hloop.1
        split at hthis
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hthis
          refine ⟨hthis.1, ?_⟩
          rcases hthis.2 with h1 | h2
          · left; have : p * p * (p * p) = p * p * p * p := by ring
            rw [this] at h1; exact h1
          · right; have : p * p * (p * p) = p * p * p * p := by ring
            rw [this] at h2; exact h2
        · rename_i hneg
          exfalso
          exact hneg (by simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl])
      · exact ih hloop.2 (by omega) (by omega) (by omega)

lemma allUnassignedPrimesPresentLoop_at {ps : List Nat} {ctx : BranchCtx}
    {pStart pMax fuel p : Nat}
    (hloop : allUnassignedPrimesPresentLoop ps ctx pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    p ∈ ps := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold allUnassignedPrimesPresentLoop at hloop
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq] at hloop
    split at hloop
    · rename_i hgt; simp only [decide_eq_true_eq] at hgt; omega
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : p = pStart
      · subst heq
        have hthis := hloop.1
        split at hthis
        · simp only [List.any_eq_true, beq_iff_eq] at hthis
          rcases hthis with ⟨p', hmem, rfl⟩
          exact hmem
        · rename_i hneg
          exfalso
          exact hneg (by simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl])
      · exact ih hloop.2 (by omega) (by omega) (by omega)


end UALBF.Certificate.Soundness
