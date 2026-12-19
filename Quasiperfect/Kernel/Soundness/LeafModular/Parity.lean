import Quasiperfect.Kernel.Soundness.LeafModular.Touchard

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness UALBF.QPN.Bipartition

theorem checkLeaf_specialFactorParity_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.specialFactorParity zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_special : Odd (UALBF.QPN.PrasadSunitha.specialFactors N).card :=
    UALBF.QPN.PrasadSunitha.qpn_odd_special_factors h_qpn
  have hcount_eq_filter :
      countSpecialExact ctx.exactVals =
        (ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
    have hfold : ∀ (xs : List (Nat × Nat)) (init : Nat),
        xs.foldl
          (fun acc pe =>
            cond (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1)
              (Nat.add acc 1) acc)
          init =
        init + (xs.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons pe rest ih =>
        intro init
        rw [List.foldl_cons, List.filter_cons]
        have hcond :
            (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1) =
              (pe.1 % 4 == 1 && pe.2 % 2 == 1) := by
          simp [nat_beq_eq_beq, nat_mod_eq]
        rw [hcond]
        cases hpe : (pe.1 % 4 == 1 && pe.2 % 2 == 1)
        · simpa [cond_eq_ite] using ih init
        · rw [cond_eq_ite, if_pos rfl, if_pos rfl, nat_add_eq, ih (init + 1), List.length_cons]
          omega
    unfold countSpecialExact
    simpa using hfold ctx.exactVals 0
  have hcard_of_sub :
      (∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd) →
      (UALBF.QPN.PrasadSunitha.specialFactors N).card = countSpecialExact ctx.exactVals := by
    intro hsub
    let filt := ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)
    let ps := filt.map Prod.fst
    have hps_nodup : ps.Nodup :=
      hctx.exact_nodup.sublist ((List.filter_sublist).map Prod.fst)
    have hset_eq : UALBF.QPN.PrasadSunitha.specialFactors N = ps.toFinset := by
      ext q
      simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
        Nat.mem_primeFactors, List.mem_toFinset, ps, filt, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩
        have hq_pref : q ∣ ctx.prefixProd := hsub q (by
          simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
            Nat.mem_primeFactors]
          exact ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩)
        rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he_mem⟩
        rcases hctx.exact_valid q e he_mem with ⟨_, _, _, hex⟩
        have hfac_eq : N.factorization q = 2 * e := by
          have hle : 2 * e ≤ N.factorization q :=
            (hq_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
          have hlt : ¬ (2 * e + 1 ≤ N.factorization q) := fun h =>
            hex.2 ((hq_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
          omega
        refine ⟨(q, e), ⟨he_mem, hq4, by omega⟩, rfl⟩
      · rintro ⟨⟨p, e⟩, ⟨hmem, hp4, he2⟩, rfl⟩
        dsimp only at hp4 he2 ⊢
        rcases hctx.exact_valid p e hmem with ⟨hp_prime, _, he1, hex⟩
        have hN_ne : N ≠ 0 := by have := h_qpn.1; omega
        have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hex.1
        have hfac_eq : N.factorization p = 2 * e := by
          have hle : 2 * e ≤ N.factorization p :=
            (hp_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
          have hlt : ¬ (2 * e + 1 ≤ N.factorization p) := fun h =>
            hex.2 ((hp_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
          omega
        exact ⟨⟨hp_prime, hp_dvd, hN_ne⟩, hp4, by omega⟩
    rw [hset_eq, List.toFinset_card_of_nodup hps_nodup, List.length_map, hcount_eq_filter]
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hleaf
      have hN_pref : N = ctx.prefixProd := by simpa using hNz
      have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
        intro q hq
        rw [← hN_pref]
        exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
      have hcard := hcard_of_sub hsub
      rw [← hcard] at hleaf
      rcases hodd_special with ⟨k, hk⟩
      omega
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
      cases hsig : sigmaSquareWithWitness z zWitness with
      | none =>
        rw [hsig] at hleaf
        simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
          cases k with
          | zero => rfl
          | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hctx.prefix_sigma, ← hdiv_eq]
          conv_lhs => rw [hN_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
        have hsig_eq : sigZ2 = sigma (z * z) :=
          WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
        rw [hsig_eq, ← hsigma_mul] at hleaf
        have hmod4 : sigma N % 4 = 3 := UALBF.QPN.Obstruction.qpn_mod_4_eq_3 h_qpn
        exact hleaf hmod4
  | none =>
    rw [hfs] at hleaf
    simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨hhi_no1, hno_fits⟩, heven⟩
    have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
      intro q hq
      by_contra hnot_pref
      have hq_pf := (Finset.mem_filter.mp hq).1
      have hq4 : q % 4 = 1 := (Finset.mem_filter.mp hq).2.1
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
      have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq_pf).2.1
      have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
        intro k hmem
        rw [List.all_eq_true] at hhi_no1
        have hbad := hhi_no1 (q, k) hmem
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
        exact hbad hq4
      have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd hnot_pref hnot_hi
      have hq_ge5 : 5 ≤ q := by
        have := hq_prime.two_le
        omega
      have hq1_spec : ∀ m, nextMod4Eq1 m % 4 = 1 ∧ ∀ x, m ≤ x → x % 4 = 1 → nextMod4Eq1 m ≤ x := by
        intro m
        unfold nextMod4Eq1
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq]
        split
        · exact ⟨by omega, fun x _ _ => by omega⟩
        · split
          · exact ⟨by omega, fun x _ _ => by omega⟩
          · split
            · exact ⟨by omega, fun x _ _ => by omega⟩
            · exact ⟨by omega, fun x _ _ => by omega⟩
      have hq1_le : nextMod4Eq1 (max 5 ctx.minPrime) ≤ q :=
        (hq1_spec (max 5 ctx.minPrime)).2 q (Nat.max_le.mpr ⟨hq_ge5, hq_min⟩) hq4
      have hq1_mod4 : nextMod4Eq1 (max 5 ctx.minPrime) % 4 = 1 :=
        (hq1_spec (max 5 ctx.minPrime)).1
      have hforced_q2 : ctx.forcedDiv * (q * q) ≤ N := by
        have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
        have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd)
        have hq2_dvd : q * q ∣ N := by
          rcases hqm with ⟨k, rfl⟩
          rw [hm_sq]
          exact ⟨k * k, by ring⟩
        have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
          have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hnot_pref).symm
          exact h1.mul_right h1
        have hcop_hi : (higherDivProd ctx.higherDivs).Coprime (q * q) := by
          have hq_not_map : q ∉ ctx.higherDivs.map Prod.fst := by
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨⟨p', k'⟩, hpk, rfl⟩
            exact hnot_hi k' hpk
          have h1 : q.Coprime (higherDivProd ctx.higherDivs) :=
            higherDivProd_coprime_prime hq_prime ctx.higherDivs
              (fun p k hm => (hctx.higher_valid p k hm).1) hq_not_map
          exact h1.symm.mul_right h1.symm
        have hcop_forced : ctx.forcedDiv.Coprime (q * q) := by
          unfold BranchCtx.forcedDiv
          exact hcop_pref.mul_left hcop_hi
        have hmul_dvd : ctx.forcedDiv * (q * q) ∣ N :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_forced (forcedDiv_dvd hctx) hq2_dvd
        exact Nat.le_of_dvd h_qpn.1 hmul_dvd
      have haux_contra : ∀ (fuel q0 : Nat),
          noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q0 fuel = true →
          q0 % 4 = 1 → q0 ≤ q → False := by
        intro fuel
        induction fuel with
        | zero =>
          intro q0 h0 _ hq0_le
          unfold noMod4Eq1PrimeFitsAux at h0
          simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h0
          have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
          omega
        | succ fuel' ih =>
          intro q0 hs hq0_4 hq0_le
          unfold noMod4Eq1PrimeFitsAux at hs
          rw [cond_eq_ite] at hs
          split at hs
          · rename_i hlt
            simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at hlt
            have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
            omega
          · rw [cond_eq_ite] at hs
            split at hs
            · exact Bool.false_ne_true hs
            · rename_i hnot_cand
              have hne : q0 ≠ q := by
                intro heq
                subst heq
                apply hnot_cand
                have hp_b : isPrimeBool q0 = true := isPrimeBool_complete hq_prime
                have hnot_ex : ctx.hasExactPrime q0 = false := by
                  cases h : ctx.hasExactPrime q0
                  · rfl
                  · exfalso
                    unfold BranchCtx.hasExactPrime at h
                    simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                    rcases h with ⟨⟨p', e'⟩, hmem, rfl⟩
                    exact hnot_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                  cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                  · rfl
                  · exfalso
                    simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                    rcases h with ⟨r, hrmem, rfl⟩
                    exact hctx.excluded_not_dvd r hrmem hq_dvd
                rw [hp_b, hnot_ex, hnot_excl]
                rfl
              exact ih (q0 + 4) hs (by omega) (by omega)
      exact haux_contra 64 (nextMod4Eq1 (max 5 ctx.minPrime)) hno_fits hq1_mod4 hq1_le
    have hcard := hcard_of_sub hsub
    rw [← hcard] at heven
    rcases hodd_special with ⟨k, hk⟩
    omega



end UALBF.Certificate.Soundness
