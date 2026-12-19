import Quasiperfect.Kernel.Soundness.LeafModular.Parity

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness UALBF.QPN.Bipartition

theorem checkLeaf_mod16Conservation_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod16Conservation zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have h16 : sigma N % 16 = 3 := UALBF.QPN.Obstruction.qpn_mod_16_eq_3 h_qpn
  have hcons :
      (∑ p ∈ N.primeFactors,
        NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 4 = 1 :=
    UALBF.QPN.PrasadSunitha.qpn_mod16_conservation h_qpn
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
      have hN_pref : N = ctx.prefixProd := by simpa using hNz
      have hsig_eq : sigma N = ctx.sigmaPrefix := by rw [hN_pref, ← hctx.prefix_sigma]
      rw [← hsig_eq] at hleaf
      exact hleaf h16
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
        exact hleaf h16
  | none =>
    rw [hfs] at hleaf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨hpref_ne3, ⟨hhi_empty, hno_odd⟩ | ⟨⟨hpref_mod4, hhi_no1⟩, hno_fits⟩⟩
    · have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
      have hN_eq_pref : N = ctx.prefixProd := by
        have hN_div : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hquot_pos : 0 < N / ctx.prefixProd :=
          Nat.div_pos (Nat.le_of_dvd h_qpn.1 hctx.prefix_dvd) hctx.prefix_pos
        by_contra hne
        have hquot_ne1 : N / ctx.prefixProd ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hN_div
          exact hne hN_div
        obtain ⟨q, hq_prime, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd hquot_ne1
        have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hctx.prefix_dvd)
        have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
          intro hq_pref
          have hq_dvd_gcd : q ∣ ctx.prefixProd.gcd (N / ctx.prefixProd) :=
            Nat.dvd_gcd hq_pref hq_dvd_quot
          rw [hctx.prefix_coprime.gcd_eq_one] at hq_dvd_gcd
          have := Nat.le_of_dvd (by decide) hq_dvd_gcd
          have := hq_prime.two_le
          omega
        have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by rw [hhi_nil]; intro k; simp
        have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd_N hq_not_pref hnot_hi
        have hq_odd : q % 2 = 1 := by
          have ⟨hodd, _⟩ := qpn_is_odd_square h_qpn
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd_N with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
        have hnext_spec : ∀ m, nextOdd m % 2 = 1 ∧ ∀ x, m ≤ x → x % 2 = 1 → nextOdd m ≤ x := by
          intro m
          unfold nextOdd
          simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq]
          split <;> exact ⟨by omega, fun x _ _ => by omega⟩
        have hq0_le : nextOdd (max 3 ctx.minPrime) ≤ q :=
          (hnext_spec (max 3 ctx.minPrime)).2 q (Nat.max_le.mpr ⟨hq_ge3, hq_min⟩) hq_odd
        have hq0_odd : nextOdd (max 3 ctx.minPrime) % 2 = 1 :=
          (hnext_spec (max 3 ctx.minPrime)).1
        have hforced_q2 : ctx.forcedDiv * (q * q) ≤ N := by
          have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
          have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd_N)
          have hq2_dvd : q * q ∣ N := by
            rcases hqm with ⟨k, rfl⟩
            rw [hm_sq]
            exact ⟨k * k, by ring⟩
          have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
            have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
            exact h1.mul_right h1
          have hcop_forced : ctx.forcedDiv.Coprime (q * q) := by
            unfold BranchCtx.forcedDiv
            rw [hhi_nil]
            simpa [higherDivProd] using hcop_pref
          have hmul_dvd : ctx.forcedDiv * (q * q) ∣ N :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_forced (forcedDiv_dvd hctx) hq2_dvd
          exact Nat.le_of_dvd h_qpn.1 hmul_dvd
        have haux_contra : ∀ (fuel q0 : Nat),
            noOddPrimeFitsAux ctx bound ctx.forcedDiv q0 fuel = true →
            q0 % 2 = 1 → q0 ≤ q → False := by
          intro fuel
          induction fuel with
          | zero =>
            intro q0 h0 _ hq0_le'
            unfold noOddPrimeFitsAux at h0
            simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h0
            have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le' hq0_le')
            omega
          | succ fuel' ih =>
            intro q0 hs hq0_2 hq0_le'
            unfold noOddPrimeFitsAux at hs
            rw [cond_eq_ite] at hs
            split at hs
            · rename_i hlt
              simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at hlt
              have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le' hq0_le')
              omega
            · rw [cond_eq_ite] at hs
              split at hs
              · exact Bool.false_ne_true hs
              · rename_i hnot_cand
                have hne' : q0 ≠ q := by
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
                      exact hq_not_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                  have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                    cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                    · rfl
                    · exfalso
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨r, hrmem, rfl⟩
                      exact hctx.excluded_not_dvd r hrmem hq_dvd_N
                  rw [hp_b, hnot_ex, hnot_excl]
                  rfl
                exact ih (q0 + 2) hs (by omega) (by omega)
        exact haux_contra 64 (nextOdd (max 3 ctx.minPrime)) hno_odd hq0_odd hq0_le
      have hsig_eq : sigma N = ctx.sigmaPrefix := by rw [hN_eq_pref, ← hctx.prefix_sigma]
      rw [← hsig_eq] at hpref_ne3
      exact hpref_ne3 h16
    · have hno_mod4_1_suffix : ∀ q ∈ (N / ctx.prefixProd).primeFactors, q % 4 ≠ 1 := by
        intro q hq hq4
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hq_dvd_quot : q ∣ N / ctx.prefixProd := (Nat.mem_primeFactors.mp hq).2.1
        have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hctx.prefix_dvd)
        have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
          intro hq_pref
          have hq_dvd_gcd : q ∣ ctx.prefixProd.gcd (N / ctx.prefixProd) :=
            Nat.dvd_gcd hq_pref hq_dvd_quot
          rw [hctx.prefix_coprime.gcd_eq_one] at hq_dvd_gcd
          have := Nat.le_of_dvd (by decide) hq_dvd_gcd
          have := hq_prime.two_le
          omega
        have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
          intro k hmem
          rw [List.all_eq_true] at hhi_no1
          have hbad := hhi_no1 (q, k) hmem
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
          exact hbad hq4
        have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd_N hq_not_pref hnot_hi
        have hq_ge5 : 5 ≤ q := by have := hq_prime.two_le; omega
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
          have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd_N)
          have hq2_dvd : q * q ∣ N := by
            rcases hqm with ⟨k, rfl⟩
            rw [hm_sq]
            exact ⟨k * k, by ring⟩
          have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
            have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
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
                      exact hq_not_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                  have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                    cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                    · rfl
                    · exfalso
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨r, hrmem, rfl⟩
                      exact hctx.excluded_not_dvd r hrmem hq_dvd_N
                  rw [hp_b, hnot_ex, hnot_excl]
                  rfl
                exact ih (q0 + 4) hs (by omega) (by omega)
        exact haux_contra 64 (nextMod4Eq1 (max 5 ctx.minPrime)) hno_fits hq1_mod4 hq1_le
      have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
        (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      have hquot_ne0 : N / ctx.prefixProd ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd h_qpn.1 hctx.prefix_dvd) hctx.prefix_pos
        omega
      have hpf_union :
          N.primeFactors = ctx.prefixProd.primeFactors ∪ (N / ctx.prefixProd).primeFactors := by
        conv_lhs => rw [hN_eq]
        exact Nat.primeFactors_mul hctx.prefix_pos.ne' hquot_ne0
      have hpf_disj : Disjoint ctx.prefixProd.primeFactors (N / ctx.prefixProd).primeFactors :=
        hctx.prefix_coprime.disjoint_primeFactors
      have hsum_split :
          ∑ p ∈ N.primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p))) =
          (∑ p ∈ ctx.prefixProd.primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) +
          (∑ p ∈ (N / ctx.prefixProd).primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) := by
        rw [hpf_union, Finset.sum_union hpf_disj]
      have hpref_sub : ctx.prefixProd.primeFactors ⊆ N.primeFactors := by
        rw [hpf_union]; exact Finset.subset_union_left
      have hsuff_sub : (N / ctx.prefixProd).primeFactors ⊆ N.primeFactors := by
        rw [hpf_union]; exact Finset.subset_union_right
      have hpref_sigma_prod :
          ctx.sigmaPrefix =
            ∏ p ∈ ctx.prefixProd.primeFactors, sigma (p ^ (N.factorization p)) := by
        have hfac_eq : ∀ p ∈ ctx.prefixProd.primeFactors,
            N.factorization p = ctx.prefixProd.factorization p := by
          intro p hp
          have hnot_q : p ∉ (N / ctx.prefixProd).primeFactors :=
            Finset.disjoint_left.mp hpf_disj hp
          have hq0 : (N / ctx.prefixProd).factorization p = 0 :=
            Finsupp.notMem_support_iff.mp hnot_q
          conv_lhs => rw [hN_eq]
          rw [Nat.factorization_mul hctx.prefix_pos.ne' hquot_ne0, Finsupp.add_apply, hq0, add_zero]
        rw [hctx.prefix_sigma]
        have hprod := UALBF.QPN.HagisCohen.sigma_prodPow
          (N := ctx.prefixProd) (T := ctx.prefixProd.primeFactors) Finset.Subset.rfl
        rw [UALBF.QPN.HagisCohen.prodPow_full hctx.prefix_pos.ne'] at hprod
        rw [hprod]
        exact Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      have hpref_chi_eq :
          NumberTheory.Arithmetic.chi16 ctx.sigmaPrefix =
            (∑ p ∈ ctx.prefixProd.primeFactors,
              NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 4 := by
        rw [hpref_sigma_prod]
        exact NumberTheory.Arithmetic.prod_mod_16_of_mod_8 ctx.prefixProd.primeFactors
          (fun p => sigma (p ^ (N.factorization p)))
          (fun p hp => UALBF.QPN.Valuation.qpn_sigma_pp_mod_8 h_qpn (hpref_sub hp))
      have hpref_chi_even :
          (∑ p ∈ ctx.prefixProd.primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 2 = 0 := by
        have hmod16 : ctx.sigmaPrefix % 16 = 1 ∨ ctx.sigmaPrefix % 16 = 5 ∨
            ctx.sigmaPrefix % 16 = 9 ∨ ctx.sigmaPrefix % 16 = 13 := by omega
        have hchi_even : NumberTheory.Arithmetic.chi16 ctx.sigmaPrefix % 2 = 0 := by
          unfold NumberTheory.Arithmetic.chi16
          rcases hmod16 with h | h | h | h <;> simp [h]
        omega
      have hsuff_chi_even :
          (∑ p ∈ (N / ctx.prefixProd).primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 2 = 0 := by
        have hterm : ∀ p ∈ (N / ctx.prefixProd).primeFactors,
            NumberTheory.Arithmetic.chi16 (sigma (p ^ (N.factorization p))) % 2 = 0 := by
          intro p hp
          have hpN : p ∈ N.primeFactors := hsuff_sub hp
          have hprime := Nat.prime_of_mem_primeFactors hpN
          have hodd := UALBF.QPN.Valuation.qpn_prime_odd h_qpn hpN
          have hp4_ne1 := hno_mod4_1_suffix p hp
          have hp4_eq3 : p % 4 = 3 := by omega
          obtain ⟨k, hk⟩ := UALBF.QPN.BasicProperties.qpn_factorization_even h_qpn p
          have h8 := UALBF.QPN.Valuation.sigma_pp_even_mod_8 (k := k) hprime hodd
          have hmod4 : sigma (p ^ (N.factorization p)) % 4 = 1 := by
            rw [hk]
            have hmul : (k * (p + 1)) % 4 = 0 := by
              rw [Nat.mul_mod]
              have : (p + 1) % 4 = 0 := by omega
              simp [this]
            omega
          have hmod16 : sigma (p ^ (N.factorization p)) % 16 = 1 ∨
              sigma (p ^ (N.factorization p)) % 16 = 5 ∨
              sigma (p ^ (N.factorization p)) % 16 = 9 ∨
              sigma (p ^ (N.factorization p)) % 16 = 13 := by omega
          unfold NumberTheory.Arithmetic.chi16
          rcases hmod16 with h | h | h | h <;> simp [h]
        have hsum_even : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
            (∀ x ∈ S, f x % 2 = 0) → (∑ x ∈ S, f x) % 2 = 0 := by
          intro S f hf
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have hfa := hf a (Finset.mem_insert_self a s)
            have hfs := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
            omega
        exact hsum_even _ _ hterm
      rw [hsum_split] at hcons
      omega



end UALBF.Certificate.Soundness
