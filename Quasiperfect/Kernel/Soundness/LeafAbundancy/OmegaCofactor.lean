import Quasiperfect.Kernel.Soundness.LeafAbundancy.Helpers
import Quasiperfect.Kernel.WitnessSoundness
import Quasiperfect.UpperBoundByOmega
import Quasiperfect.CofactorIdentity
/-!
# Soundness of Prefix-Aware `omegaCeiling` and Generalized `cofactorPowDvd` Leaves

Proves `checkLeaf_omegaCeiling_sound` (backed by `qpn_prefix_upper_bound_le` and
`qpn_ctx_omega_branch_close`) and `checkLeaf_cofactorPowDvd_sound` (backed by
`qpn_cofactor_pow_dvd` and `qpn_cofactor_pow_sq_bound`) for `UALBF.Certificate.checkLeaf`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

/-- Soundness of the prefix-aware `omegaCeiling` leaf rule, backed by
    `qpn_prefix_upper_bound_le` (when `m > 0`) and `qpn_ctx_omega_branch_close` (when `m = 0`). -/
theorem checkLeaf_omegaCeiling_sound {primeLimit : Nat} {components : List Nat}
    {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.omegaCeiling primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  dsimp only at hleaf
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, Nat.blt_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hplim, hceil⟩, hex_in⟩, hhi_in⟩, hall_odd⟩
  have hforced_dvd : ctx.forcedDiv ∣ N := forcedDiv_dvd hctx
  have hforced_pos : 0 < ctx.forcedDiv := Nat.pos_of_dvd_of_pos hforced_dvd h_qpn.1
  have hsub : N.primeFactors ⊆ components.toFinset := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [List.mem_toFinset]
    by_cases hq_pref : q ∣ ctx.prefixProd
    · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
      rw [List.all_eq_true] at hex_in
      have hmem_c := hex_in (q, e) he
      rw [List.any_eq_true] at hmem_c
      rcases hmem_c with ⟨c, hcmem, hcq⟩
      simp only [beq_iff_eq] at hcq
      subst hcq
      exact hcmem
    · by_cases hq_hi : ∃ k, (q, k) ∈ ctx.higherDivs
      · rcases hq_hi with ⟨k, hk⟩
        rw [List.all_eq_true] at hhi_in
        have hmem_c := hhi_in (q, k) hk
        rw [List.any_eq_true] at hmem_c
        rcases hmem_c with ⟨c, hcmem, hcq⟩
        simp only [beq_iff_eq] at hcq
        subst hcq
        exact hcmem
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2
            subst h2
            rcases hodd with ⟨k, hk⟩
            rcases hq_dvd with ⟨j, hj⟩
            omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
          cases h : ctx.excluded.any (fun p => p == q)
          · rfl
          · exfalso
            rw [List.any_eq_true] at h
            rcases h with ⟨p, hpmem, hpq⟩
            simp only [beq_iff_eq] at hpq
            subst hpq
            exact hctx.excluded_not_dvd p hpmem hq_dvd
        have hq_not_hi_prod : ¬ (q ∣ higherDivProd ctx.higherDivs) := by
          have haux : ∀ (hs : List (Nat × Nat)) (acc : Nat),
              ¬ (q ∣ acc) → (∀ k, (q, k) ∉ hs) →
              (∀ pk ∈ hs, pk.1.Prime) →
              ¬ (q ∣ hs.foldl (fun a pk => Nat.mul a (Nat.pow pk.1 pk.2)) acc) := by
            intro hs
            induction hs with
            | nil => intro acc hacc _ _; exact hacc
            | cons pk rest ih =>
              intro acc hacc hnot hpr
              simp only [List.foldl_cons, nat_mul_eq, nat_pow_eq]
              apply ih
              · intro hd
                rcases hq_prime.dvd_mul.mp hd with h1 | h2
                · exact hacc h1
                · have hp_pr := hpr pk (List.mem_cons_self ..)
                  have heq := (Nat.prime_dvd_prime_iff_eq hq_prime hp_pr).mp
                    (hq_prime.dvd_of_dvd_pow h2)
                  exact hnot pk.2 (by rw [heq]; exact List.mem_cons_self ..)
              · intro k hk; exact hnot k (List.mem_cons_of_mem _ hk)
              · intro x hx; exact hpr x (List.mem_cons_of_mem _ hx)
          exact haux ctx.higherDivs 1 hq_prime.not_dvd_one
            (fun k hk => hq_hi ⟨k, hk⟩) (fun pk hpk => (hctx.higher_valid pk.1 pk.2 hpk).1)
        have hq_not_forced : ¬ (q ∣ ctx.forcedDiv) := by
          unfold BranchCtx.forcedDiv
          rw [nat_mul_eq]
          intro hd
          rcases hq_prime.dvd_mul.mp hd with h1 | h2
          · exact hq_pref h1
          · exact hq_not_hi_prod h2
        have hq_sq_dvd : q ^ 2 ∣ N / ctx.forcedDiv := by
          rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
          have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
          have hq2_dvd_N : q ^ 2 ∣ N := by
            rcases hq_dvd_m with ⟨r, hr⟩
            exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
          have hcop_q_forced : (q ^ 2).Coprime ctx.forcedDiv :=
            Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_not_forced)
          have hN_eq : N = ctx.forcedDiv * (N / ctx.forcedDiv) :=
            (Nat.mul_div_cancel' hforced_dvd).symm
          rw [hN_eq] at hq2_dvd_N
          exact hcop_q_forced.dvd_of_dvd_mul_left hq2_dvd_N
        have hNR_pos : 0 < N / ctx.forcedDiv := by
          have hN_eq : N = ctx.forcedDiv * (N / ctx.forcedDiv) :=
            (Nat.mul_div_cancel' hforced_dvd).symm
          have hpos := h_qpn.1
          rw [hN_eq] at hpos
          exact Nat.pos_of_mul_pos_left hpos
        have hq_sq_le : q * q ≤ bound / ctx.forcedDiv := by
          have h1 : q * q ≤ N / ctx.forcedDiv := by
            have := Nat.le_of_dvd hNR_pos hq_sq_dvd
            simpa [sq] using this
          have h2 : N / ctx.forcedDiv ≤ bound / ctx.forcedDiv :=
            Nat.div_le_div_right hN_le
          omega
        have hq_le_lim : q ≤ primeLimit := by
          by_contra hgt
          have h1 : primeLimit + 1 ≤ q := by omega
          have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
          omega
        unfold allUnexcludedOddPrimesIn at hall_odd
        rw [List.all_eq_true] at hall_odd
        have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
        simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
          hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
          List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
  have hcard : N.primeFactors.card ≤ components.length :=
    le_trans (Finset.card_le_card hsub) (List.toFinset_card_le components)
  cases hm : Nat.blt 0 (components.length - ctx.exactVals.length) with
  | true =>
    rw [hm, cond_true] at hceil
    have hm1 : 1 ≤ components.length - ctx.exactVals.length := Nat.blt_eq.mp hm
    have hceil_le :
        UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore
          (components.length - ctx.exactVals.length) ctx.prefixProd ctx.sigmaPrefix ≤ ctx.forcedDiv :=
      Nat.ble_eq.mp hceil
    rw [UALBF.QPN.UpperBoundByOmega.omegaUpperBoundAuxCore_eq, hctx.prefix_sigma] at hceil_le
    set S := (ctx.exactVals.map Prod.fst).toFinset
    have hS_sub : S ⊆ N.primeFactors := by
      intro p hp
      rw [List.mem_toFinset, List.mem_map] at hp
      rcases hp with ⟨⟨p', e'⟩, hmem, rfl⟩
      rcases hctx.exact_valid p' e' hmem with ⟨hp_pr, _, he1, hex⟩
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p' (by omega)) hex.1, h_qpn.1.ne'⟩
    have hS_card : S.card = ctx.exactVals.length := by
      rw [List.toFinset_card_of_nodup hctx.exact_nodup, List.length_map]
    have hcard_sdiff : (N.primeFactors \ S).card ≤ components.length - ctx.exactVals.length := by
      have hsplit := Finset.card_sdiff_add_card_eq_card hS_sub
      omega
    have hpref_pf : ctx.prefixProd.primeFactors = S := by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp_pr, hp_dvd, _⟩
        rcases (hctx.prefix_prime_dvd p hp_pr).mp hp_dvd with ⟨e, he⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, e), he, rfl⟩)
      · intro hp
        rw [List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨⟨p', e'⟩, hmem, rfl⟩
        rcases hctx.exact_valid p' e' hmem with ⟨hp_pr, _, _, _⟩
        exact ⟨hp_pr, (hctx.prefix_prime_dvd p' hp_pr).mpr ⟨e', hmem⟩, hctx.prefix_pos.ne'⟩
    have hprod_eq : ∏ p ∈ S, p ^ N.factorization p = ctx.prefixProd := by
      have hpf_prod : ∏ p ∈ ctx.prefixProd.primeFactors, p ^ ctx.prefixProd.factorization p =
          ctx.prefixProd := Nat.prod_factorization_pow_eq_self hctx.prefix_pos.ne'
      rw [← hpf_prod, hpref_pf]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hp_dvd : p ∣ ctx.prefixProd := by
        rw [← hpref_pf] at hp
        exact Nat.dvd_of_mem_primeFactors hp
      have hp_not_rem : ¬ (p ∣ N / ctx.prefixProd) := fun hd =>
        hp_pr.not_dvd_one (by
          have h1 := Nat.dvd_gcd hp_dvd hd
          rwa [hctx.prefix_coprime.gcd_eq_one] at h1)
      have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
        (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      have hR_ne : N / ctx.prefixProd ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hN_eq; exact h_qpn.1.ne' hN_eq
      have hfac_eq : N.factorization p = ctx.prefixProd.factorization p := by
        rw [hN_eq, Nat.factorization_mul hctx.prefix_pos.ne' hR_ne, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_rem, add_zero]
      rw [hfac_eq]
    have hlt := UALBF.QPN.UpperBoundByOmega.qpn_prefix_upper_bound_le h_qpn hm1 hS_sub hcard_sdiff
    rw [hprod_eq] at hlt
    have hforced_le_N : ctx.forcedDiv ≤ N := Nat.le_of_dvd h_qpn.1 hforced_dvd
    omega
  | false =>
    rw [hm, cond_false] at hceil
    have hceil_le :
        UALBF.QPN.UpperBoundByOmega.omegaUpperBound components.length ≤ ctx.forcedDiv :=
      Nat.ble_eq.mp hceil
    exact UALBF.QPN.UpperBoundByOmega.qpn_ctx_omega_branch_close hctx h_qpn hcard hceil_le

/-- Soundness of the generalized `cofactorPowDvd` leaf rule, backed by `qpn_cofactor_pow_dvd`
    (full leaf) and `qpn_cofactor_pow_sq_bound` (partial prefix via `N ≤ bound`). -/
theorem checkLeaf_cofactorPowDvd_sound {p e : Nat} {zWitness : Option FactorCert}
    {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.cofactorPowDvd p e zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  rw [Bool.and_eq_true] at hleaf
  rcases hleaf with ⟨hhas, hrest⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨hp_eq, he_eq⟩
  rw [hp_eq, he_eq] at hmem
  rcases hctx.exact_valid p e hmem with ⟨hp_prime, _hp_odd, he1, hexact⟩
  have hquad_contra :
      UALBF.QPN.ReflectiveCertCore.checkCofactorSqExceeds p (Nat.mul 2 e) bound = true → False := by
    intro hsq
    unfold UALBF.QPN.ReflectiveCertCore.checkCofactorSqExceeds at hsq
    simp only [nat_pow_eq, nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq,
      Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hsq
    have hbound := UALBF.QPN.CofactorIdentity.qpn_cofactor_pow_sq_bound h_qpn hp_prime he1 hexact
    have hbound' : (2 * p ^ (2 * e) - p) * (2 * p ^ (2 * e) - p) < p * p + 8 * N := by
      simpa [pow_two] using hbound
    omega
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hrest
    exact hquad_contra hrest
  | some z =>
    rw [hfs] at hrest
    dsimp only at hrest
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hrest
      exact hquad_contra hrest
    | some sigZ2 =>
      rw [hsig] at hrest
      rw [Bool.or_eq_true] at hrest
      rcases hrest with hfull | hsq
      · simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_pow_eq, nat_mod_eq,
          nat_div_eq, nat_add_eq, nat_sub_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] at hfull
        rcases hfull with ⟨⟨hsigP_pos, _hsigP_dvd⟩, hnot_dvd⟩
        have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
          cases k with
          | zero => rfl
          | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
        have hsigZ2_eq : sigZ2 = sigma (z * z) :=
          WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
        have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
        have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hexact.1
        have hp_mem : p ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, h_qpn.1.ne'⟩
        have hval_eq : N.factorization p = 2 * e := by
          have h1 : 2 * e ≤ N.factorization p :=
            (hp_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mp hexact.1
          have h2 : ¬ (2 * e + 1 ≤ N.factorization p) := fun h =>
            hexact.2 ((hp_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr h)
          omega
        have h2a_eq : 2 * (N.factorization p / 2) = 2 * e := by omega
        have hdvd := UALBF.QPN.CofactorIdentity.qpn_cofactor_pow_dvd h_qpn hp_mem
        dsimp only at hdvd
        rw [h2a_eq] at hdvd
        have hp_dvd_pref : p ∣ ctx.prefixProd := (hctx.prefix_prime_dvd p hp_prime).mpr ⟨e, hmem⟩
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        have hcop_pref_z2 : ctx.prefixProd.Coprime (z * z) := by
          rw [← hdiv_eq]; exact hctx.prefix_coprime
        have hp_not_dvd_z2 : ¬ (p ∣ z * z) := fun hd =>
          hp_prime.not_dvd_one (by
            have h1 := Nat.dvd_gcd hp_dvd_pref hd
            rwa [hcop_pref_z2.gcd_eq_one] at h1)
        have hpPow_cop_z2 : (p ^ (2 * e)).Coprime (z * z) :=
          Nat.Coprime.pow_left (2 * e) (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_z2)
        have hpPow_dvd_pref : p ^ (2 * e) ∣ ctx.prefixProd :=
          hpPow_cop_z2.dvd_of_dvd_mul_right (hNz ▸ hexact.1)
        set prefRest := ctx.prefixProd / p ^ (2 * e)
        have hpref_eq : ctx.prefixProd = p ^ (2 * e) * prefRest :=
          (Nat.mul_div_cancel' hpPow_dvd_pref).symm
        have hp_not_dvd_prefRest : ¬ (p ∣ prefRest) := by
          intro hd
          rcases hd with ⟨m, hm⟩
          have hnext : p ^ (2 * e + 1) ∣ ctx.prefixProd := by
            rw [hpref_eq, hm, pow_succ]
            exact ⟨m, by ring⟩
          exact hexact.2 (dvd_trans hnext hctx.prefix_dvd)
        have hpPow_cop_prefRest : (p ^ (2 * e)).Coprime prefRest :=
          Nat.Coprime.pow_left (2 * e) (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_prefRest)
        have hsig_pref : ctx.sigmaPrefix = sigmaPrimePow p (2 * e) * sigma prefRest := by
          rw [hctx.prefix_sigma, hpref_eq, sigmaPrimePow_eq_sigma hp_prime (2 * e)]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hpPow_cop_prefRest
        have hsig_prefRest : ctx.sigmaPrefix / sigmaPrimePow p (2 * e) = sigma prefRest := by
          rw [hsig_pref, Nat.mul_div_cancel_left _ hsigP_pos]
        have hN_div_pPow : N / p ^ (2 * e) = prefRest * (z * z) := by
          have hN_rearr : N = p ^ (2 * e) * (prefRest * (z * z)) := by
            rw [hNz, hpref_eq]; ring
          rw [hN_rearr, Nat.mul_div_cancel_left _ (Nat.pow_pos hp_prime.pos)]
        have hcop_prefRest_z2 : prefRest.Coprime (z * z) :=
          hcop_pref_z2.coprime_dvd_left (Nat.div_dvd_of_dvd hpPow_dvd_pref)
        have hsig_r : sigma (N / p ^ (2 * e)) = (ctx.sigmaPrefix / sigmaPrimePow p (2 * e)) * sigZ2 := by
          rw [hN_div_pPow, hsig_prefRest, hsigZ2_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hcop_prefRest_z2
        rw [hsig_r] at hdvd
        exact hnot_dvd (Nat.mod_eq_zero_of_dvd hdvd)
      · exact hquad_contra hsq

end UALBF.Certificate.Soundness
