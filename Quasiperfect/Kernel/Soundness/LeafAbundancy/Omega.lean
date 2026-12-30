import Quasiperfect.Kernel.Soundness.LeafAbundancy.Quadratic

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

theorem checkLeaf_prasadSunitha_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.prasadSunitha primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨⟨hex3, hex5⟩, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
  have hnot3 : ¬ (3 ∣ N) := by
    rw [List.any_eq_true] at hex3
    rcases hex3 with ⟨p, hpmem, hp3⟩
    simp only [beq_iff_eq] at hp3
    subst hp3
    exact hctx.excluded_not_dvd 3 hpmem
  have hnot5 : ¬ (5 ∣ N) := by
    rw [List.any_eq_true] at hex5
    rcases hex5 with ⟨p, hpmem, hp5⟩
    simp only [beq_iff_eq] at hp5
    subst hp5
    exact hctx.excluded_not_dvd 5 hpmem
  have hcop15 : N.gcd 15 = 1 := by
    have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
    have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
    have h15 : Nat.Coprime 15 N := Nat.Coprime.mul_left hcop3 hcop5
    exact h15.symm.gcd_eq_one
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
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1
        rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd
          simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd :=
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
  have hps := prasad_sunitha_component_bound_qpn_of_omega h_omega h_qpn hcop15 hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega


/-- Soundness of the `eulerCeiling` leaf rule. -/
theorem checkLeaf_eulerCeiling_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .eulerCeiling ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hleaf
  have hN_gt1 : N > 1 := by
    by_contra hle
    have hp_cases : N = 0 ∨ N = 1 := by omega
    rcases hp_cases with rfl | rfl
    · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2; revert h_eq; decide
    · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2; revert h_eq; decide
  have hps_nodup : ctx.assignedPrimes.Nodup := by
    unfold BranchCtx.assignedPrimes
    rw [List.nodup_append]
    refine ⟨hctx.exact_nodup, hctx.higher_nodup, ?_⟩
    intro p hp_ex q hq_hi h_eq
    subst h_eq
    rw [List.mem_map] at hp_ex hq_hi
    rcases hp_ex with ⟨⟨p1, e1⟩, hm1, rfl⟩
    rcases hq_hi with ⟨⟨p2, k2⟩, hm2, hp_eq⟩
    simp only at hp_eq
    subst hp_eq
    rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, _, _, hnot_pref⟩
    exact hnot_pref ((hctx.prefix_prime_dvd p2 hp_prime).mpr ⟨e1, hm1⟩)
  have hps_sub : ctx.assignedPrimes.toFinset ⊆ N.primeFactors := by
    intro p hp
    rw [List.mem_toFinset] at hp
    unfold BranchCtx.assignedPrimes at hp
    rw [List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨⟨p1, e1⟩, hm1, rfl⟩ | ⟨⟨p2, k2⟩, hm2, rfl⟩
    · rcases hctx.exact_valid p1 e1 hm1 with ⟨hp_prime, _, he1, hexact⟩
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p1 (by omega)) hexact.1, Nat.ne_of_gt h_qpn.1⟩
    · rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, hk2, hdvd, _⟩
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p2 (by omega)) hdvd, Nat.ne_of_gt h_qpn.1⟩
  have hnum_fold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc p => Nat.mul acc p) init = init * l.prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.prod_cons]
      rw [ih, nat_mul_eq, Nat.mul_assoc]
  have hden_fold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc p => Nat.mul acc (Nat.sub p 1)) init = init * (l.map (fun p => p - 1)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, nat_mul_eq, nat_sub_eq, Nat.mul_assoc]
  have hmap_prod : ∀ (f : Nat → Nat) (l : List Nat),
      l.Nodup → (l.map f).prod = ∏ p ∈ l.toFinset, f p := by
    intro f l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [Finset.prod_insert (by simp [hnd.1]), ih hnd.2]
  have hnum_q : (eulerProdNum ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, (p : ℚ) := by
    unfold eulerProdNum
    rw [hnum_fold, Nat.one_mul]
    have h_nat : ctx.assignedPrimes.prod = ∏ p ∈ ctx.assignedPrimes.toFinset, p := by
      have h := hmap_prod id ctx.assignedPrimes hps_nodup
      simpa using h
    rw [h_nat, Nat.cast_prod]
  have hden_q : (eulerProdDen ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) - 1) := by
    unfold eulerProdDen
    rw [hden_fold, Nat.one_mul, hmap_prod (fun p => p - 1) ctx.assignedPrimes hps_nodup,
      Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge1 : 1 ≤ p := by have := (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le; omega
    rw [Nat.cast_sub hp_ge1, Nat.cast_one]
  have hden_pos : (0 : ℚ) < (eulerProdDen ctx.assignedPrimes : ℚ) := by
    rw [hden_q]
    apply Finset.prod_pos
    intro p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le
    linarith
  have hratio_eq :
      (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [hnum_q, hden_q, Finset.prod_div_distrib]
  have h_mono :
      (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) ≤
      (N : ℚ) / (N.totient : ℚ) := by
    rw [hratio_eq]
    exact prefix_euler_prod_le_totient_ratio hN_gt1 hps_sub
  have h_primeDivides_dvd : ∀ q : Nat, ctx.primeDivides q = true → q ∣ N := by
    intro q hdivq
    unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdivq
    simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdivq
    rcases hdivq with ⟨⟨pq, eq⟩, hmq, rfl⟩ | ⟨⟨pq, kq⟩, hmq, rfl⟩
    · rcases hctx.exact_valid pq eq hmq with ⟨_, _, heq, hexq⟩
      exact dvd_trans (dvd_pow_self pq (by omega)) hexq.1
    · rcases hctx.higher_valid pq kq hmq with ⟨_, hkq, hdq, _⟩
      exact dvd_trans (dvd_pow_self pq (by omega)) hdq
  have h_ceil :
      (N : ℚ) / (N.totient : ℚ) <
      ((ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ)) ∧
      (0 : ℚ) < (ctx.eulerCeilingRat.2 : ℚ) := by
    unfold BranchCtx.eulerCeilingRat
    simp only [cond_eq_ite, nat_beq_eq_beq]
    split
    · rename_i hex357
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex357
      rcases hex357 with ⟨⟨⟨p3, hm3, rfl⟩, ⟨p5, hm5, rfl⟩⟩, ⟨p7, hm7, rfl⟩⟩
      have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
      have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 hm5
      have hnot7 : ¬ (7 ∣ N) := hctx.excluded_not_dvd 7 hm7
      have hcop105 : N.gcd 105 = 1 := by
        have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
        have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
        have hcop7 : Nat.Coprime 7 N := ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr hnot7
        exact ((hcop3.mul_left hcop5).mul_left hcop7).symm.gcd_eq_one
      exact ⟨qpn_totient_bound_coprime_105 h_qpn hcop105,
        by norm_num [UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN]⟩
    · split
      · rename_i hex3_19
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex3_19
        rcases hex3_19 with ⟨⟨p3, hm3, rfl⟩, hdiv19⟩
        have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
        have hcop3 : N.gcd 3 = 1 :=
          ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
        have h19 : 19 ∣ N := h_primeDivides_dvd 19 hdiv19
        exact ⟨qpn_totient_bound_coprime_3_div_19 h_qpn hcop3 h19,
          by norm_num [UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN]⟩
      · split
        · rename_i hex35
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex35
          rcases hex35 with ⟨⟨p3, hm3, rfl⟩, ⟨p5, hm5, rfl⟩⟩
          have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
          have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 hm5
          have hcop15 : N.gcd 15 = 1 := by
            have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
            have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
            exact (Nat.Coprime.mul_left hcop3 hcop5).symm.gcd_eq_one
          exact ⟨qpn_totient_bound h_qpn hcop15,
            by norm_num [UALBF.Manifest.EULER_CEILING_DEN]⟩
        · split
          · rename_i hex3
            rw [List.any_eq_true] at hex3
            rcases hex3 with ⟨p3, hm3, hp3⟩
            simp only [beq_iff_eq] at hp3
            subst hp3
            have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
            have hcop3 : N.gcd 3 = 1 :=
              ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
            exact ⟨qpn_totient_bound_coprime_3 h_qpn hcop3,
              by norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]⟩
          · split
            · rename_i hdiv33
              simp only [Bool.and_eq_true] at hdiv33
              have h3 : 3 ∣ N := h_primeDivides_dvd 3 hdiv33.1
              have h11 : 11 ∣ N := h_primeDivides_dvd 11 hdiv33.2
              have h33 : 33 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h11
              exact ⟨qpn_totient_bound_div_33 h_qpn h33,
                by norm_num [UALBF.Manifest.EULER_CEILING_DIV_33_DEN]⟩
            · exact ⟨qpn_totient_bound_unconditional h_qpn,
                by norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]⟩
  have h_lt : (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) <
      (ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ) :=
    lt_of_le_of_lt h_mono h_ceil.1
  rw [div_lt_div_iff₀ hden_pos h_ceil.2] at h_lt
  have h_ge_q : ((eulerProdDen ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.1 : ℚ)) ≤
      ((eulerProdNum ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.2 : ℚ)) := by
    exact_mod_cast hleaf
  linarith


/-- Soundness of the `coprime3Omega8` leaf rule. -/
theorem checkLeaf_coprime3Omega8_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.coprime3Omega8 primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hex3, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
  have hnot3 : ¬ (3 ∣ N) := by
    rw [List.any_eq_true] at hex3
    rcases hex3 with ⟨p, hpmem, hp3⟩
    simp only [beq_iff_eq] at hp3
    subst hp3
    exact hctx.excluded_not_dvd 3 hpmem
  have hcop3 : N.gcd 3 = 1 :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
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
    · have hq_odd : q % 2 = 1 := by
        rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
        rcases hq_prime.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hpmem, hpq⟩
          simp only [beq_iff_eq] at hpq; subst hpq
          exact hctx.excluded_not_dvd p hpmem hq_dvd
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1; rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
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
  have hps := coprime_3_component_bound_qpn_of_omega h_omega h_qpn hcop3 hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega


/-- Soundness of the `div3Omega7` leaf rule. -/
theorem checkLeaf_div3Omega7_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.div3Omega7 primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨_, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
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
    · have hq_odd : q % 2 = 1 := by
        rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
        rcases hq_prime.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hpmem, hpq⟩
          simp only [beq_iff_eq] at hpq; subst hpq
          exact hctx.excluded_not_dvd p hpmem hq_dvd
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1; rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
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
  have hps := baseline_component_bound_qpn_of_omega h_omega h_qpn hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega



end UALBF.Certificate.Soundness
