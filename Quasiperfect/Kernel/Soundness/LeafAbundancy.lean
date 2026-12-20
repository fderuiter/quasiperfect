import Quasiperfect.Kernel.Soundness.LeafAbundancy.Helpers
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Quadratic
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Omega
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Starvation
import Quasiperfect.Kernel.WitnessSoundness
import Quasiperfect.UpperBoundByOmega
import Quasiperfect.CofactorIdentity

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

theorem checkLeaf_twoPrimeTerminal_sound {pMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.twoPrimeTerminal pMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, cond_eq_ite, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
  rcases hleaf with ⟨⟨⟨⟨⟨⟨hhi_empty, hm3⟩, hm6_gt⟩, hpmax4_gt⟩, hnot_nl⟩, hno_sq⟩, hloop⟩
  set m := nextOdd ctx.minPrime
  have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
  have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  set R := N / ctx.prefixProd
  have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 0 < R := by
    by_contra h0
    have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hR_prime_info : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp hq
    have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
      rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
    have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
    exact ⟨nextOdd_le_of_odd hq_odd hq_min, hq_odd, hq_not_pref⟩
  have hR_sq : ∃ z, R = z * z := by
    rcases hctx.prefix_sq with ⟨a, ha⟩
    have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
    rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
      rw [← hN_eq, hrootN, hz, ha]; ring
    exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
  rcases hR_sq with ⟨z, hz⟩
  by_cases hR1 : R = 1
  · rw [hR1, Nat.mul_one] at hN_eq
    have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
    have hqpn_eq := h_qpn.2
    rw [hsig, hN_eq] at hqpn_eq
    exact hnot_nl hqpn_eq
  · have hz_pos : 0 < z := by
      by_contra h0
      have : z = 0 := by omega
      rw [this] at hz
      simp at hz
      omega
    have hz_gt1 : 1 < z := by
      by_contra hle
      have : z = 1 := by omega
      rw [this] at hz
      omega
    -- Pick the smallest prime factor p of z (hence of R).
    set p := z.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hz_gt1)
    have hp_dvd_z : p ∣ z := Nat.minFac_dvd z
    have hp_dvd_R : p ∣ R := by rw [hz]; exact dvd_mul_of_dvd_left hp_dvd_z z
    have hp_mem : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_R, Nat.ne_of_gt hR_pos⟩
    rcases hR_prime_info p hp_mem with ⟨hp_ge, hp_odd, hp_not_pref⟩
    rcases hp_dvd_z with ⟨u, hu⟩
    have hR_pu : R = p * p * (u * u) := by rw [hz, hu]; ring
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this] at hu
      simp at hu
      omega
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.mul_one] at hR_pu
      rw [hR_pu] at hN_eq
      exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hp_prime hp_odd hp_ge hp_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      set q := u.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hu_gt1)
      have hq_dvd_u : q ∣ u := Nat.minFac_dvd u
      have hq_dvd_z : q ∣ z := by rw [hu]; exact dvd_mul_of_dvd_right hq_dvd_u p
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_z
      have hq_dvd_R : q ∣ R := by rw [hR_pu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_u u) _
      have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_info q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
      rcases hq_dvd_u with ⟨v, hv⟩
      have hR_pqv : R = p * p * (q * q) * (v * v) := by rw [hR_pu, hv]; ring
      have hv_pos : 0 < v := by
        by_contra h0
        have : v = 0 := by omega
        rw [this] at hv
        simp at hv
        omega
      -- v must be 1, otherwise R >= m^6 so N > bound
      have hv1 : v = 1 := by
        by_contra hv_ne
        have hv_gt1 : 1 < v := by omega
        rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hv_gt1) with ⟨r, hr_prime, hr_dvd_v⟩
        have hr_dvd_R : r ∣ R := by rw [hR_pqv]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_v v) _
        have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
        rcases hR_prime_info r hr_mem with ⟨hr_ge, _, _⟩
        have hr_le_v : r ≤ v := Nat.le_of_dvd hv_pos hr_dvd_v
        have hR_ge_m6 : m * m * m * m * m * m ≤ R := by
          rw [hR_pqv]
          have h1 : m * m ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
          have h2 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
          have h3 : m * m ≤ v * v := Nat.mul_le_mul (le_trans hr_ge hr_le_v) (le_trans hr_ge hr_le_v)
          calc m * m * m * m * m * m = (m * m) * (m * m) * (m * m) := by ring
            _ ≤ (p * p) * (q * q) * (v * v) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        have hN_gt : bound < N := by
          have hm6_eq : m * m * (m * m) * (m * m) = m * m * m * m * m * m := by ring
          rw [hm6_eq] at hm6_gt
          calc bound < ctx.prefixProd * (m * m * m * m * m * m) := hm6_gt
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m6
            _ = N := hN_eq.symm
        omega
      subst hv1
      simp only [Nat.mul_one] at hR_pqv
      -- Since p <= q, p^4 <= p^2 * q^2 = R <= bound / N_L, so p <= pMax!
      have hp_le_pMax : p ≤ pMax := by
        by_contra hgt
        have hge : pMax + 1 ≤ p := by omega
        have hp4_le_R : (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1) ≤ R := by
          rw [hR_pqv]
          have h1 : (pMax + 1) * (pMax + 1) ≤ p * p := Nat.mul_le_mul hge hge
          have h2 : (pMax + 1) * (pMax + 1) ≤ q * q := Nat.mul_le_mul (le_trans hge hp_le_q) (le_trans hge hp_le_q)
          calc (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1)
              = ((pMax + 1) * (pMax + 1)) * ((pMax + 1) * (pMax + 1)) := by ring
            _ ≤ (p * p) * (q * q) := Nat.mul_le_mul h1 h2
        have hN_gt : bound < N := by
          have hpmax4_eq : (pMax + 1) * (pMax + 1) * ((pMax + 1) * (pMax + 1)) =
              (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1) := by ring
          rw [hpmax4_eq] at hpmax4_gt
          calc bound < ctx.prefixProd * ((pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1)) := hpmax4_gt
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hp4_le_R
            _ = N := hN_eq.symm
        omega
      have hnot_lt : ¬ (pMax < m) := by omega
      simp only [hnot_lt, ↓reduceIte] at hloop
      have hp_not_exact : ctx.hasExactPrime p = false := by
        cases h : ctx.hasExactPrime p
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨p', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          rw [heq] at hm
          exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
      have hp_not_excl : ctx.excluded.any (fun r => r == p) = false := by
        cases h : ctx.excluded.any (fun r => r == p)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨r, hm, heq⟩
          simp only [beq_iff_eq] at heq
          rw [heq] at hm
          exact hctx.excluded_not_dvd p hm (by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _)
      rcases checkTwoPrimeLoop_at hloop hp_ge hp_le_pMax (by omega) (by omega)
          (isPrimeBool_complete hp_prime) hp_odd hp_not_exact hp_not_excl with
        ⟨hok_p2q2, hok_p4⟩
      by_cases hpq : p = q
      · have hNp4 : N = ctx.prefixProd * (p * p * p * p) := by rw [hN_eq, hR_pqv, ← hpq]; ring
        rcases hok_p4 with hgt | hne
        · rw [← hNp4] at hgt; omega
        · have hcop_p4 : ctx.prefixProd.Coprime (p ^ 4) :=
            Nat.Coprime.pow_right 4 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
          have hsig_N : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 4 := by
            have hNp4' : N = ctx.prefixProd * p ^ 4 := by rw [hNp4]; ring
            rw [hNp4', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 4]
            unfold sigma
            exact Nat.Coprime.sum_divisors_mul hcop_p4
          have hqpn_eq := h_qpn.2
          rw [hsig_N, hNp4] at hqpn_eq
          exact hne hqpn_eq
      · -- p < q, both odd primes, so p + 2 <= q, and ExactValuation p 2 N!
        have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hpq
        have hp2_le_q : p + 2 ≤ q := by omega
        have hexact_p : ExactValuation p 2 N := by
          have hNpq : N = ctx.prefixProd * (p * p) * (q * q) := by rw [hN_eq, hR_pqv]; ring
          constructor
          · exact ⟨ctx.prefixProd * (q * q), by rw [hNpq]; ring⟩
          · intro h3
            have hcop_p3 : (p ^ 3).Coprime (ctx.prefixProd * (q * q)) := by
              apply Nat.Coprime.pow_left
              apply Nat.Coprime.mul_right
              · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
              · have hc := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
                exact Nat.Coprime.mul_right hc hc
            have hN_rearr : N = (ctx.prefixProd * (q * q)) * (p * p) := by rw [hNpq]; ring
            rw [hN_rearr] at h3
            have hp3_dvd_p2 : p ^ 3 ∣ p * p := hcop_p3.dvd_of_dvd_mul_left h3
            have hle := Nat.le_of_dvd (Nat.mul_pos hp_prime.pos hp_prime.pos) hp3_dvd_p2
            have hp2 := hp_prime.two_le
            have : p ^ 3 = p * p * p := by ring
            nlinarith
        have hctx_p := ctxHolds_withExact (e := 1) hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact hexact_p
        have hq_not_pref' : ¬ (q ∣ (ctx.withExact p 1).prefixProd) := by
          simp only [BranchCtx.withExact]
          intro hd
          rcases hq_prime.dvd_mul.mp hd with h1 | h2
          · exact hq_not_pref h1
          · have := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
            exact hpq this.symm
        have hN_p_q2 : N = (ctx.withExact p 1).prefixProd * (q * q) := by
          simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
          rw [hN_eq, hR_pqv]
          ring
        exact noSinglePrimeSquareSolution_sound hok_p2q2 hctx_p hN_le h_qpn
          hq_prime hq_odd hp2_le_q hq_not_pref' hN_p_q2

/-- Soundness of the `omegaCeiling` leaf rule, backed by `qpn_ctx_omega_branch_close`. -/
theorem checkLeaf_omegaCeiling_sound {primeLimit : Nat} {components : List Nat}
    {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.omegaCeiling primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_ble_eq_decide, nat_div_eq, nat_mul_eq,
    nat_beq_eq_beq, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨hplim, hceil⟩, hex_in⟩, hall_odd⟩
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
  have hcard : N.primeFactors.card ≤ components.length :=
    le_trans (Finset.card_le_card hsub) (List.toFinset_card_le components)
  exact UALBF.QPN.UpperBoundByOmega.qpn_ctx_omega_branch_close hctx h_qpn hcard hceil

/-- Soundness of the `cofactorPowDvd` leaf rule, backed by `qpn_cofactor_pow_dvd`. -/
theorem checkLeaf_cofactorPowDvd_sound {p e : Nat} {zWitness : Option FactorCert}
    {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.cofactorPowDvd p e zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hrest
    simp at hrest
  | some z =>
    rw [hfs] at hrest
    dsimp only at hrest
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hrest
      simp at hrest
    | some sigZ2 =>
      rw [hsig] at hrest
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_pow_eq, nat_mod_eq,
        nat_div_eq, nat_add_eq, nat_sub_eq, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] at hrest
      rcases hrest with ⟨⟨hsigP_pos, _hsigP_dvd⟩, hnot_dvd⟩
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
      -- Show `sigma (N / p^(2e)) = (ctx.sigmaPrefix / sigmaPrimePow p (2 * e)) * sigZ2`.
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


end UALBF.Certificate.Soundness
