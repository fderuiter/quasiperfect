import Quasiperfect.Kernel.Soundness.LeafAbundancy.Helpers
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Quadratic
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Omega
import Quasiperfect.Kernel.Soundness.LeafAbundancy.OmegaCofactor
import Quasiperfect.Kernel.Soundness.LeafAbundancy.Starvation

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

end UALBF.Certificate.Soundness
