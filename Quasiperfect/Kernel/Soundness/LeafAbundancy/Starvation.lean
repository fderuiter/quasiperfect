import Quasiperfect.Kernel.Soundness.LeafAbundancy.Omega

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

theorem checkLeaf_abundancyOverflow_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .abundancyOverflow ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_blt_eq_decide, nat_add_eq, nat_mul_eq, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hleaf
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 1 ≤ N / ctx.prefixProd := by
    by_contra h0
    have h0' : N / ctx.prefixProd = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have hqpn_eq : sigma N = 2 * N + 1 := h_qpn.2
  rcases hleaf with hstrict | ⟨hhi_ne, hgt2⟩
  · have hsigma_R_ge : N / ctx.prefixProd ≤ sigma (N / ctx.prefixProd) := by
      unfold sigma
      have hmem : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    nlinarith
  · cases hhd : ctx.higherDivs with
    | nil => rw [hhd] at hhi_ne; simp at hhi_ne
    | cons pk rest =>
      rcases pk with ⟨p, k⟩
      have hmem : (p, k) ∈ ctx.higherDivs := by rw [hhd]; exact List.mem_cons_self ..
      rcases hctx.higher_valid p k hmem with ⟨hp_prime, hk1, hpk_dvd, hp_not_pref⟩
      have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
      have hp_cop : p.Coprime ctx.prefixProd := hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
      have hp_dvd_R : p ∣ N / ctx.prefixProd := by
        rw [hN_eq] at hp_dvd_N
        exact hp_cop.dvd_of_dvd_mul_left hp_dvd_N
      have hR_gt1 : 1 < N / ctx.prefixProd :=
        lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd (by omega) hp_dvd_R)
      have hsigma_R_ge : N / ctx.prefixProd + 1 ≤ sigma (N / ctx.prefixProd) := by
        unfold sigma
        have hmem1 : 1 ∈ (N / ctx.prefixProd).divisors :=
          Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        have hmemR : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
        have hsub : ({1, N / ctx.prefixProd} : Finset Nat) ⊆ (N / ctx.prefixProd).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
        rw [Finset.sum_pair (by omega : 1 ≠ N / ctx.prefixProd)] at hsum
        simp only [id_eq] at hsum
        omega
      have hpref_pos := hctx.prefix_pos
      nlinarith


/-- Shared soundness proof for `checkAbundancyStarvation` (`abundancyStarvation` and `abundancyTailBound`). -/
private lemma checkAbundancyStarvation_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkAbundancyStarvation ctx bound kMax = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkAbundancyStarvation, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_add_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨hm3, hbound_gt⟩, habund_le⟩
  set m := nextOdd ctx.minPrime
  have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
  have hm_ge_min : ctx.minPrime ≤ m := nextOdd_ge ctx.minPrime
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  have hN_pos : 0 < N := h_qpn.1
  rcases higher_part_decomposition ctx.higherDivs N hN_pos
      (fun p k hm => ⟨(hctx.higher_valid p k hm).1, (hctx.higher_valid p k hm).2.1,
        (hctx.higher_valid p k hm).2.2.1⟩)
      hctx.higher_nodup with
    ⟨nh, hnh_pos, hnh_dvd, hnh_cop, hprod_dvd, hsigma_nh, hprime_nh⟩
  have hcop_pref_nh : ctx.prefixProd.Coprime nh := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨q, hq, hqdvd⟩
    have hq_pref : q ∣ ctx.prefixProd := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
    have hq_nh : q ∣ nh := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    have hq_mem : q ∈ ctx.higherDivs.map Prod.fst := (hprime_nh q hq).mp hq_nh
    rw [List.mem_map] at hq_mem
    rcases hq_mem with ⟨⟨q', k'⟩, hm, rfl⟩
    exact (hctx.higher_valid q' k' hm).2.2.2 hq_pref
  have hLH_dvd : ctx.prefixProd * nh ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pref_nh hctx.prefix_dvd hnh_dvd
  have hLH_pos : 0 < ctx.prefixProd * nh := Nat.mul_pos hctx.prefix_pos hnh_pos
  set nt := N / (ctx.prefixProd * nh)
  have hN_split : N = ctx.prefixProd * nh * nt := (Nat.mul_div_cancel' hLH_dvd).symm
  have hnt_pos : 0 < nt := by
    by_contra h0
    have h0' : nt = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_split
    omega
  have hcop_LH_nt : (ctx.prefixProd * nh).Coprime nt := by
    apply Nat.Coprime.mul_left
    · have hnt_dvd : nt ∣ N / ctx.prefixProd := by
        rcases hLH_dvd with ⟨r, hr⟩
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / ctx.prefixProd = nh * r := by
          rw [hr, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [h1, h2]
        exact dvd_mul_left r nh
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hctx.prefix_coprime
    · have hnt_dvd : nt ∣ N / nh := by
        rcases hLH_dvd with ⟨r, hr⟩
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / nh = ctx.prefixProd * r := by
          have hr' : N = nh * (ctx.prefixProd * r) := by rw [hr]; ring
          rw [hr', Nat.mul_div_cancel_left _ hnh_pos]
        rw [h1, h2]
        exact dvd_mul_left r ctx.prefixProd
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hnh_cop
  set L := nt.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
    rw [List.nodup_iff_injective_getElem] at hL_nodup
    intro i j hi hj hij
    have hle := hL_sorted_le i j hi hj hij
    have hne : L[i] ≠ L[j] :=
      fun heq => Nat.ne_of_lt hij (Fin.mk.inj (@hL_nodup ⟨i, hi⟩ ⟨j, hj⟩ heq))
    omega
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ nt.primeFactors := fun q => Finset.mem_sort _
  have hL_odd : ∀ q ∈ L, q % 2 = 1 := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    exact odd_prime_of_dvd_odd hodd_N hpf.1 (by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _)
  have hL_ge : ∀ q ∈ L, m ≤ q := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left hd nh) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_not_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
      intro k hm
      have hq_nh : q ∣ nh := (hprime_nh q hpf.1).mpr (List.mem_map.mpr ⟨(q, k), hm, rfl⟩)
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right hq_nh ctx.prefixProd) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_ge_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref hq_not_hi
    exact nextOdd_le_of_odd (hL_odd q hq) hq_ge_min
  have hlist_bounds := odd_sorted_list_ge L m hm_odd hL_sorted hL_ge hL_odd
  have hsq_dvd_nt : (L.map (fun q => q * q)).prod ∣ nt := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ q ∈ xs, q.Prime ∧ q * q ∣ nt) →
        (xs.map (fun q => q * q)).prod ∣ nt := by
      intro xs hnd hall
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        rcases hall x (List.mem_cons_self ..) with ⟨hx_prime, hx_sq_dvd⟩
        have hrest_dvd := ih hnd.2 (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        have hcop_x : (x * x).Coprime (rest.map (fun q => q * q)).prod := by
          have hcop_single : ∀ ys : List Nat, (∀ y ∈ ys, y.Prime ∧ x ≠ y) →
              (x * x).Coprime (ys.map (fun q => q * q)).prod := by
            intro ys hys
            induction ys with
            | nil => simp
            | cons y ys' ihy =>
              simp only [List.map_cons, List.prod_cons]
              rcases hys y (List.mem_cons_self ..) with ⟨hy_prime, hxy⟩
              have hc : x.Coprime y := (Nat.coprime_primes hx_prime hy_prime).mpr hxy
              have hc2 : (x * x).Coprime (y * y) :=
                Nat.Coprime.mul_left (Nat.Coprime.mul_right hc hc) (Nat.Coprime.mul_right hc hc)
              exact Nat.Coprime.mul_right hc2 (ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
          exact hcop_single rest (fun y hy => ⟨(hall y (List.mem_cons_of_mem _ hy)).1,
            fun heq => hnd.1 (heq ▸ hy)⟩)
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_x hx_sq_dvd hrest_dvd
    apply haux L hL_nodup
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    refine ⟨hpf.1, ?_⟩
    have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_dvd_root : q ∣ rootN := hpf.1.dvd_of_dvd_pow (by rw [← hrootN]; exact hq_dvd_N)
    have hq2_dvd_N : q * q ∣ N := by
      rcases hq_dvd_root with ⟨r, hr⟩
      exact ⟨r * r, by rw [hrootN, hr]; ring⟩
    have hq_not_LH : ¬ (q ∣ ctx.prefixProd * nh) := by
      intro hd
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt := Nat.dvd_gcd hd hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hcop_q2 : (q * q).Coprime (ctx.prefixProd * nh) := by
      have hc := hpf.1.coprime_iff_not_dvd.mpr hq_not_LH
      exact Nat.Coprime.mul_left hc hc
    rw [hN_split] at hq2_dvd_N
    exact hcop_q2.dvd_of_dvd_mul_left hq2_dvd_N
  have hlen_le : L.length ≤ kMax := by
    by_contra hgt
    have hge : kMax + 1 ≤ L.length := by omega
    have h1 : oddSqProd m (kMax + 1) ≤ oddSqProd m L.length := oddSqProd_mono hm3 hge
    have h2 : (L.map (fun q => q * q)).prod ≤ nt := Nat.le_of_dvd hnt_pos hsq_dvd_nt
    have h3 : ctx.forcedDiv ≤ ctx.prefixProd * nh := by
      unfold BranchCtx.forcedDiv
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hnh_pos hprod_dvd)
    have h4 : ctx.forcedDiv * oddSqProd m (kMax + 1) ≤ N := by
      calc ctx.forcedDiv * oddSqProd m (kMax + 1)
          ≤ (ctx.prefixProd * nh) * nt := Nat.mul_le_mul h3 (le_trans (le_trans h1 hlist_bounds.1) h2)
        _ = N := hN_split.symm
    omega
  have hprod_eq_num : L.prod = ∏ q ∈ nt.primeFactors, q := by
    have := list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q)
    simpa [L] using this
  have hprod_eq_den : (L.map (fun q => q - 1)).prod = ∏ q ∈ nt.primeFactors, (q - 1) := by
    exact list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q - 1)
  have hnt_sigma := sigma_mul_primeFactors_le nt hnt_pos
  rw [← hprod_eq_num, ← hprod_eq_den] at hnt_sigma
  have hnt_den_pos : 0 < (L.map (fun q => q - 1)).prod := by
    rw [hprod_eq_den]
    apply Finset.prod_pos
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have hnt_tail_k : sigma nt * oddTailDen m L.length ≤ nt * oddTailNum m L.length := by
    have hmul : sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod ≤
        nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by
      calc sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod
          = (sigma nt * (L.map (fun q => q - 1)).prod) * oddTailDen m L.length := by ring
        _ ≤ (nt * L.prod) * oddTailDen m L.length := Nat.mul_le_mul_right _ hnt_sigma
        _ = nt * (L.prod * oddTailDen m L.length) := by ring
        _ ≤ nt * ((L.map (fun q => q - 1)).prod * oddTailNum m L.length) :=
            Nat.mul_le_mul_left _ hlist_bounds.2
        _ = nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right hmul hnt_den_pos
  have hnt_tail : sigma nt * oddTailDen m kMax ≤ nt * oddTailNum m kMax := by
    have hmono := oddTail_ratio_mono hm3 hlen_le
    have hden_k_pos : 0 < oddTailDen m L.length := oddTailDen_pos m L.length hm3
    have hmul : sigma nt * oddTailDen m kMax * oddTailDen m L.length ≤
        nt * oddTailNum m kMax * oddTailDen m L.length := by
      calc sigma nt * oddTailDen m kMax * oddTailDen m L.length
          = (sigma nt * oddTailDen m L.length) * oddTailDen m kMax := by ring
        _ ≤ (nt * oddTailNum m L.length) * oddTailDen m kMax := Nat.mul_le_mul_right _ hnt_tail_k
        _ = nt * (oddTailNum m L.length * oddTailDen m kMax) := by ring
        _ ≤ nt * (oddTailDen m L.length * oddTailNum m kMax) := Nat.mul_le_mul_left _ hmono
        _ = nt * oddTailNum m kMax * oddTailDen m L.length := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_k_pos
  have hsigma_N : sigma N = ctx.sigmaPrefix * sigma nh * sigma nt := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_split]
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_LH_nt, Nat.Coprime.sum_divisors_mul hcop_pref_nh]
  set aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum m kMax
  set aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax
  have haDen_pos : 0 < aDen :=
    Nat.mul_pos (Nat.mul_pos hctx.prefix_pos
      (higherDivDen_pos ctx.higherDivs (fun p k hm => (hctx.higher_valid p k hm).1)))
      (oddTailDen_pos m kMax hm3)
  have hsigma_le : sigma N * aDen ≤ N * aNum := by
    rw [hsigma_N, hN_split]
    calc ctx.sigmaPrefix * sigma nh * sigma nt *
          (ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax)
        = ctx.sigmaPrefix * ctx.prefixProd *
          ((sigma nh * higherDivDen ctx.higherDivs) * (sigma nt * oddTailDen m kMax)) := by ring
      _ ≤ ctx.sigmaPrefix * ctx.prefixProd *
          ((nh * higherDivNum ctx.higherDivs) * (nt * oddTailNum m kMax)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hsigma_nh hnt_tail)
      _ = ctx.prefixProd * nh * nt * aNum := by ring
  have hle2 : sigma N * aDen ≤ (2 * N) * aDen := by
    calc sigma N * aDen ≤ N * aNum := hsigma_le
      _ ≤ N * (2 * aDen) := Nat.mul_le_mul_left N habund_le
      _ = (2 * N) * aDen := by ring
  have hsigma_le_2N : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 haDen_pos
  have hqpn_eq := h_qpn.2
  omega

/-- Soundness of the `abundancyStarvation` leaf rule. -/
theorem checkLeaf_abundancyStarvation_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.abundancyStarvation kMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn

/-- Soundness of the `abundancyTailBound` leaf rule. -/
theorem checkLeaf_abundancyTailBound_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.abundancyTailBound kMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn

/-- Shared soundness proof for `checkLastPrimeDiscriminant` (`lastPrimeDiscriminant` and `singlePrimeQuadratic`). -/
private lemma checkLastPrimeDiscriminant_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLastPrimeDiscriminant ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLastPrimeDiscriminant, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_beq_eq_beq, nat_add_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hhi_empty, hm3⟩, hm4_gt⟩, hnot_nl⟩, hno_sq⟩
  set m := nextOdd ctx.minPrime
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
  have hR_prime_ge : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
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
  · have hR_gt1 : 1 < R := by omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hR_gt1) with ⟨q, hq_prime, hq_dvd_R⟩
    have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
    rcases hR_prime_ge q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
    have hq_dvd_z : q ∣ z := (hq_prime.dvd_mul.mp (by rw [← hz]; exact hq_dvd_R)).elim id id
    rcases hq_dvd_z with ⟨u, hu⟩
    have hR_qu : R = q * q * (u * u) := by rw [hz, hu]; ring
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this] at hR_qu
      simp at hR_qu
      omega
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.mul_one] at hR_qu
      rw [hR_qu] at hN_eq
      exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hq_prime hq_odd hq_ge hq_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hu_gt1) with ⟨r, hr_prime, hr_dvd_u⟩
      have hr_dvd_R : r ∣ R := by rw [hR_qu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_u u) _
      have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_ge r hr_mem with ⟨hr_ge, _, _⟩
      have hr_le_u : r ≤ u := Nat.le_of_dvd hu_pos hr_dvd_u
      have hR_ge_m4 : m * m * m * m ≤ R := by
        rw [hR_qu]
        have h1 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
        have h2 : m * m ≤ u * u := Nat.mul_le_mul (le_trans hr_ge hr_le_u) (le_trans hr_ge hr_le_u)
        calc m * m * m * m = (m * m) * (m * m) := by ring
          _ ≤ (q * q) * (u * u) := Nat.mul_le_mul h1 h2
      have hN_gt : bound < N := by
        have hm4_eq : m * m * (m * m) = m * m * m * m := by ring
        rw [hm4_eq] at hm4_gt
        calc bound < ctx.prefixProd * (m * m * m * m) := hm4_gt
          _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m4
          _ = N := hN_eq.symm
      omega

/-- Soundness of the `lastPrimeDiscriminant` leaf rule. -/
theorem checkLeaf_lastPrimeDiscriminant_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .lastPrimeDiscriminant ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkLastPrimeDiscriminant_sound hleaf hctx hN_le h_qpn

/-- Soundness of the `singlePrimeQuadratic` leaf rule. -/
theorem checkLeaf_singlePrimeQuadratic_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .singlePrimeQuadratic ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkLastPrimeDiscriminant_sound hleaf hctx hN_le h_qpn


end UALBF.Certificate.Soundness
