import Quasiperfect.Kernel.SmoothnessStraddleVerifier.IncrementalState

namespace UALBF.QPN.SmoothnessStraddle

open NumberTheory.ReflectivePrimitives hiding cond_eq_ite memNat
open UALBF UALBF.QPN.AbundancyBound UALBF.QPN.BasicProperties UALBF.QPN.HagisCohen
  UALBF.QPN.LargestPrimeFactor UALBF.QPN.Obstruction UALBF.QPN.PrasadSunitha
  UALBF.QPN.ReflectiveCertSoundness UALBF.QPN.Valuation UALBF.QPN.ValuationOrder
  UALBF.QPN.ValuationOrderCert

/-! ### Part 3A: Incremental DFS Step Transition Helpers -/

lemma mem_cons_iff_of_ne {a b : ℕ} {l : List ℕ} {flag : Bool}
    (h : flag = true ↔ b ∈ l) (hne : a ≠ b) : flag = true ↔ b ∈ a :: l := by
  rw [List.mem_cons, h]; exact ⟨Or.inr, fun hx => hx.elim (fun he => absurd he.symm hne) id⟩

lemma or_beq_iff_mem_cons {a b : ℕ} {l : List ℕ} {flag : Bool}
    (h : flag = true ↔ b ∈ l) : (flag || Nat.beq a b) = true ↔ b ∈ a :: l := by
  rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, h]
  exact ⟨fun hx => hx.elim Or.inr (fun he => Or.inl he.symm),
    fun hx => hx.elim (fun he => Or.inr he.symm) Or.inl⟩

lemma validIncDFSState_exclude {N pTarget p2Min p : ℕ} {split17 : Bool}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidIncDFSState N pTarget p2Min split17 (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_not : p ∉ N.primeFactors) :
    ValidIncDFSState N pTarget p2Min split17 ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1))
      (Nat.sub remLen 1) chosen has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v17Fixed2
      count eNum eDen uNum uDen lNum lDen := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  refine {
    pTarget_gt19 := hv.pTarget_gt19
    pTarget_mem := hv.pTarget_mem
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := hv.chosen_nd
    chosen_below_lt_rest := fun c hc hne r hr =>
      hv.chosen_below_lt_rest c hc hne r (List.mem_cons_of_mem p hr)
    rest_lt_pTarget := fun r hr => hv.rest_lt_pTarget r (List.mem_cons_of_mem p hr)
    disj := fun q hq => hv.disj q (List.mem_cons_of_mem p hq)
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := hv.chosen_pf
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl hc
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact absurd hq hp_not
        · exact Or.inr hps
    has3_iff := hv.has3_iff
    has5_iff := hv.has5_iff
    has7_iff := hv.has7_iff
    has11_iff := hv.has11_iff
    has19_iff := hv.has19_iff
    hasP2_iff := hv.hasP2_iff
    v3_spec := hv.v3_spec
    v7_spec := hv.v7_spec
    v17_spec := hv.v17_spec
    v3f_has3 := hv.v3f_has3
    v7f_has7 := hv.v7f_has7
    v17f_has17 := hv.v17f_has17
    count_eq := hv.count_eq
    eNum_eq := hv.eNum_eq
    eDen_eq := hv.eDen_eq
    sufNum_eq := by
      rw [hv.sufNum_eq]; simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]; simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by rw [hv.remLen_eq]; simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := hv.uDen_pos
    u_bound := hv.u_bound
    lDen_le := hv.lDen_le
    l_bound := hv.l_bound
  }

lemma validIncDFSState_include_gen {N pTarget p2Min p uP uQ lP lQ : ℕ} {split17 : Bool}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v17Fixed2 : Bool}
    {has3' has5' has7' has11' has19' v3Fixed4' v7Fixed2' v17Fixed2' : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidIncDFSState N pTarget p2Min split17 (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_in : p ∈ N.primeFactors)
    (hhas3' : has3' = true ↔ 3 ∈ p :: chosen)
    (hhas5' : has5' = true ↔ 5 ∈ p :: chosen)
    (hhas7' : has7' = true ↔ 7 ∈ p :: chosen)
    (hhas11' : has11' = true ↔ 11 ∈ p :: chosen)
    (hhas19' : has19' = true ↔ 19 ∈ p :: chosen)
    (hv3' : 3 ∈ p :: chosen → (v3Fixed4' = true → N.factorization 3 = 4) ∧
                              (v3Fixed4' = false → 12 ≤ N.factorization 3))
    (hv7' : 7 ∈ p :: chosen → has3' = false → (v7Fixed2' = true → N.factorization 7 = 2) ∧
                                              (v7Fixed2' = false → 4 ≤ N.factorization 7))
    (hv17' : split17 = true → 17 ∈ p :: chosen → (v17Fixed2' = true → N.factorization 17 = 2) ∧
                                                 (v17Fixed2' = false → 8 ≤ N.factorization 17))
    (hv3f' : v3Fixed4' = true → 3 ∈ p :: chosen)
    (hv7f' : v7Fixed2' = true → 7 ∈ p :: chosen ∧ has3' = false)
    (hv17f' : v17Fixed2' = true → split17 = true ∧ 17 ∈ p :: chosen)
    (huQ_pos : 0 < uQ)
    (hu_step : sigma (p ^ N.factorization p) * uQ ≤ p ^ N.factorization p * uP)
    (hlQ_le : lQ ≤ p ^ N.factorization p)
    (hl_step : lP * p ^ N.factorization p ≤ lQ * sigma (p ^ N.factorization p)) :
    ValidIncDFSState N pTarget p2Min split17 ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1))
      (Nat.sub remLen 1) (p :: chosen)
      has3' has5' has7' has11' has19' (hasP2 || Nat.ble p2Min p) v3Fixed4' v7Fixed2' v17Fixed2'
      (Nat.add count 1) (Nat.mul eNum p) (Nat.mul eDen (Nat.sub p 1))
      (Nat.mul uNum uP) (Nat.mul uDen uQ) (Nat.mul lNum lP) (Nat.mul lDen lQ) := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  have hp_lt_tgt : p < pTarget := hv.rest_lt_pTarget p List.mem_cons_self
  have hp_ne_tgt : p ≠ pTarget := Nat.ne_of_lt hp_lt_tgt
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_not_fin : p ∉ chosen.toFinset := by simpa [List.mem_toFinset] using hp_not_c
  have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hv.rest_nd).1
  have hP_ins : prodPow N (p :: chosen).toFinset =
      p ^ N.factorization p * prodPow N chosen.toFinset := by
    simp only [List.toFinset_cons, prodPow, Finset.prod_insert hp_not_fin]
  have hS_ins : prodSigma N (p :: chosen).toFinset =
      sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset := by
    simp only [List.toFinset_cons, prodSigma, Finset.prod_insert hp_not_fin]
  refine {
    pTarget_gt19 := hv.pTarget_gt19
    pTarget_mem := List.mem_cons_of_mem p hv.pTarget_mem
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := List.nodup_cons.mpr ⟨hp_not_c, hv.chosen_nd⟩
    chosen_below_lt_rest := fun c hc hne r hr => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.pairwise_cons.mp hv.rest_pw).1 r hr
      · exact hv.chosen_below_lt_rest c hc' hne r (List.mem_cons_of_mem p hr)
    rest_lt_pTarget := fun r hr => hv.rest_lt_pTarget r (List.mem_cons_of_mem p hr)
    disj := fun q hq hmem => by
      rcases List.mem_cons.mp hmem with rfl | hc
      · exact hp_not_ps hq
      · exact hv.disj q (List.mem_cons_of_mem p hq) hc
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hc
      · exact hp_in
      · exact hv.chosen_pf q hc
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl (List.mem_cons_of_mem p hc)
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hps
    has3_iff := hhas3'
    has5_iff := hhas5'
    has7_iff := hhas7'
    has11_iff := hhas11'
    has19_iff := hhas19'
    hasP2_iff := by
      rw [Bool.or_eq_true, hv.hasP2_iff, Nat.ble_eq]
      constructor
      · rintro (⟨q, hq, hne, hge⟩ | hge)
        · exact ⟨q, List.mem_cons_of_mem p hq, hne, hge⟩
        · exact ⟨p, List.mem_cons_self, hp_ne_tgt, hge⟩
      · rintro ⟨q, hq, hne, hge⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inr hge
        · exact Or.inl ⟨q, hq', hne, hge⟩
    v3_spec := hv3'
    v7_spec := hv7'
    v17_spec := hv17'
    v3f_has3 := hv3f'
    v7f_has7 := hv7f'
    v17f_has17 := hv17f'
    count_eq := by simp [hv.count_eq]
    eNum_eq := by simp only [NumberTheory.ReflectivePrimitives.prodList, nat_mul_eq, hv.eNum_eq, mul_comm]
    eDen_eq := by
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, hv.eDen_eq, mul_comm]
    sufNum_eq := by
      rw [hv.sufNum_eq]; simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]; simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by rw [hv.remLen_eq]; simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.uDen_pos huQ_pos
    u_bound := by
      rw [hS_ins, hP_ins]
      simp only [nat_mul_eq]
      calc sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset * (uDen * uQ)
          = (sigma (p ^ N.factorization p) * uQ) * (prodSigma N chosen.toFinset * uDen) := by ring
        _ ≤ (p ^ N.factorization p * uP) * (prodPow N chosen.toFinset * uNum) :=
            Nat.mul_le_mul hu_step hv.u_bound
        _ = p ^ N.factorization p * prodPow N chosen.toFinset * (uNum * uP) := by ring
    lDen_le := by
      rw [hP_ins]
      simp only [nat_mul_eq]
      calc lDen * lQ = lQ * lDen := mul_comm _ _
        _ ≤ p ^ N.factorization p * prodPow N chosen.toFinset := Nat.mul_le_mul hlQ_le hv.lDen_le
    l_bound := by
      rw [hP_ins, hS_ins]
      simp only [nat_mul_eq]
      calc lNum * lP * (p ^ N.factorization p * prodPow N chosen.toFinset)
          = (lP * p ^ N.factorization p) * (lNum * prodPow N chosen.toFinset) := by ring
        _ ≤ (lQ * sigma (p ^ N.factorization p)) * (lDen * prodSigma N chosen.toFinset) :=
            Nat.mul_le_mul hl_step hv.l_bound
        _ = lDen * lQ * (sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset) := by ring
  }

end UALBF.QPN.SmoothnessStraddle
