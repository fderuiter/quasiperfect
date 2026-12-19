import Quasiperfect.Kernel.HagisCohenVerifier.LastPrime

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

lemma abundant_at_upper_bound {N lNum lDen pMin b p : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N) (hp_mem : p ∈ N.primeFactors) (hp_not : p ∉ T)
    (hpb : p ≤ b) (hab : isAbundantNat (lNum * (b * b + b + 1)) (lDen * (b * b)) pMin = true) :
    False := by
  obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have hT_sub : insert p T ⊆ N.primeFactors := Finset.insert_subset_iff.mpr ⟨hp_mem, hT⟩
  have hP : prodPow N (insert p T) = p ^ (N.factorization p) * prodPow N T := by
    rw [prodPow, Finset.prod_insert hp_not]; rfl
  have hS : prodSigma N (insert p T) = sigma (p ^ (N.factorization p)) * prodSigma N T := by
    rw [prodSigma, Finset.prod_insert hp_not]; rfl
  have hquad : (b * b + b + 1) * (p * p) ≤ (p * p + p + 1) * (b * b) :=
    quad_ratio_decreasing hpb
  have hmono : (p * p + p + 1) * p ^ (N.factorization p) ≤
      (p * p) * sigma (p ^ (N.factorization p)) := by
    have := sigma_pp_mono hp_prime hp_ge2
    rw [sigma_pp_eq_two hp_prime, sq] at this
    exact this
  have hstep : (b * b + b + 1) * p ^ (N.factorization p) ≤
      (b * b) * sigma (p ^ (N.factorization p)) := by
    have hpsq_pos : 0 < p * p := Nat.mul_pos hp_prime.pos hp_prime.pos
    have h1 : (b * b + b + 1) * p ^ (N.factorization p) * (p * p) ≤
        (b * b) * sigma (p ^ (N.factorization p)) * (p * p) := by
      calc (b * b + b + 1) * p ^ (N.factorization p) * (p * p)
          = ((b * b + b + 1) * (p * p)) * p ^ (N.factorization p) := by ring
        _ ≤ ((p * p + p + 1) * (b * b)) * p ^ (N.factorization p) := Nat.mul_le_mul_right _ hquad
        _ = (b * b) * ((p * p + p + 1) * p ^ (N.factorization p)) := by ring
        _ ≤ (b * b) * ((p * p) * sigma (p ^ (N.factorization p))) := Nat.mul_le_mul_left _ hmono
        _ = (b * b) * sigma (p ^ (N.factorization p)) * (p * p) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpsq_pos
  have hlo' : (lNum * (b * b + b + 1)) * prodPow N (insert p T) ≤
      (lDen * (b * b)) * prodSigma N (insert p T) := by
    rw [hP, hS]
    calc lNum * (b * b + b + 1) * (p ^ (N.factorization p) * prodPow N T)
        = ((b * b + b + 1) * p ^ (N.factorization p)) * (lNum * prodPow N T) := by ring
      _ ≤ ((b * b) * sigma (p ^ (N.factorization p))) * (lDen * prodSigma N T) :=
          Nat.mul_le_mul hstep hlo
      _ = lDen * (b * b) * (sigma (p ^ (N.factorization p)) * prodSigma N T) := by ring
  exact qpn_abundant_contra h_qpn hT_sub hlo' hpMin hgt hgap

lemma nat_tail_bound_le2 (S : Finset ℕ) (hi : ℕ) (hhi : 1 ≤ hi)
    (hcard : S.card ≤ 2) (hge : ∀ p ∈ S, hi + 1 ≤ p) :
    (∏ p ∈ S, p) * (hi * hi) ≤ (∏ p ∈ S, (p - 1)) * ((hi + 1) * (hi + 1)) :=
  UALBF.QPN.ReflectiveCertSoundness.nat_tail_bound_le2 S hi hhi hcard hge

lemma verifyBranchList_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert))
    (es : List Entry) (lastP T rem : ℕ)
    (hcheck : verifyBranchList checkChild ps es lastP T rem = true)
    (hs : ValidState N es lastP rem)
    (pMin : ℕ) (hp_mem : pMin ∈ N.primeFactors) (hp_gt : lastP < pMin)
    (hp_min : ∀ q ∈ N.primeFactors \ (es.map (·.p)).toFinset, pMin ≤ q)
    (hmem : pMin ∈ ps.map (fun t => t.1)) : False := by
  induction ps with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, eInit, wits, child⟩
    unfold verifyBranchList at hcheck
    simp only [nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨hlt1, hlt2⟩, he2⟩, h2le⟩, hrange⟩, hchild⟩, hrest⟩ := hcheck
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tl
    · have he_le : eInit ≤ N.factorization pMin := by
        by_contra hlt_e
        have hv_even := qpn_factorization_even h_qpn pMin
        have hv_ge2 := qpn_factorization_ge_two h_qpn hp_mem
        have hhi : N.factorization pMin < 2 + 2 * ((eInit - 2) / 2) := by omega
        exact checkEvenRange_sound h_qpn hs.entries_valid hp_mem
          ((eInit - 2) / 2) 2 (by decide) hrange (N.factorization pMin) hv_ge2 hhi hv_even rfl
      have hs' := add_prime_valid hs hp_mem hp_gt hp_min he_le
      exact hChild child _ pMin (rem - 1) hchild hs'
    · exact ih hrest hmem_tl

lemma checkP5Wheel_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N)
    (ln ld un ud pMin : ℕ) (es : List Entry) (lastP rem : ℕ)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (hs : ValidState N es lastP rem)
    (hlo4 : ln * prodPow N (es.map (·.p)).toFinset ≤ ld * prodSigma N (es.map (·.p)).toFinset)
    (hhi4 : prodSigma N (es.map (·.p)).toFinset * ud ≤ prodPow N (es.map (·.p)).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map (·.p)).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map (·.p)).toFinset, p5 ≤ q)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map (·.p)).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map (·.p)).toFinset, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hcheck : checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi p5 = true) :
    False := by
  unfold checkP5Wheel at hcheck
  simp only [cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
  have hblt1 : Nat.blt p5 lo = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  have hblt2 : Nat.blt hi p5 = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  simp only [hblt1, hblt2, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hfast : checkP5Fast div3 ln ld un ud pMin p5 = true
  · exact checkP5Fast_sound h_qpn hdiv3 (validEntries_subset hs.entries_valid)
      hlo4 hhi4 hud_pos hpMin hp5_mem hp5_not hcard_rem hgt_rem hfast
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hlu : lookupBTree p5 exceptions with
    | none => rw [hlu] at hcheck; cases hcheck
    | some val =>
      rcases val with ⟨eInit, wits, child⟩
      rw [hlu] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨he2, h2le⟩, hrange⟩, hchild⟩ := hcheck
      have he_le : eInit ≤ N.factorization p5 := by
        by_contra hlt_e
        have hv_even := qpn_factorization_even h_qpn p5
        have hv_ge2 := qpn_factorization_ge_two h_qpn hp5_mem
        have hhi : N.factorization p5 < 2 + 2 * ((eInit - 2) / 2) := by omega
        exact checkEvenRange_sound h_qpn hs.entries_valid hp5_mem
          ((eInit - 2) / 2) 2 (by decide) hrange (N.factorization p5) hv_ge2 hhi hv_even rfl
      have hs' := add_prime_valid hs hp5_mem hp5_gt hp5_min he_le
      exact hChild child _ p5 (rem - 1) hchild hs'

lemma checkWheelBlock_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N)
    (ln ld un ud pMin : ℕ) (es : List Entry) (lastP rem : ℕ)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (hs : ValidState N es lastP rem)
    (hlo4 : ln * prodPow N (es.map (·.p)).toFinset ≤ ld * prodSigma N (es.map (·.p)).toFinset)
    (hhi4 : prodSigma N (es.map (·.p)).toFinset * ud ≤ prodPow N (es.map (·.p)).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map (·.p)).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map (·.p)).toFinset, p5 ≤ q)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map (·.p)).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map (·.p)).toFinset, p5 < q)
    (lo hi base : ℕ) (hbase_mod : base % 30 = 0)
    (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hbase_le : base ≤ p5) (hp5_lt : p5 < base + 30)
    (hcheck : checkWheelBlock checkChild div3 ln ld un ud pMin es rem exceptions lo hi base = true) :
    False := by
  have hp5_ok := UALBF.QPN.ReflectiveCertSoundness.checkWheelBlock_sound
    (Nat.prime_of_mem_primeFactors hp5_mem) hp5_ge7 hbase_mod hbase_le hp5_lt hcheck
  exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions
    hs hlo4 hhi4 hud_pos hpMin p5 hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi hp5_ok

lemma sweepWheel_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N)
    (ln ld un ud pMin : ℕ) (es : List Entry) (lastP rem : ℕ)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (hs : ValidState N es lastP rem)
    (hlo4 : ln * prodPow N (es.map (·.p)).toFinset ≤ ld * prodSigma N (es.map (·.p)).toFinset)
    (hhi4 : prodSigma N (es.map (·.p)).toFinset * ud ≤ prodPow N (es.map (·.p)).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map (·.p)).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map (·.p)).toFinset, p5 ≤ q)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map (·.p)).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map (·.p)).toFinset, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi) :
    ∀ d base,
      sweepWheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi d base = true →
      base % 30 = 0 → base ≤ p5 → p5 < base + 30 * Nat.shiftLeft 1 d → False := by
  intro d base hcheck hbase_mod hbase_le hp5_lt_end
  have hp5_ok := UALBF.QPN.ReflectiveCertSoundness.sweepWheel_sound
    (Nat.prime_of_mem_primeFactors hp5_mem) hp5_ge7 hp5_le_hi d base hcheck hbase_mod hbase_le hp5_lt_end
  exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions
    hs hlo4 hhi4 hud_pos hpMin p5 hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi hp5_ok

lemma applyMultilinearLifts_valid {N : ℕ} (h_qpn : IsQuasiperfect N)
    (lifts : List (Nat × Nat × List (Nat × ExpWitness))) :
    ∀ {es es' : List Entry} {lastP rem : ℕ},
      applyMultilinearLifts lifts es = some es' →
      ValidState N es lastP rem →
      ValidState N es' lastP rem := by
  intro es es' lastP rem h hs
  obtain ⟨hv', hmap', hmem'⟩ := UALBF.QPN.ReflectiveCertSoundness.applyMultilinearLifts_valid
    h_qpn (fun es p wits steps start hv hp h2s hchk =>
      checkEvenRange_sound h_qpn hv hp steps start h2s hchk) lifts h hs.entries_valid
  exact ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
    by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_bound⟩

lemma eNumOf_eq_prod {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    eNumOf es = ∏ p ∈ (es.map (·.p)).toFinset, p := by
  induction es with
  | nil => simp [ReflectiveCertCore.eNumOf]
  | cons x xs ih =>
    have hnodup := List.nodup_cons.mp h.1
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩
    have hx_not_mem : x.p ∉ (xs.map (·.p)).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    simp only [ReflectiveCertCore.eNumOf, nat_mul_eq, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert hx_not_mem]
    exact congrArg (x.p * ·) (ih hxs)

lemma eDenOf_eq_prod {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    eDenOf es = ∏ p ∈ (es.map (·.p)).toFinset, (p - 1) := by
  induction es with
  | nil => simp [ReflectiveCertCore.eDenOf]
  | cons x xs ih =>
    have hnodup := List.nodup_cons.mp h.1
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩
    have hx_not_mem : x.p ∉ (xs.map (·.p)).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    simp only [ReflectiveCertCore.eDenOf, nat_mul_eq, nat_sub_eq, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert hx_not_mem]
    exact congrArg ((x.p - 1) * ·) (ih hxs)

/-- Euler-ceiling refutation parameterized by an explicit `N / φ(N) < ceilNum / ceilDen`
    hypothesis, avoiding any import of `AbundancyBound.lean`. -/
lemma eulerCeiling_contra {N ceilNum ceilDen : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hden_c_pos : 0 < ceilDen)
    (h_tot_bound : (N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ))
    (hcheck : ceilNum * (∏ p ∈ T, (p - 1)) ≤ ceilDen * (∏ p ∈ T, p)) :
    False := by
  have htot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have htot := Nat.totient_eq_mul_prod_factors N
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    have h_prod_pos : (0 : ℚ) < ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) := by
      apply Finset.prod_pos
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpinv : (p : ℚ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div (by linarith) (by norm_num)]; linarith
      linarith
    have h_inv_eq : (N : ℚ) / (N.totient : ℚ) =
        (∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹))⁻¹ := by
      rw [htot]
      field_simp [ne_of_gt hN_pos, ne_of_gt h_prod_pos]
    rw [h_inv_eq, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  have hsub_le : ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.prod_sdiff hT]
    have h1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors \ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.one_le_prod
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
      rw [one_le_div (by linarith)]; linarith
    have h2 : (0 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hT hp)).two_le
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hT_div : ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (hT hp)).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden_pos : (0 : ℚ) < ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => by have := (Nat.prime_of_mem_primeFactors (hT hp)).two_le; omega)
  have hcheck_q : (ceilNum : ℚ) / (ceilDen : ℚ) ≤
      ((∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    have hden_c : (0 : ℚ) < (ceilDen : ℚ) := Nat.cast_pos.mpr hden_c_pos
    rw [div_le_div_iff₀ hden_c hden_pos]
    have hq : ((ceilNum * ∏ p ∈ T, (p - 1) : ℕ) : ℚ) ≤
        ((ceilDen * ∏ p ∈ T, p : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcheck
    rw [Nat.cast_mul, Nat.cast_mul] at hq
    linarith
  rw [htot_eq] at h_tot_bound
  rw [← hT_div] at hcheck_q
  linarith


end UALBF.QPN.HagisCohen
