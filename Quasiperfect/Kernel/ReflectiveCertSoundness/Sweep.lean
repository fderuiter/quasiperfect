import Quasiperfect.Kernel.ReflectiveCertSoundness.Bounds
/-!
# Shared Wheel-Sweep and Multilinear-Lift Soundness (`ReflectiveCertSoundness.Sweep`)

Proves soundness of `quad_ratio_decreasing`, `checkHiLoop`, `checkRangeLU`,
`checkWheelBlock`, `sweepWheel`, and `applyMultilinearLifts`.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x * y ≤ x * y * y := by
    have : x * y ≤ y * y := Nat.mul_le_mul_right y hxy
    calc x * x * y = x * (x * y) := by ring
      _ ≤ x * (y * y) := Nat.mul_le_mul_left x this
      _ = x * y * y := by ring
  have h2 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  linarith

lemma checkHiLoop_sound {N l5n l5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hpMin : pMin ≤ N)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q) :
    ∀ steps hi,
      (∀ q ∈ N.primeFactors \ T5, q ≤ hi) →
      checkHiLoop l5n l5d pMin x hi steps = true →
      N.primeFactors \ T5 = ∅ := by
  intro steps
  induction steps with
  | zero => intro hi _ h; simp [checkHiLoop] at h
  | succ steps ih =>
    intro hi hle hcheck
    unfold checkHiLoop at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
    by_cases hhi_le : hi ≤ x
    · ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have := hgt q hq
      have := hle q hq
      omega
    · have hble : Nat.ble hi x = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hab : isAbundantNat (l5n * (hi * hi + hi + 1)) (l5d * (hi * hi)) pMin = true
      · by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hgt_ab, hgap_ab⟩ := isAbundantNat_sound hab
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq_not : q ∉ T5 := (Finset.mem_sdiff.mp hq).2
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hq_ge2 := qpn_factorization_ge_two h_qpn hq_mem
        have hT6_sub : insert q T5 ⊆ N.primeFactors :=
          Finset.insert_subset_iff.mpr ⟨hq_mem, hT5⟩
        have hP6 : prodPow N (insert q T5) = q ^ (N.factorization q) * prodPow N T5 := by
          rw [prodPow, Finset.prod_insert hq_not]; rfl
        have hS6 : prodSigma N (insert q T5) =
            sigma (q ^ (N.factorization q)) * prodSigma N T5 := by
          rw [prodSigma, Finset.prod_insert hq_not]; rfl
        have hquad : (hi * hi + hi + 1) * (q * q) ≤ (q * q + q + 1) * (hi * hi) :=
          quad_ratio_decreasing (hle q hq)
        have hmono : (q * q + q + 1) * q ^ (N.factorization q) ≤
            (q * q) * sigma (q ^ (N.factorization q)) := by
          have := sigma_pp_mono hq_prime hq_ge2
          rw [sigma_pp_eq_two hq_prime, sq] at this
          exact this
        have hstep : (hi * hi + hi + 1) * q ^ (N.factorization q) ≤
            (hi * hi) * sigma (q ^ (N.factorization q)) := by
          have hqsq_pos : 0 < q * q := Nat.mul_pos hq_prime.pos hq_prime.pos
          have h1 : (hi * hi + hi + 1) * q ^ (N.factorization q) * (q * q) ≤
              (hi * hi) * sigma (q ^ (N.factorization q)) * (q * q) := by
            calc (hi * hi + hi + 1) * q ^ (N.factorization q) * (q * q)
                = ((hi * hi + hi + 1) * (q * q)) * q ^ (N.factorization q) := by ring
              _ ≤ ((q * q + q + 1) * (hi * hi)) * q ^ (N.factorization q) :=
                  Nat.mul_le_mul_right _ hquad
              _ = (hi * hi) * ((q * q + q + 1) * q ^ (N.factorization q)) := by ring
              _ ≤ (hi * hi) * ((q * q) * sigma (q ^ (N.factorization q))) :=
                  Nat.mul_le_mul_left _ hmono
              _ = (hi * hi) * sigma (q ^ (N.factorization q)) * (q * q) := by ring
          exact Nat.le_of_mul_le_mul_right h1 hqsq_pos
        have hlo6 : (l5n * (hi * hi + hi + 1)) * prodPow N (insert q T5) ≤
            (l5d * (hi * hi)) * prodSigma N (insert q T5) := by
          rw [hP6, hS6]
          calc l5n * (hi * hi + hi + 1) * (q ^ (N.factorization q) * prodPow N T5)
              = ((hi * hi + hi + 1) * q ^ (N.factorization q)) * (l5n * prodPow N T5) := by ring
            _ ≤ ((hi * hi) * sigma (q ^ (N.factorization q))) * (l5d * prodSigma N T5) :=
                Nat.mul_le_mul hstep hlo5
            _ = l5d * (hi * hi) * (sigma (q ^ (N.factorization q)) * prodSigma N T5) := by ring
        exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt_ab hgap_ab
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hsc : isSmallComp hi = true
        · simp only [hsc, ↓reduceIte] at hcheck
          have hnotp := not_prime_of_isSmallComp hsc
          have hle' : ∀ q ∈ N.primeFactors \ T5, q ≤ hi - 1 := by
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
            have hqle := hle q hq
            have hqne : q ≠ hi := fun heq => hnotp (heq ▸ hqp)
            omega
          exact ih (hi - 1) hle' hcheck
        · simp [hsc] at hcheck

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard : (N.primeFactors \ T5).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False := by
  unfold checkRangeLU at hcheck
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_div_eq] at hcheck
  by_cases hab : isAbundantNat l5n l5d pMin = true
  · obtain ⟨h1, h2⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT5 hlo5 hpMin h1 h2
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hle : 2 * u5d ≤ u5n
    · have hble : Nat.ble (2 * u5d) u5n = true := Nat.ble_eq.mpr hle
      simp [hble] at hcheck
    · have hble : Nat.ble (2 * u5d) u5n = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      set hi := (2 * u5d - 1) / (2 * u5d - u5n)
      have hle_hi : ∀ q ∈ N.primeFactors \ T5, q ≤ hi := by
        intro q hq
        by_contra hgt_hi
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hdiff : N.primeFactors \ T5 = {q} := by
          have hc1 : (N.primeFactors \ T5).card = 1 := by
            have := Finset.card_pos.mpr ⟨q, hq⟩; omega
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1
          rw [hr] at hq ⊢
          have : q = r := Finset.mem_singleton.mp hq
          subst this; rfl
        have htail : prodSigma N (N.primeFactors \ T5) * (q - 1) ≤
            prodPow N (N.primeFactors \ T5) * q := by
          rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
          exact le_of_lt (sigma_pp_lt_euler hq_prime)
        have hq_ge : hi + 1 ≤ q := by omega
        have hd_pos : 0 < 2 * u5d - u5n := by omega
        have hdiv : 2 * u5d ≤ (hi + 1) * (2 * u5d - u5n) := by
          have h1 : (2 * u5d - u5n) * hi + (2 * u5d - 1) % (2 * u5d - u5n) = 2 * u5d - 1 :=
            Nat.div_add_mod (2 * u5d - 1) (2 * u5d - u5n)
          have h2 := Nat.mod_lt (2 * u5d - 1) hd_pos
          have h3 : (hi + 1) * (2 * u5d - u5n) = (2 * u5d - u5n) * hi + (2 * u5d - u5n) := by ring
          omega
        have hmul : 2 * u5d ≤ q * (2 * u5d - u5n) :=
          le_trans hdiv (Nat.mul_le_mul_right _ hq_ge)
        have hbound : u5n * q ≤ 2 * u5d * (q - 1) := by
          have hq1 : 1 ≤ q := by have := hq_prime.two_le; omega
          zify [hq1, show u5n ≤ 2 * u5d by omega] at hmul ⊢
          nlinarith
        exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5
          (by have := hq_prime.two_le; omega) htail hbound
      have hemp := checkHiLoop_sound h_qpn hT5 hlo5 hpMin hgt 12 hi hle_hi hcheck
      have htail : prodSigma N (N.primeFactors \ T5) * 1 ≤
          prodPow N (N.primeFactors \ T5) * 1 := by
        rw [hemp]; simp [prodSigma, prodPow]
      exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5 Nat.one_pos htail (by omega)

lemma checkWheelBlock_sound {checkPoint : Nat → Bool} {p base : ℕ}
    (hp_prime : p.Prime) (hp_ge7 : 7 ≤ p)
    (hbase_mod : base % 30 = 0) (hbase_le : base ≤ p) (hp_lt : p < base + 30)
    (hcheck : checkWheelBlock checkPoint base = true) :
    checkPoint p = true := by
  unfold checkWheelBlock at hcheck
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at hcheck
  have hm2 : p % 2 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm3 : p % 3 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm5 : p % 5 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hr_eq : p = base + (p - base) := by omega
  have hr_lt : p - base < 30 := by omega
  have hr2 : (p - base) % 2 ≠ 0 := by omega
  have hr3 : (p - base) % 3 ≠ 0 := by omega
  have hr5 : (p - base) % 5 ≠ 0 := by omega
  have hcases : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
      p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29 := by
    have hr_lt' : p - base < 30 := hr_lt
    interval_cases h : p - base <;> omega
  have ite_and : ∀ {b c : Bool}, (if b = true then c else false) = true → b = true ∧ c = true := by
    intro b c h; cases b <;> simp at h ⊢; exact h
  obtain ⟨h1, hcheck⟩ := ite_and hcheck
  obtain ⟨h2, hcheck⟩ := ite_and hcheck
  obtain ⟨h3', hcheck⟩ := ite_and hcheck
  obtain ⟨h4, hcheck⟩ := ite_and hcheck
  obtain ⟨h5, hcheck⟩ := ite_and hcheck
  obtain ⟨h6, hcheck⟩ := ite_and hcheck
  obtain ⟨h7, h8⟩ := ite_and hcheck
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3'
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

lemma sweepWheel_sound {checkPoint : Nat → Bool} {p hi : ℕ}
    (hp_prime : p.Prime) (hp_ge7 : 7 ≤ p) (hp_le_hi : p ≤ hi) :
    ∀ d base,
      sweepWheel checkPoint hi d base = true →
      base % 30 = 0 → base ≤ p → p < base + 30 * Nat.shiftLeft 1 d →
      checkPoint p = true := by
  intro d
  induction d with
  | zero =>
    intro base hcheck hbase_mod hbase_le hp_lt_end
    have hshift : Nat.shiftLeft 1 0 = 1 := rfl
    rw [hshift] at hp_lt_end
    unfold sweepWheel at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact checkWheelBlock_sound hp_prime hp_ge7 hbase_mod hbase_le (by omega) hcheck
  | succ d ih =>
    intro base hcheck hbase_mod hbase_le hp_lt_end
    unfold sweepWheel at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq, nat_mul_eq] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases h1 : sweepWheel checkPoint hi d base with
    | false => rw [h1] at hcheck; simp at hcheck
    | true =>
      rw [h1] at hcheck
      simp only [↓reduceIte] at hcheck
      have hshift_eq : Nat.shiftLeft 1 (d + 1) = Nat.shiftLeft 1 d + Nat.shiftLeft 1 d := by
        have h1' : Nat.shiftLeft 1 (d + 1) = 1 * 2 ^ (d + 1) := Nat.shiftLeft_eq 1 (d + 1)
        have h2' : Nat.shiftLeft 1 d = 1 * 2 ^ d := Nat.shiftLeft_eq 1 d
        rw [h1', h2']; ring
      have hmid_mod : (base + 30 * Nat.shiftLeft 1 d) % 30 = 0 := by omega
      by_cases hlt_mid : p < base + 30 * Nat.shiftLeft 1 d
      · exact ih base h1 hbase_mod hbase_le hlt_mid
      · exact ih (base + 30 * Nat.shiftLeft 1 d) hcheck hmid_mod (by omega)
          (by rw [hshift_eq] at hp_lt_end; omega)

lemma applyMultilinearLifts_valid {W : Type} {N : ℕ}
    {checkRange : List Entry → Nat → List (Nat × W) → Nat → Nat → Bool}
    (h_qpn : IsQuasiperfect N)
    (hRange : ∀ es p wits steps start,
      ValidEntries N es → p ∈ N.primeFactors → 2 ∣ start →
      checkRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k)
    (lifts : List (Nat × Nat × List (Nat × W))) :
    ∀ {es es' : List Entry},
      applyMultilinearLifts checkRange lifts es = some es' →
      ValidEntries N es →
      ValidEntries N es' ∧
      (es'.map Entry.p = es.map Entry.p) ∧
      (∀ y ∈ es', ∃ z ∈ es, y.p = z.p) := by
  induction lifts with
  | nil =>
    intro es es' h hv
    simp only [applyMultilinearLifts, Option.some.injEq] at h
    subst h
    exact ⟨hv, rfl, fun y hy => ⟨y, hy, rfl⟩⟩
  | cons hd tl ih =>
    intro es es' h hv
    rcases hd with ⟨idx, eNext, wits⟩
    unfold applyMultilinearLifts at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at h
    cases hget : es[idx]? with
    | none => rw [hget] at h; cases h
    | some x =>
      rw [hget] at h
      simp only at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcond
      obtain ⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩ := hcond
      have hx_mem : x ∈ es := List.mem_of_getElem? hget
      have hx_v := hv.2 x hx_mem
      have hv_even := qpn_factorization_even h_qpn x.p
      have hge_next : eNext ≤ N.factorization x.p := by
        by_contra hlt_e
        have hlo_e : x.e ≤ N.factorization x.p := hx_v.2.1
        have hhi_e : N.factorization x.p < x.e + 2 * ((eNext - x.e) / 2) := by omega
        exact hRange es x.p wits ((eNext - x.e) / 2) x.e hv hx_v.1
          (Nat.dvd_of_mod_eq_zero he2) hrange (N.factorization x.p) hlo_e hhi_e hv_even rfl
      obtain ⟨hv1, hmap1, hmem1⟩ := @updateEntry_valid N idx eNext false es x
        hv hget hge_next (fun h' => by cases h')
      obtain ⟨hv', hmap', hmem'⟩ := ih h hv1
      refine ⟨hv', hmap'.trans hmap1, fun y hy => ?_⟩
      obtain ⟨w, hw, hyw⟩ := hmem' y hy
      obtain ⟨z, hz, hwz⟩ := hmem1 w hw
      exact ⟨z, hz, hyw.trans hwz⟩

end UALBF.QPN.ReflectiveCertSoundness
