import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.HagisCohen
import Quasiperfect.Kernel.HagisCohenCore
import Mathlib.Data.Nat.Totient

/-!
# Soundness Proof for the Reflective Certificate Verifier (Hagis & Cohen 1982)

Proves soundness of the pure-kernel `Nat`/`Bool` certificate verifier defined in
`UALBF.QPN.HagisCohenCore`. No `axiom`, `sorry`, or `native_decide` is used.
-/

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.Engine.SieveSoundness

/-! ### Part 1: Soundness of Kernel Primality and Compositeness Checks -/

lemma not_prime_of_checkDiv6 {n d : ℕ} (hd : 2 ≤ d) (h : checkDiv6 n d = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_checkDiv6 hd h

lemma not_prime_of_hasDivTree {n k d : ℕ} (hd : 2 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_hasDivTree hd h

lemma not_prime_of_isComposite {n : ℕ} (h : isComposite n = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_isComposite h

lemma not_prime_of_isSmallComp {n : ℕ} (h : isSmallComp n = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_isSmallComp h

lemma not_prime_of_isSmallCompWheel {n : ℕ} (h : isSmallCompWheel n = true) : ¬ n.Prime := by
  unfold isSmallCompWheel at h
  simp only [cond_eq_ite, nat_mod_eq] at h
  by_cases h13 : n ≤ 13
  · simp [h13] at h
  · simp only [Nat.ble_eq, h13, ↓reduceIte] at h
    intro hp
    have hge : 14 ≤ n := by omega
    by_cases m7 : n % 7 = 0
    · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero m7) with h' | h' <;> omega
    · simp only [Nat.beq_eq, m7, ↓reduceIte] at h
      by_cases m11 : n % 11 = 0
      · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero m11) with h' | h' <;> omega
      · simp only [m11, ↓reduceIte] at h
        have m13 : n % 13 = 0 := by simpa using h
        rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero m13) with h' | h' <;> omega

lemma noDivRange_sound {n k d x : ℕ}
    (h : noDivRange n k d = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + 2 ^ k) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 :=
  NumberTheory.ReflectivePrimitives.noDivRange_sound h hx_lo hx_hi hx_sq

lemma prime_of_isPrimeCheck {q : ℕ} (h : isPrimeCheck q = true) : q.Prime := by
  unfold isPrimeCheck at h
  simp only [cond_eq_ite, nat_mul_eq] at h
  by_cases h1 : q ≤ 1
  · simp [h1] at h
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : q = 2
    · subst h2; exact Nat.prime_two
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      by_cases hbig : 1026 * 1026 ≤ q
      · simp [hbig] at h
      · simp only [hbig, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, ?_⟩
        intro m hm2 hmq hdvd
        by_cases hmsq : m * m ≤ q
        · have hmbig : m < 2 + 2 ^ 10 := by nlinarith
          exact noDivRange_sound h hm2 hmbig hmsq (Nat.mod_eq_zero_of_dvd hdvd)
        · obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp at hk <;> omega
          have hksq : k * k ≤ q := by nlinarith
          have hkbig : k < 2 + 2 ^ 10 := by nlinarith
          exact noDivRange_sound h hk2 hkbig hksq (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)

/-! ### Part 2: Soundness of Executable Arithmetic Helpers -/

lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) :=
  NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hp

/-! ### Part 3: ValidEntries and Automatic Product Bounds -/

abbrev ValidEntries := UALBF.QPN.ReflectiveCertSoundness.ValidEntries

lemma validEntries_subset {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    (es.map (·.p)).toFinset ⊆ N.primeFactors :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_subset h

lemma validEntries_bounds {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    0 < lDenOf es ∧
    0 < uDenOf es ∧
    lDenOf es ≤ prodPow N (es.map (·.p)).toFinset ∧
    lNumOf es * prodPow N (es.map (·.p)).toFinset ≤
      lDenOf es * prodSigma N (es.map (·.p)).toFinset ∧
    prodSigma N (es.map (·.p)).toFinset * uDenOf es ≤
      prodPow N (es.map (·.p)).toFinset * uNumOf es :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_bounds h

lemma validEntries_lDen_le_N {N : ℕ} (h_qpn : IsQuasiperfect N)
    {es : List Entry} (h : ValidEntries N es) : lDenOf es ≤ N :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_lDen_le_N h_qpn h

/-! ### Part 4: Soundness Proof of the Reflective Verifier -/

structure ValidState (N : ℕ) (es : List Entry) (lastP rem : ℕ) : Prop where
  entries_valid : ValidEntries N es
  entries_le_last : ∀ x ∈ es, x.p ≤ lastP
  all_covered : ∀ p ∈ N.primeFactors, p ∈ (es.map (·.p)).toFinset ∨ lastP < p
  rem_bound : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem

lemma validState_tail_gt {N : ℕ} {es : List Entry} {lastP rem : ℕ}
    (hs : ValidState N es lastP rem) {p : ℕ}
    (hp : p ∈ N.primeFactors \ (es.map (·.p)).toFinset) : lastP < p := by
  rw [Finset.mem_sdiff] at hp
  rcases hs.all_covered p hp.1 with hmem | hgt
  · exact absurd hmem hp.2
  · exact hgt

lemma hasPrime_sound {N q : ℕ} {es : List Entry} (hv : ValidEntries N es)
    (h : hasPrime q es = true) : q ∈ N.primeFactors :=
  UALBF.QPN.ReflectiveCertSoundness.hasPrime_sound hv h

lemma checkExpWit_sound {N p k : ℕ} {es : List Entry} {w : ExpWitness}
    (h_qpn : IsQuasiperfect N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkExpWit es p k w = true) :
    N.factorization p ≠ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  cases w with
  | mod8 =>
    intro heq
    unfold checkExpWit at hcheck
    simp only [nat_mod_eq] at hcheck
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
    rcases hcheck with (⟨h83, h4⟩ | ⟨⟨h85, h0⟩, h6⟩) | ⟨⟨h81, h0⟩, h2⟩
    · have := qpn_exp_mod8_3 h_qpn hp h83; rw [heq] at this; simp [this] at h4
    · have := qpn_exp_mod8_5 h_qpn hp h85; rw [heq] at this
      rcases this with h' | h'
      · simp [h'] at h0
      · simp [h'] at h6
    · have := qpn_exp_mod8_1 h_qpn hp h81; rw [heq] at this
      rcases this with h' | h'
      · simp [h'] at h0
      · simp [h'] at h2
  | mod3 =>
    intro heq
    unfold checkExpWit at hcheck
    simp only [nat_add_eq, nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨hhas3, hmod3⟩ := hcheck
    have h3 : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hasPrime_sound hv hhas3)
    rcases hmod3 with ⟨hp3, hk3⟩ | hsig3
    · exact qpn_exp_mod3_rule h_qpn h3 hp hp3 (by rw [heq]; exact hk3)
    · obtain ⟨j, hj⟩ := hk_even
      have hexact : ExactValuation p (2 * j) N := by
        rw [← hj, ← heq]; exact qpn_exact_val h_qpn hp
      have hbad : sigma (p ^ (2 * j)) % 3 = 0 := by
        rw [← hj, ← sigmaPP_eq_sigma hprime]; exact hsig3
      exact rust_sieve_soundness_mod_3 h_qpn (Nat.mod_eq_zero_of_dvd h3) hprime hbad hexact
  | cattaneo q =>
    unfold checkExpWit at hcheck
    simp only [nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
    obtain ⟨⟨⟨hq_p, hq_ne2⟩, hq_mod⟩, hdvd⟩ := hcheck
    have hq_prime := prime_of_isPrimeCheck hq_p
    have hq_odd : q ≠ 2 := by intro h; simp [h] at hq_ne2
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
    exact qpn_exp_ne_of_cattaneo h_qpn hp hk_even hq_prime hq_odd hq_mod h_sig_dvd
  | coprime q =>
    unfold checkExpWit at hcheck
    simp only [nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcheck
    have hq_mem := hasPrime_sound hv hcheck.1
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hcheck.2
    exact qpn_exp_ne_of_coprime h_qpn hp hq_mem hk_even h_sig_dvd

lemma checkEvenRange_sound {N p : ℕ} {es : List Entry} {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) :
    ∀ steps start, 2 ∣ start → checkEvenRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k := by
  intro steps
  induction steps with
  | zero => intro start _ _ k hlo hhi _; omega
  | succ steps ih =>
    intro start h2s hcheck k hlo hhi h2k
    unfold checkEvenRange at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    cases hlu : lookupExpWit start wits with
    | none => rw [hlu] at hcheck; cases hcheck
    | some w =>
      rw [hlu] at hcheck
      simp only at hcheck
      cases hcw : checkExpWit es p start w with
      | false => rw [hcw] at hcheck; simp at hcheck
      | true =>
        rw [hcw] at hcheck
        simp only [↓reduceIte] at hcheck
        by_cases hkeq : k = start
        · subst hkeq
          exact checkExpWit_sound h_qpn hv hp h2s hcw
        · have hge : start + 2 ≤ k := by
            obtain ⟨a, rfl⟩ := h2s
            obtain ⟨b, rfl⟩ := h2k
            omega
          exact ih (start + 2) (by obtain ⟨a, rfl⟩ := h2s; exact ⟨a + 1, by ring⟩) hcheck k hge (by omega) h2k

lemma updateEntry_valid {N idx e' : ℕ} {f' : Bool} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : es[idx]? = some x)
    (he' : e' ≤ N.factorization x.p) (hf' : f' = true → N.factorization x.p = e') :
    ValidEntries N (updateEntry idx e' f' es) ∧
    ((updateEntry idx e' f' es).map (·.p) = es.map (·.p)) ∧
    (∀ y ∈ updateEntry idx e' f' es, ∃ z ∈ es, y.p = z.p) :=
  UALBF.QPN.ReflectiveCertSoundness.updateEntry_valid hv hget he' hf'

lemma isAbundantNat_sound {lNum lDen pMin : ℕ} (h : isAbundantNat lNum lDen pMin = true) :
    2 * lDen < lNum ∧ lDen < (lNum - 2 * lDen) * pMin :=
  UALBF.QPN.ReflectiveCertSoundness.isAbundantNat_sound h

lemma memNat_iff {x : ℕ} {l : List ℕ} : memNat x l = true ↔ x ∈ l :=
  NumberTheory.ReflectivePrimitives.memNat_iff

lemma checkCompOutside_sound {allowed : List ℕ} :
    ∀ steps start, checkCompOutside allowed steps start = true →
      ∀ x, start ≤ x → x < start + steps → x.Prime → x ∈ allowed :=
  UALBF.QPN.ReflectiveCertSoundness.checkCompOutside_sound

lemma allInRange_sound {lo hi : ℕ} {qs : List ℕ} (h : allInRange lo hi qs = true) :
    ∀ q ∈ qs, lo < q ∧ q < hi :=
  UALBF.QPN.ReflectiveCertSoundness.allInRange_sound h

lemma prodPredList_pos {qs : List ℕ} (hqs : ∀ q ∈ qs, 2 ≤ q) : 0 < prodPredList qs :=
  NumberTheory.ReflectivePrimitives.prodPredList_pos hqs

lemma nat_euler_head_tail_bound (S : Finset ℕ) (qs : List ℕ) (T : ℕ)
    (hT : 2 ≤ T)
    (hS2 : ∀ p ∈ S, 2 ≤ p)
    (h_head : ∀ p ∈ S, p < T → p ∈ qs)
    (hqs : ∀ q ∈ qs, 2 ≤ q ∧ q < T)
    (hcard : S.card ≤ qs.length) :
    (∏ p ∈ S, p) * prodPredList qs ≤ (∏ p ∈ S, (p - 1)) * prodList qs :=
  UALBF.QPN.ReflectiveCertSoundness.nat_euler_head_tail_bound S qs T hT hS2 h_head hqs hcard

lemma sigmaModList_sound {N x : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map (·.p)).toFinset % x = sigmaModList x es :=
  UALBF.QPN.ReflectiveCertSoundness.sigmaModList_sound hv hfix

lemma qpn_sigma_prefix_mod_last {N x : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hx_mem : x ∈ N.primeFactors)
    (hdiff : N.primeFactors \ T = {x}) (hx1 : 1 < x) :
    prodSigma N T % x = 1 := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx_dvd_N : x ∣ N := Nat.dvd_of_mem_primeFactors hx_mem
  have hsig_eq : sigma N = prodSigma N T * sigma (x ^ (N.factorization x)) := by
    have hs := sigma_split hN hT
    have hsing : prodSigma N {x} = sigma (x ^ (N.factorization x)) := by
      simp [prodSigma]
    rw [hdiff, hsing] at hs
    exact hs
  have hsig_x_mod : sigma (x ^ (N.factorization x)) % x = 1 := by
    rw [sigma_pp_eq_geom hx_prime]
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have hdvd : x ∣ ∑ k ∈ Finset.range (N.factorization x), x ^ (k + 1) := by
      apply Finset.dvd_sum
      intro k _
      exact ⟨x ^ k, by rw [pow_succ, mul_comm]⟩
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx1
  have h2N1 : sigma N % x = 1 := by
    rw [h_qpn.2]
    obtain ⟨c, hc⟩ := hx_dvd_N
    rw [hc]
    have : 2 * (x * c) + 1 = 1 + x * (2 * c) := by ring
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx1
  rw [hsig_eq, Nat.mul_mod, hsig_x_mod, mul_one, Nat.mod_mod] at h2N1
  exact h2N1

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) :=
  UALBF.QPN.ReflectiveCertSoundness.quad_ratio_decreasing hxy

lemma add_prime_valid {N p eInit : ℕ} {es : List Entry} {lastP rem : ℕ}
    (hs : ValidState N es lastP rem)
    (hp_mem : p ∈ N.primeFactors) (hp_gt : lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (es.map (·.p)).toFinset, p ≤ q)
    (he_le : eInit ≤ N.factorization p) :
    ValidState N ({ p := p, e := eInit, fixed := false } :: es) p (rem - 1) := by
  have hp_not_mem : p ∉ es.map (·.p) := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    have := hs.entries_le_last y hy
    omega
  have hp_not_fin : p ∉ (es.map (·.p)).toFinset := by
    simpa [List.mem_toFinset] using hp_not_mem
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hp_not_mem, hs.entries_valid.1]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hp_mem, he_le, fun h => by cases h⟩
    · exact hs.entries_valid.2 y hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact le_trans (hs.entries_le_last y hy) (le_of_lt hp_gt)
  · intro q hq
    rcases hs.all_covered q hq with hmem | hgt
    · left; simp [List.toFinset_cons, hmem]
    · by_cases hqp : q = p
      · subst hqp; left; simp [List.toFinset_cons]
      · have hq_not : q ∉ (es.map (·.p)).toFinset := by
          intro hm
          rw [List.mem_toFinset, List.mem_map] at hm
          rcases hm with ⟨y, hy, rfl⟩
          have := hs.entries_le_last y hy
          omega
        have hle := hp_min q (Finset.mem_sdiff.mpr ⟨hq, hq_not⟩)
        right; omega
  · have hset : (({ p := p, e := eInit, fixed := false } :: es).map (·.p)).toFinset =
        insert p (es.map (·.p)).toFinset := by simp [List.toFinset_cons]
    rw [hset]
    have hdiff_eq : N.primeFactors \ insert p (es.map (·.p)).toFinset =
        (N.primeFactors \ (es.map (·.p)).toFinset).erase p := by
      ext q; simp [and_left_comm]
    rw [hdiff_eq]
    have hp_in_diff : p ∈ N.primeFactors \ (es.map (·.p)).toFinset :=
      Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_fin⟩
    rw [Finset.card_erase_of_mem hp_in_diff]
    have := hs.rem_bound
    omega

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard_rem : (N.primeFactors \ T5).card ≤ 1)
    (hgt_rem : ∀ p ∈ N.primeFactors \ T5, x < p)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkRangeLU_sound
    h_qpn hT5 hlo5 hhi5 hu5d_pos hpMin hcard_rem hgt_rem hcheck

lemma checkP5Fast_sound {N ln ld un ud pMin x : ℕ} {T4 : Finset ℕ} {div3 : Bool}
    (h_qpn : IsQuasiperfect N) (hdiv3 : div3 = true → 3 ∣ N) (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ T4)
    (hcard_rem : (N.primeFactors \ insert x T4).card ≤ 1)
    (hgt_rem : ∀ p ∈ N.primeFactors \ insert x T4, x < p)
    (hcheck : checkP5Fast div3 ln ld un ud pMin x = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hT5_sub : insert x T4 ⊆ N.primeFactors := Finset.insert_subset_iff.mpr ⟨hx_mem, hT4⟩
  have hP5 : prodPow N (insert x T4) = x ^ (N.factorization x) * prodPow N T4 := by
    rw [prodPow, Finset.prod_insert hx_not]; rfl
  have hS5 : prodSigma N (insert x T4) = sigma (x ^ (N.factorization x)) * prodSigma N T4 := by
    rw [prodSigma, Finset.prod_insert hx_not]; rfl
  have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
  have hx_sub_pos : 0 < x - 1 := by have := hx_prime.two_le; omega
  have hhi_eul : prodSigma N (insert x T4) * (ud * (x - 1)) ≤
      prodPow N (insert x T4) * (un * x) := by
    rw [hP5, hS5]
    calc sigma (x ^ (N.factorization x)) * prodSigma N T4 * (ud * (x - 1))
        = (sigma (x ^ (N.factorization x)) * (x - 1)) * (prodSigma N T4 * ud) := by ring
      _ ≤ (x ^ (N.factorization x) * x) * (prodPow N T4 * un) :=
          Nat.mul_le_mul (le_of_lt (sigma_pp_lt_euler hx_prime)) hhi4
      _ = x ^ (N.factorization x) * prodPow N T4 * (un * x) := by ring
  have hlo_e2 : (ln * (x * x + x + 1)) * prodPow N (insert x T4) ≤
      (ld * (x * x)) * prodSigma N (insert x T4) := by
    rw [hP5, hS5]
    have hmono : (x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x) * sigma (x ^ (N.factorization x)) := by
      have := sigma_pp_mono hx_prime hx_ge2
      rw [sigma_pp_eq_two hx_prime, sq] at this
      exact this
    calc ln * (x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
        = ((x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
      _ ≤ ((x * x) * sigma (x ^ (N.factorization x))) * (ld * prodSigma N T4) :=
          Nat.mul_le_mul hmono hlo4
      _ = ld * (x * x) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
  have hlo_e4 : 4 ≤ N.factorization x →
      (ln * (x * x * (x * x) + x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
      (ld * (x * x * (x * x))) * prodSigma N (insert x T4) := by
    intro hge4
    rw [hP5, hS5]
    have hmono : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at this
      have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 4 = x * x * (x * x) := by ring
      rw [h1, h2] at this
      exact this
    calc ln * (x * x * (x * x) + x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
        = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
      _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) * (ld * prodSigma N T4) :=
          Nat.mul_le_mul hmono hlo4
      _ = ld * (x * x * (x * x)) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
  unfold checkP5Fast at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq] at hcheck
  by_cases hsc : isSmallCompWheel x = true
  · exact absurd hx_prime (not_prime_of_isSmallCompWheel hsc)
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hcond : ((Nat.beq (x % 8) 1 || Nat.beq (x % 8) 7) && (!div3 || Nat.beq (x % 3) 2)) = true
    · simp only [hcond, ↓reduceIte] at hcheck
      by_cases hfast : checkRangeLU (ln * (x * x + x + 1)) (ld * (x * x)) (un * x) (ud * (x - 1)) pMin x = true
      · exact checkRangeLU_sound h_qpn hT5_sub hlo_e2 hhi_eul (Nat.mul_pos hud_pos hx_sub_pos) hpMin hcard_rem hgt_rem hfast
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hcomp : isComposite x = true
        · exact absurd hx_prime (not_prime_of_isComposite hcomp)
        · simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hcEq : checkRangeLU (ln * (x * x + x + 1)) (ld * (x * x)) (un * (x * x + x + 1)) (ud * (x * x)) pMin x
          · rw [hcEq] at hcheck; simp at hcheck
          · rw [hcEq] at hcheck; simp only [↓reduceIte] at hcheck
            obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
            by_cases hv2 : N.factorization x = 2
            · have hhi_eq : prodSigma N (insert x T4) * (ud * (x * x)) ≤
                  prodPow N (insert x T4) * (un * (x * x + x + 1)) := by
                rw [hP5, hS5, hv2, sigma_pp_eq_two hx_prime, sq]
                calc (x * x + x + 1) * prodSigma N T4 * (ud * (x * x))
                    = (x * x + x + 1) * (x * x) * (prodSigma N T4 * ud) := by ring
                  _ ≤ (x * x + x + 1) * (x * x) * (prodPow N T4 * un) := Nat.mul_le_mul_left _ hhi4
                  _ = x * x * prodPow N T4 * (un * (x * x + x + 1)) := by ring
              exact checkRangeLU_sound h_qpn hT5_sub hlo_e2 hhi_eq
                (Nat.mul_pos hud_pos (Nat.mul_pos hx_prime.pos hx_prime.pos)) hpMin hcard_rem hgt_rem hcEq
            · have hge4 : 4 ≤ N.factorization x := by omega
              exact checkRangeLU_sound h_qpn hT5_sub (hlo_e4 hge4) hhi_eul
                (Nat.mul_pos hud_pos hx_sub_pos) hpMin hcard_rem hgt_rem hcheck
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hodd : x % 2 = 1 := qpn_prime_odd h_qpn hx_mem
      have hge4 : 4 ≤ N.factorization x := by
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
        by_cases hx3 : x = 3
        · subst hx3
          have h4 := qpn_exp_mod8_3 h_qpn hx_mem (by decide)
          omega
        · by_cases h8 : x % 8 = 3 ∨ x % 8 = 5
          · rcases h8 with h83 | h85
            · have := qpn_exp_mod8_3 h_qpn hx_mem h83; omega
            · have := qpn_exp_mod8_5 h_qpn hx_mem h85; omega
          · have hdiv3_true : div3 = true := by
              cases div3 with
              | false =>
                simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.or_eq_true, Nat.beq_eq] at hcond
                omega
              | true => rfl
            have h3 : 3 ∣ N := hdiv3 hdiv3_true
            have h3ne0 : x % 3 ≠ 0 := by
              intro h0
              rcases hx_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
            simp only [hdiv3_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcond
            exact qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (by omega)
      by_cases hfast : checkRangeLU (ln * (x * x * (x * x) + x * x * x + x * x + x + 1))
          (ld * (x * x * (x * x))) (un * x) (ud * (x - 1)) pMin x = true
      · exact checkRangeLU_sound h_qpn hT5_sub (hlo_e4 hge4) hhi_eul
          (Nat.mul_pos hud_pos hx_sub_pos) hpMin hcard_rem hgt_rem hfast
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcheck
        exact absurd hx_prime (not_prime_of_isComposite hcheck)

private lemma no_int_sq_between {s : ℕ} {y : ℤ}
    (hlo : (s : ℤ) * (s : ℤ) < y * y)
    (hhi : y * y < ((s : ℤ) + 1) * ((s : ℤ) + 1)) : False := by
  by_cases hy0 : 0 ≤ y
  · have h1 : (s : ℤ) < y := by nlinarith
    have h2 : y < (s : ℤ) + 1 := by nlinarith
    omega
  · have h1 : (s : ℤ) < -y := by nlinarith
    have h2 : -y < (s : ℤ) + 1 := by nlinarith
    omega

private lemma allFixed_prod_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodPow N (es.map (·.p)).toFinset = lDenOf es ∧
    prodSigma N (es.map (·.p)).toFinset = lNumOf es := by
  induction es with
  | nil => simp [prodPow, prodSigma, ReflectiveCertCore.lDenOf, ReflectiveCertCore.lNumOf]
  | cons x xs ih =>
    unfold ReflectiveCertCore.allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have hxv := hv.2 x (List.mem_cons_self ..)
    have hxs : ValidEntries N xs :=
      ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨hPxs, hSxs⟩ := ih hxs hfix.2
    have hx_not : x.p ∉ (xs.map (·.p)).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hx_prime := Nat.prime_of_mem_primeFactors hxv.1
    have hx_eq : N.factorization x.p = x.e := hxv.2.2 hfix.1
    constructor
    · simp only [List.map_cons, List.toFinset_cons, prodPow, Finset.prod_insert hx_not,
        ReflectiveCertCore.lDenOf, nat_mul_eq, nat_pow_eq]
      rw [hx_eq]
      exact congrArg (x.p ^ x.e * ·) hPxs
    · simp only [List.map_cons, List.toFinset_cons, prodSigma, Finset.prod_insert hx_not,
        ReflectiveCertCore.lNumOf, nat_mul_eq]
      rw [hx_eq, NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hx_prime]
      exact congrArg (sigma (x.p ^ x.e) * ·) hSxs

lemma checkP6Wit_sound {N lNum lDen uNum uDen pMin x : ℕ} {es : List Entry} {w : P6Witness}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map (·.p)).toFinset ≤ lDen * prodSigma N (es.map (·.p)).toFinset)
    (hhi : prodSigma N (es.map (·.p)).toFinset * uDen ≤ prodPow N (es.map (·.p)).toFinset * uNum)
    (huDen_pos : 0 < uDen)
    (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ (es.map (·.p)).toFinset)
    (hdiff : N.primeFactors \ (es.map (·.p)).toFinset = {x})
    (hcheck : checkP6Wit es lNum lDen uNum uDen pMin x w = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hT_sub := validEntries_subset hv
  cases w with
  | comp d =>
    unfold checkP6Wit at hcheck
    simp only [nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
    obtain ⟨⟨hd1, hdx⟩, hdvd⟩ := hcheck
    rcases hx_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl <;> omega
  | minExp =>
    unfold checkP6Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_mod_eq] at hcheck
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨hmod, hab⟩ := hcheck
    have hge4 : 4 ≤ N.factorization x := by
      have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
      rcases hmod with (h83 | h85) | ⟨hhas3, h31⟩
      · have := qpn_exp_mod8_3 h_qpn hx_mem h83; omega
      · have := qpn_exp_mod8_5 h_qpn hx_mem h85; omega
      · have h3 : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hasPrime_sound hv hhas3)
        exact qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (Or.inr (Or.inr h31))
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
    have hT6_sub : insert x (es.map (·.p)).toFinset ⊆ N.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨hx_mem, hT_sub⟩
    have hP6 : prodPow N (insert x (es.map (·.p)).toFinset) =
        x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset := by
      rw [prodPow, Finset.prod_insert hx_not]; rfl
    have hS6 : prodSigma N (insert x (es.map (·.p)).toFinset) =
        sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset := by
      rw [prodSigma, Finset.prod_insert hx_not]; rfl
    have hmono : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at this
      have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 4 = x * x * (x * x) := by ring
      rw [h1, h2] at this
      exact this
    have hlo6 : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
          prodPow N (insert x (es.map (·.p)).toFinset) ≤
        (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map (·.p)).toFinset) := by
      rw [hP6, hS6]
      calc lNum * (x * x * (x * x) + x * x * x + x * x + x + 1) *
            (x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset)
          = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
            (lNum * prodPow N (es.map (·.p)).toFinset) := by ring
        _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
            (lDen * prodSigma N (es.map (·.p)).toFinset) := Nat.mul_le_mul hmono hlo
        _ = lDen * (x * x * (x * x)) *
            (sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset) := by ring
    exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt hgap
  | split2 =>
    unfold checkP6Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq] at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hdef, hab⟩ := hcheck
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
    by_cases hv2 : N.factorization x = 2
    · have htail : prodSigma N (N.primeFactors \ (es.map (·.p)).toFinset) * (x * x) ≤
          prodPow N (N.primeFactors \ (es.map (·.p)).toFinset) * (x * x + x + 1) := by
        rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton,
          hv2, sigma_pp_eq_two hx_prime, sq]
        linarith
      exact qpn_deficient_contra h_qpn hT_sub huDen_pos hhi
        (Nat.mul_pos hx_prime.pos hx_prime.pos) htail hdef
    · have hge4 : 4 ≤ N.factorization x := by omega
      obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
      have hT6_sub : insert x (es.map (·.p)).toFinset ⊆ N.primeFactors :=
        Finset.insert_subset_iff.mpr ⟨hx_mem, hT_sub⟩
      have hP6 : prodPow N (insert x (es.map (·.p)).toFinset) =
          x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset := by
        rw [prodPow, Finset.prod_insert hx_not]; rfl
      have hS6 : prodSigma N (insert x (es.map (·.p)).toFinset) =
          sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset := by
        rw [prodSigma, Finset.prod_insert hx_not]; rfl
      have hmono : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
          (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
        have := sigma_pp_mono hx_prime hge4
        rw [sigma_pp_eq_four hx_prime] at this
        have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
        have h2 : x ^ 4 = x * x * (x * x) := by ring
        rw [h1, h2] at this
        exact this
      have hlo6 : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
            prodPow N (insert x (es.map (·.p)).toFinset) ≤
          (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map (·.p)).toFinset) := by
        rw [hP6, hS6]
        calc lNum * (x * x * (x * x) + x * x * x + x * x + x + 1) *
              (x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset)
            = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
              (lNum * prodPow N (es.map (·.p)).toFinset) := by ring
          _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
              (lDen * prodSigma N (es.map (·.p)).toFinset) := Nat.mul_le_mul hmono hlo
          _ = lDen * (x * x * (x * x)) *
              (sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset) := by ring
      exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt hgap
  | modM =>
    unfold checkP6Wit at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hcheck
    obtain ⟨⟨hfix, hx1⟩, hne1⟩ := hcheck
    have hmod1 := qpn_sigma_prefix_mod_last h_qpn hT_sub hx_mem hdiff hx1
    rw [sigmaModList_sound hv hfix] at hmod1
    rw [hmod1] at hne1
    simp at hne1
  | disc s =>
    unfold checkP6Wit at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hfix, hSlt2M⟩, h1leS⟩, hlo_sq⟩, hhi_sq⟩, hab⟩ := hcheck
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
    by_cases hv2 : N.factorization x = 2
    · obtain ⟨hPeq, hSeq⟩ := allFixed_prod_eq hv hfix
      have hN : N ≠ 0 := h_qpn.1.ne'
      have hN_eq : N = lDenOf es * (x * x) := by
        have hs := prodPow_split hN hT_sub
        rw [hdiff, hPeq, prodPow, Finset.prod_singleton, hv2, sq] at hs
        exact hs
      have hS_eq : sigma N = lNumOf es * (x * x + x + 1) := by
        have hs := sigma_split hN hT_sub
        rw [hdiff, hSeq, prodSigma, Finset.prod_singleton, hv2, sigma_pp_eq_two hx_prime] at hs
        exact hs
      have hqpn_eq : lNumOf es * (x * x + x + 1) = 2 * (lDenOf es * (x * x)) + 1 := by
        rw [← hS_eq, ← hN_eq]; exact h_qpn.2
      set M := lDenOf es
      set S := lNumOf es
      set d := S * S + 4 * ((2 * M - S) * (S - 1))
      set y : ℤ := 2 * (2 * (M : ℤ) - (S : ℤ)) * (x : ℤ) - (S : ℤ)
      have hy_sq : y * y = (d : ℤ) := by
        have hqpn_z : (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1) =
            2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 := by exact_mod_cast hqpn_eq
        have hd_z : (d : ℤ) = (S : ℤ) * (S : ℤ) + 4 * ((2 * (M : ℤ) - (S : ℤ)) * ((S : ℤ) - 1)) := by
          dsimp only [d]
          zify [le_of_lt hSlt2M, h1leS]
        have halg : y * y - ((S : ℤ) * (S : ℤ) + 4 * ((2 * (M : ℤ) - (S : ℤ)) * ((S : ℤ) - 1))) =
            4 * (2 * (M : ℤ) - (S : ℤ)) *
              (2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 - (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1)) := by
          dsimp only [y]; ring
        rw [hd_z]
        rw [hqpn_z] at halg
        linarith
      have hlo_z : (s : ℤ) * (s : ℤ) < y * y := by
        rw [hy_sq]; exact_mod_cast hlo_sq
      have hhi_z : y * y < ((s : ℤ) + 1) * ((s : ℤ) + 1) := by
        rw [hy_sq]; exact_mod_cast hhi_sq
      exact no_int_sq_between hlo_z hhi_z
    · have hge4 : 4 ≤ N.factorization x := by omega
      obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
      have hT6_sub : insert x (es.map (·.p)).toFinset ⊆ N.primeFactors :=
        Finset.insert_subset_iff.mpr ⟨hx_mem, hT_sub⟩
      have hP6 : prodPow N (insert x (es.map (·.p)).toFinset) =
          x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset := by
        rw [prodPow, Finset.prod_insert hx_not]; rfl
      have hS6 : prodSigma N (insert x (es.map (·.p)).toFinset) =
          sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset := by
        rw [prodSigma, Finset.prod_insert hx_not]; rfl
      have hmono : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
          (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
        have := sigma_pp_mono hx_prime hge4
        rw [sigma_pp_eq_four hx_prime] at this
        have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
        have h2 : x ^ 4 = x * x * (x * x) := by ring
        rw [h1, h2] at this
        exact this
      have hlo6 : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
            prodPow N (insert x (es.map (·.p)).toFinset) ≤
          (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map (·.p)).toFinset) := by
        rw [hP6, hS6]
        calc lNum * (x * x * (x * x) + x * x * x + x * x + x + 1) *
              (x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset)
            = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
              (lNum * prodPow N (es.map (·.p)).toFinset) := by ring
          _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
              (lDen * prodSigma N (es.map (·.p)).toFinset) := Nat.mul_le_mul hmono hlo
          _ = lDen * (x * x * (x * x)) *
              (sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset) := by ring
      exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt hgap

lemma checkP6Range_sound {N lNum lDen uNum uDen pMin : ℕ} {es : List Entry} {wits : List (Nat × P6Witness)}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map (·.p)).toFinset ≤ lDen * prodSigma N (es.map (·.p)).toFinset)
    (hhi : prodSigma N (es.map (·.p)).toFinset * uDen ≤ prodPow N (es.map (·.p)).toFinset * uNum)
    (huDen_pos : 0 < uDen)
    (hpMin : pMin ≤ N)
    {p6 : ℕ} (hp6_mem : p6 ∈ N.primeFactors) (hp6_not : p6 ∉ (es.map (·.p)).toFinset)
    (hdiff : N.primeFactors \ (es.map (·.p)).toFinset = {p6}) :
    ∀ steps start, start ≤ p6 → p6 < start + steps →
      checkP6Range es lNum lDen uNum uDen pMin wits steps start = true → False := by
  intro steps
  induction steps with
  | zero => intro start h1 h2 _; omega
  | succ steps ih =>
    intro start h1 h2 hcheck
    unfold checkP6Range at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    by_cases heq : p6 = start
    · subst heq
      have hp6_prime := Nat.prime_of_mem_primeFactors hp6_mem
      have hsc : isSmallComp p6 = false := by
        cases h : isSmallComp p6
        · rfl
        · exact absurd hp6_prime (not_prime_of_isSmallComp h)
      have hc : isComposite p6 = false := by
        cases h : isComposite p6
        · rfl
        · exact absurd hp6_prime (not_prime_of_isComposite h)
      simp only [hsc, hc, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hlu : lookupP6Wit p6 wits with
      | none => rw [hlu] at hcheck; simp at hcheck
      | some w =>
        rw [hlu] at hcheck
        simp only at hcheck
        cases hcw : checkP6Wit es lNum lDen uNum uDen pMin p6 w with
        | false => simp [hcw] at hcheck
        | true => exact checkP6Wit_sound h_qpn hv hlo hhi huDen_pos hpMin hp6_mem hp6_not hdiff hcw
    · cases hsc : isSmallComp start
      · cases hc : isComposite start
        · simp only [hsc, hc, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hlu : lookupP6Wit start wits with
          | none => rw [hlu] at hcheck; exact Bool.noConfusion hcheck
          | some w =>
            rw [hlu] at hcheck
            cases hcw : checkP6Wit es lNum lDen uNum uDen pMin start w with
            | false => simp [hcw] at hcheck
            | true => simp [hcw] at hcheck; exact ih (start + 1) (by omega) (by omega) hcheck
        · simp only [hsc, hc, Bool.false_eq_true, ↓reduceIte] at hcheck
          exact ih (start + 1) (by omega) (by omega) hcheck
      · simp only [hsc, ↓reduceIte] at hcheck
        exact ih (start + 1) (by omega) (by omega) hcheck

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

lemma verifyCertWithCeiling_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (ceilNum ceilDen : ℕ)
    (h_ceil : 0 < ceilDen → (N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ)) :
    ∀ fuel c es lastP rem,
      verifyCertWithCeiling ceilNum ceilDen fuel c es lastP rem = true →
      ValidState N es lastP rem → False := by
  intro fuel
  induction fuel with
  | zero => intro c es lastP rem h _; simp [verifyCertWithCeiling] at h
  | succ fuel ih =>
    intro c es lastP rem hcheck hs
    cases c with
    | abundant =>
      unfold verifyCertWithCeiling at hcheck
      obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
      have hsub := validEntries_subset hs.entries_valid
      have hlo := (validEntries_bounds hs.entries_valid).2.2.2.1
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
    | deficient qs T =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨⟨hlen, hlt⟩, hrange⟩, hcomp⟩, hbound⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hqs_range := allInRange_sound hrange
      have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q ∧ q < T := by
        intro q hq
        have hr := hqs_range q hq
        by_cases hq2 : 2 ≤ q
        · exact ⟨hq2, hr.2⟩
        · have hq1 : q = 1 := by omega
          have hpred0 : prodPredList qs = 0 := by
            clear hlen hcomp hbound hqs_range hrange
            induction qs with
            | nil => simp at hq
            | cons a as iha =>
              rcases List.mem_cons.mp hq with rfl | hq'
              · simp [NumberTheory.ReflectivePrimitives.prodPredList, hq1]
              · simp [NumberTheory.ReflectivePrimitives.prodPredList, iha hq']
          rw [hpred0] at hbound
          have hu_pos : 0 < uNumOf es := by
            by_contra h0
            have hu0 : uNumOf es = 0 := by omega
            have hhi : prodSigma N Tpref * uDenOf es ≤ prodPow N Tpref * uNumOf es := hb.2.2.2.2
            rw [hu0, mul_zero] at hhi
            have hS_pos : 0 < prodSigma N Tpref := by
              rw [← sigma_prodPow hsub]
              exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
            have := Nat.mul_pos hS_pos hb.2.1
            omega
          have hpl_pos : 0 < prodList qs := by
            clear hlen hcomp hbound hq hq2 hq1 hpred0 hrange
            induction qs with
            | nil => simp [NumberTheory.ReflectivePrimitives.prodList]
            | cons a as iha =>
              have ha := hqs_range a (List.mem_cons_self ..)
              exact Nat.mul_pos (by omega) (iha (fun x hx => hqs_range x (List.mem_cons_of_mem _ hx)))
          have := Nat.mul_pos hu_pos hpl_pos
          omega
      have hT2 : 2 ≤ T := by
        by_cases hT : 2 ≤ T
        · exact hT
        · have hqs_nil : qs = [] := by
            cases qs with
            | nil => rfl
            | cons a as => have := hqs_range a (List.mem_cons_self ..); omega
          subst hqs_nil
          simp [NumberTheory.ReflectivePrimitives.prodList, NumberTheory.ReflectivePrimitives.prodPredList] at hlen hbound
          have hrem0 : Stail.card = 0 := by
            have hrem_st : Stail.card ≤ rem := hs.rem_bound
            omega
          have hemp : Stail = ∅ := Finset.card_eq_zero.mp hrem0
          have htail : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
            rw [hemp]; simp [prodSigma, prodPow]
          exact absurd (qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos htail (by omega)) False.elim
      have hS2 : ∀ p ∈ Stail, 2 ≤ p := fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
      have hhead : ∀ p ∈ Stail, p < T → p ∈ qs := by
        intro p hp hpT
        have hgt := validState_tail_gt hs hp
        have hprime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        exact checkCompOutside_sound (T - lastP - 1) (lastP + 1) hcomp p (by omega) (by omega) hprime
      have hcard : Stail.card ≤ qs.length := by rw [hlen]; exact hs.rem_bound
      have h_eb := nat_euler_head_tail_bound Stail qs T hT2 hS2 hhead hqs_ge2 hcard
      have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
        qpn_tail_prod_euler
      have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
        Finset.prod_pos fun p hp => by have := hS2 p hp; omega
      have htail : prodSigma N Stail * prodPredList qs ≤ prodPow N Stail * prodList qs := by
        have h1 : prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1)) ≤
            prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by
          calc prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1))
              = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * prodPredList qs := by ring
            _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * prodPredList qs :=
                Nat.mul_le_mul_right _ h_eul
            _ = prodPow N Stail * ((∏ p ∈ Stail, p) * prodPredList qs) := by ring
            _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * prodList qs) :=
                Nat.mul_le_mul_left _ h_eb
            _ = prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by ring
        exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
      have hqDen_pos : 0 < prodPredList qs := prodPredList_pos (fun q hq => (hqs_ge2 q hq).1)
      exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hqDen_pos htail hbound
    | splitExp idx eNext wits cEq cGe =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : es[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ es := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N (updateEntry idx x.e true es) lastP rem :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_bound⟩
          exact ih cEq _ _ _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false es x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N (updateEntry idx eNext false es) lastP rem :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_bound⟩
          exact ih cGe _ _ _ hGe hs'
    | branchNext ps T cTail =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨hrem1, hu2⟩, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · have hne : Stail.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set pMin := Stail.min' hne
        have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
        have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
        have hpMin_gt : lastP < pMin := validState_tail_gt hs hpMin_in
        have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
        by_cases hpT : pMin < T
        · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
          have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
            checkCompOutside_sound (T - lastP - 1) (lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
          exact verifyBranchList_sound h_qpn ih ps es lastP T rem hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
        · have hs' : ValidState N es (T - 1) rem :=
            ⟨hs.entries_valid,
             fun x hx => by have := hs.entries_le_last x hx; omega,
             fun q hq => by
               rcases hs.all_covered q hq with hm | _
               · left; exact hm
               · by_cases hqm : q ∈ Tpref
                 · left; exact hqm
                 · right
                   have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                   omega,
             hs.rem_bound⟩
          exact ih cTail es (T - 1) rem htail hs'
    | lastPrimeRange lo hi wits =>
      unfold verifyCertWithCeiling at hcheck
      simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hu2⟩, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · obtain ⟨p6, hp6⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hdiff : Stail = {p6} := by
          have hc1 : Stail.card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨p6, hp6⟩
            have hrem_st : Stail.card ≤ rem := hs.rem_bound
            omega
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
          rw [hq] at hp6 ⊢
          have : p6 = q := Finset.mem_singleton.mp hp6
          subst this; rfl
        have hp6_mem : p6 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp6).1
        have hp6_not : p6 ∉ Tpref := (Finset.mem_sdiff.mp hp6).2
        have hp6_gt : lastP < p6 := validState_tail_gt hs hp6
        have hp6_prime := Nat.prime_of_mem_primeFactors hp6_mem
        by_cases hgt_hi : hi < p6
        · have hhi_pos : 0 < hi := by
            by_contra h0
            have hhi0 : hi = 0 := by omega
            rw [hhi0, mul_zero] at hhi_def
            have hu_pos : 0 < uNumOf es := by
              by_contra hu0
              have : uNumOf es = 0 := by omega
              have hhi' : prodSigma N Tpref * uDenOf es ≤ prodPow N Tpref * uNumOf es := hb.2.2.2.2
              rw [this, mul_zero] at hhi'
              have hS_pos : 0 < prodSigma N Tpref := by
                rw [← sigma_prodPow hsub]
                exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
              have := Nat.mul_pos hS_pos hb.2.1; omega
            omega
          have hbound : uNumOf es * p6 ≤ 2 * uDenOf es * (p6 - 1) := by
            have hp6_ge : hi + 1 ≤ p6 := by omega
            have hstep : p6 * hi ≤ (p6 - 1) * (hi + 1) := by
              zify [show 1 ≤ p6 by have := hp6_prime.two_le; omega]; nlinarith
            have h1 : uNumOf es * p6 * hi ≤ 2 * uDenOf es * (p6 - 1) * hi := by
              calc uNumOf es * p6 * hi
                  = uNumOf es * (p6 * hi) := by ring
                _ ≤ uNumOf es * ((p6 - 1) * (hi + 1)) := Nat.mul_le_mul_left _ hstep
                _ = (uNumOf es * (hi + 1)) * (p6 - 1) := by ring
                _ ≤ (2 * uDenOf es * hi) * (p6 - 1) := Nat.mul_le_mul_right _ hhi_def
                _ = 2 * uDenOf es * (p6 - 1) * hi := by ring
            exact Nat.le_of_mul_le_mul_right h1 hhi_pos
          have htail : prodSigma N Stail * (p6 - 1) ≤ prodPow N Stail * p6 := by
            rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
            exact le_of_lt (sigma_pp_lt_euler hp6_prime)
          exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2
            (by have := hp6_prime.two_le; omega) htail hbound
        · by_cases hhi_lt_lo : hi < lo
          · simp only [hhi_lt_lo, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hbody
            rcases hbody with hle_last | hab
            · omega
            · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp6_mem hp6_not (by omega) hab
          · simp only [hhi_lt_lo, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hbody
            obtain ⟨hlm, hrange⟩ := hbody
            by_cases hp6_lt_lo : p6 < lo
            · rcases hlm with hle_last | hab
              · omega
              · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp6_mem hp6_not (by omega) hab
            · exact checkP6Range_sound h_qpn hs.entries_valid hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
                hp6_mem hp6_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange
    | p5Sweep ln ld un ud lo hi depth exceptions =>
      unfold verifyCertWithCeiling at hcheck
      simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq,
        Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrem2, h7lo⟩, hld_pos⟩, hud_pos⟩, hln_le⟩, hun_ge⟩, hu2⟩, hlt_lo⟩, hlo_hi⟩, hlm⟩, hhi_def⟩, hdepth⟩, hsweep⟩ := hcheck
      set T4 := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ T4
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      have hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4 := by
        have h1 : ln * prodPow N T4 * lDenOf es ≤ ld * prodSigma N T4 * lDenOf es := by
          calc ln * prodPow N T4 * lDenOf es
              = (ln * lDenOf es) * prodPow N T4 := by ring
            _ ≤ (lNumOf es * ld) * prodPow N T4 := Nat.mul_le_mul_right _ hln_le
            _ = ld * (lNumOf es * prodPow N T4) := by ring
            _ ≤ ld * (lDenOf es * prodSigma N T4) := Nat.mul_le_mul_left _ hb.2.2.2.1
            _ = ld * prodSigma N T4 * lDenOf es := by ring
        exact Nat.le_of_mul_le_mul_right h1 hb.1
      have hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un := by
        have h1 : prodSigma N T4 * ud * uDenOf es ≤ prodPow N T4 * un * uDenOf es := by
          calc prodSigma N T4 * ud * uDenOf es
              = (prodSigma N T4 * uDenOf es) * ud := by ring
            _ ≤ (prodPow N T4 * uNumOf es) * ud := Nat.mul_le_mul_right _ hb.2.2.2.2
            _ = prodPow N T4 * (uNumOf es * ud) := by ring
            _ ≤ prodPow N T4 * (un * uDenOf es) := Nat.mul_le_mul_left _ hun_ge
            _ = prodPow N T4 * un * uDenOf es := by ring
        exact Nat.le_of_mul_le_mul_right h1 hb.2.1
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · have hne : Stail.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set p5 := Stail.min' hne
        have hp5_in : p5 ∈ Stail := Finset.min'_mem Stail hne
        have hp5_mem : p5 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp5_in).1
        have hp5_not : p5 ∉ T4 := (Finset.mem_sdiff.mp hp5_in).2
        have hp5_gt : lastP < p5 := validState_tail_gt hs hp5_in
        have hp5_min : ∀ q ∈ Stail, p5 ≤ q := fun q hq => Finset.min'_le Stail q hq
        have hp5_odd : p5 % 2 = 1 := qpn_prime_odd h_qpn hp5_mem
        by_cases hp5_lt_lo : p5 < lo
        · rcases hlm with hle_last | hab
          · omega
          · exact abundant_at_upper_bound h_qpn hsub hlo4 hpMin hp5_mem hp5_not (by omega) hab
        · by_cases hp5_gt_hi : hi < p5
          · have hhi_ge1 : 1 ≤ hi := by omega
            have hge_all : ∀ q ∈ Stail, hi + 1 ≤ q := fun q hq => by have := hp5_min q hq; omega
            have hcard2 : Stail.card ≤ 2 := le_trans hs.rem_bound hrem2
            have h_eb := nat_tail_bound_le2 Stail hi hhi_ge1 hcard2 hge_all
            have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
              qpn_tail_prod_euler
            have hS_pred_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
              Finset.prod_pos fun q hq => by have := hge_all q hq; omega
            have htail : prodSigma N Stail * (hi * hi) ≤ prodPow N Stail * ((hi + 1) * (hi + 1)) := by
              have h1 : prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1)) ≤
                  prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by
                calc prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1))
                    = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * (hi * hi) := by ring
                  _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * (hi * hi) := Nat.mul_le_mul_right _ h_eul
                  _ = prodPow N Stail * ((∏ p ∈ Stail, p) * (hi * hi)) := by ring
                  _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * ((hi + 1) * (hi + 1))) :=
                      Nat.mul_le_mul_left _ h_eb
                  _ = prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by ring
              exact Nat.le_of_mul_le_mul_right h1 hS_pred_pos
            have hbound : un * ((hi + 1) * (hi + 1)) ≤ 2 * ud * (hi * hi) := by
              have h1 : un * ((hi + 1) * (hi + 1)) = un * (hi + 1) * (hi + 1) := by ring
              have h2 : 2 * ud * (hi * hi) = 2 * ud * hi * hi := by ring
              omega
            exact qpn_deficient_contra h_qpn hsub hud_pos hhi4 (Nat.mul_pos (by omega) (by omega)) htail hbound
          · set base0 := 30 * (lo / 30)
            have hbase0_mod : base0 % 30 = 0 := by dsimp only [base0]; omega
            have hbase0_le : base0 ≤ p5 := by dsimp only [base0]; omega
            have hp5_ge7 : 7 ≤ p5 := by omega
            have hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1 := by
              have hdiff_eq : N.primeFactors \ insert p5 T4 = Stail.erase p5 := by
                ext q; simp [Stail, and_left_comm]
              rw [hdiff_eq, Finset.card_erase_of_mem hp5_in]
              have hrem_st : Stail.card ≤ rem := hs.rem_bound
              omega
            have hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q := by
              intro q hq
              rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hq
              have hq_in : q ∈ Stail := Finset.mem_sdiff.mpr ⟨hq.1, hq.2.2⟩
              have hle := hp5_min q hq_in
              omega
            have h1_le_N : 1 ≤ N := by have := h_qpn.1; omega
            have hdiv3 : hasPrime 3 es = true → 3 ∣ N := fun h3' =>
              Nat.dvd_of_mem_primeFactors (hasPrime_sound hs.entries_valid h3')
            split_ifs at hsweep with hbig1 hbig2 hbig3
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1000000000000000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1000000000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 2000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos h1_le_N p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
    | multilinearResolve lifts =>
      simp only [verifyCertWithCeiling] at hcheck
      cases hml : applyMultilinearLifts lifts es with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
    | eulerCeiling cn cd =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_mul_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨_, _⟩, hden_pos⟩, hbound⟩ := hcheck
      have hsub := validEntries_subset hs.entries_valid
      rw [eNumOf_eq_prod hs.entries_valid, eDenOf_eq_prod hs.entries_valid] at hbound
      exact eulerCeiling_contra h_qpn hsub hden_pos (h_ceil hden_pos) hbound
    | liftExp idx eNext wits c =>
      simp only [verifyCertWithCeiling] at hcheck
      cases hml : applyMultilinearLifts [(idx, eNext, wits)] es with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn [(idx, eNext, wits)] hml hs
        exact ih c es' lastP rem hcheck hs'

private lemma verifyBranchList_congr {f g : Cert → List Entry → Nat → Nat → Bool}
    (hfg : ∀ c es lp r, f c es lp r = g c es lp r)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert))
    (es : List Entry) (lastP T rem : Nat) :
    verifyBranchList f ps es lastP T rem = verifyBranchList g ps es lastP T rem := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, eInit, wits, child⟩
    simp only [verifyBranchList, hfg, ih]

private lemma sweepWheel_congr {f g : Cert → List Entry → Nat → Nat → Bool}
    (hfg : ∀ c es lp r, f c es lp r = g c es lp r)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi depth base : Nat) :
    sweepWheel f div3 ln ld un ud pMin es rem exceptions lo hi depth base =
    sweepWheel g div3 ln ld un ud pMin es rem exceptions lo hi depth base := by
  have hpw : ∀ x,
      checkP5Wheel f div3 ln ld un ud pMin es rem exceptions lo hi x =
      checkP5Wheel g div3 ln ld un ud pMin es rem exceptions lo hi x := by
    intro x
    unfold checkP5Wheel
    cases lookupBTree x exceptions with
    | none => rfl
    | some v =>
      rcases v with ⟨eInit, wits, child⟩
      simp only [hfg]
  unfold sweepWheel
  have hfn : checkP5Wheel f div3 ln ld un ud pMin es rem exceptions lo hi =
      checkP5Wheel g div3 ln ld un ud pMin es rem exceptions lo hi := funext hpw
  rw [hfn]

private lemma verifyCert_eq_verifyCertWithCeiling_zero :
    ∀ fuel c es lastP rem,
      verifyCert fuel c es lastP rem = verifyCertWithCeiling 0 0 fuel c es lastP rem := by
  intro fuel
  induction fuel with
  | zero => intro c es lastP rem; rfl
  | succ fuel ih =>
    intro c es lastP rem
    cases c with
    | abundant => rfl
    | deficient qs T => rfl
    | splitExp idx eNext wits cEq cGe =>
      simp only [verifyCert, verifyCertWithCeiling]
      cases es[idx]? with
      | none => rfl
      | some x => simp only [ih]
    | branchNext ps T cTail =>
      simp only [verifyCert, verifyCertWithCeiling]
      rw [verifyBranchList_congr ih, ih]
    | lastPrimeRange lo hi wits => rfl
    | p5Sweep ln ld un ud lo hi depth exceptions =>
      simp only [verifyCert, verifyCertWithCeiling]
      simp only [sweepWheel_congr ih]
    | multilinearResolve lifts => rfl
    | eulerCeiling cn cd =>
      simp [verifyCert, verifyCertWithCeiling]
    | liftExp idx eNext wits c =>
      simp only [verifyCert, verifyCertWithCeiling]
      cases applyMultilinearLifts [(idx, eNext, wits)] es with
      | none => rfl
      | some es' => exact ih c es' lastP rem

lemma verifyCert_sound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ fuel c es lastP rem,
      verifyCert fuel c es lastP rem = true →
      ValidState N es lastP rem → False := by
  intro fuel c es lastP rem hcheck hs
  rw [verifyCert_eq_verifyCertWithCeiling_zero] at hcheck
  exact verifyCertWithCeiling_sound h_qpn 0 0 (fun h => by omega) fuel c es lastP rem hcheck hs

/-- Generalized 3-divisible soundness entry point: any verified certificate starting at
    `[{ p := 3, e := 4, fixed := false }]` with `lastP = 3` and `rem = k - 1`
    refutes all 3-divisible quasiperfect numbers with `≤ k` distinct prime factors. -/
theorem qpn_div_3_omega_bound_of_cert_k {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [{ p := 3, e := 4, fixed := false }] 3 (k - 1) = true) :
    False := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h3_ge4 : 4 ≤ N.factorization 3 := by
    have h4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
    have h2 := qpn_factorization_ge_two h_qpn h3_mem
    omega
  have hs : ValidState N [{ p := 3, e := 4, fixed := false }] 3 (k - 1) := by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨h3_mem, h3_ge4, fun h => by cases h⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; exact le_rfl
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      by_cases hp3 : p = 3
      · left; simp [hp3]
      · right; have := hp_prime.two_le; omega
    · have hset : (([{ p := 3, e := 4, fixed := false }] : List Entry).map (·.p)).toFinset = {3} := by
        simp
      rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h3_mem]
      omega
  exact verifyCert_sound h_qpn fuel c _ 3 (k - 1) hcert hs

/-- Top-level soundness entry point: any verified certificate starting at
    `[{ p := 3, e := 4, fixed := false }]` with `lastP = 3` and `rem = 5`
    refutes all 3-divisible quasiperfect numbers with `≤ 6` distinct prime factors. -/
theorem qpn_div_3_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_le6 : N.primeFactors.card ≤ 6)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [{ p := 3, e := 4, fixed := false }] 3 5 = true) :
    False :=
  qpn_div_3_omega_bound_of_cert_k h_qpn h3 6 h_le6 fuel c hcert

/-- Top-level soundness entry point for quasiperfect numbers coprime to 3:
    any verified certificate starting at `[]` with `lastP = 3` and `rem = k`
    refutes all quasiperfect numbers with `gcd(N, 3) = 1` and `≤ k` distinct prime factors. -/
theorem qpn_coprime_3_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 3 = 1)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [] 3 k = true) :
    False := by
  have hs : ValidState N [] 3 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
        rw [h_cop] at h3gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCert_sound h_qpn fuel c [] 3 k hcert hs

/-- Top-level soundness entry point for quasiperfect numbers coprime to 3 with an
    explicit Euler-ceiling hypothesis `(N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ)`.
    Allows `Cert.eulerCeiling ceilNum ceilDen` leaves without importing `AbundancyBound.lean`. -/
theorem qpn_coprime_3_omega_bound_of_cert_with_ceiling {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 3 = 1)
    (ceilNum ceilDen : ℕ)
    (h_ceil : (N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ))
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCertWithCeiling ceilNum ceilDen fuel c [] 3 k = true) :
    False := by
  have hs : ValidState N [] 3 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
        rw [h_cop] at h3gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCertWithCeiling_sound h_qpn ceilNum ceilDen (fun _ => h_ceil) fuel c [] 3 k hcert hs

/-- Top-level soundness entry point for quasiperfect numbers coprime to 15:
    any verified certificate starting at `[]` with `lastP = 5` and `rem = k`
    refutes all quasiperfect numbers with `gcd(N, 15) = 1` and `≤ k` distinct prime factors. -/
theorem qpn_coprime_15_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 15 = 1)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [] 5 k = true) :
    False := by
  have hs : ValidState N [] 5 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 15 := Nat.dvd_gcd h3dvd (by decide)
        rw [h_cop] at h3gcd
        omega
      have hp_ne5 : p ≠ 5 := by
        rintro rfl
        have h5dvd : 5 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h5gcd : 5 ∣ N.gcd 15 := Nat.dvd_gcd h5dvd (by decide)
        rw [h_cop] at h5gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCert_sound h_qpn fuel c [] 5 k hcert hs

end UALBF.QPN.HagisCohen

