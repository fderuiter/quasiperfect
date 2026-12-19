import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.HagisCohen
import Quasiperfect.Kernel.HagisCohenCore
import Mathlib.Data.Nat.Totient

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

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


lemma prime_of_isPrimeCheck {q : ℕ} (h : isPrimeCheck q = true) : q.Prime :=
  NumberTheory.ReflectivePrimitives.isPrimeSmall_sound q h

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
    N.factorization p ≠ k :=
  UALBF.QPN.ReflectiveCertSoundness.checkExpWitness_sound h_qpn
    (fun h3 => Nat.dvd_of_mem_primeFactors (hasPrime_sound hv h3))
    (fun _ hq => hasPrime_sound hv hq) hp hk_even hcheck

lemma checkEvenRange_sound {N p : ℕ} {es : List Entry} {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) :
    ∀ steps start, 2 ∣ start → checkEvenRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k :=
  UALBF.QPN.ReflectiveCertSoundness.checkEvenRange_sound h_qpn
    (fun h3 => Nat.dvd_of_mem_primeFactors (hasPrime_sound hv h3))
    (fun _ hq => hasPrime_sound hv hq) hp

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


end UALBF.QPN.HagisCohen
