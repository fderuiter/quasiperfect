import Quasiperfect.Kernel.Div3Omega8Verifier.Primitives
import Quasiperfect.Kernel.HagisCohenVerifier.Sweep
import Quasiperfect.Kernel.ReflectiveCertSoundness.EulerCeiling

namespace UALBF.QPN.Div3Omega8

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.TouchardQPN
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.HagisCohen
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.AbundancyBound
open UALBF.QPN.SieveSoundness

/-! ### Part 5: Abundancy, Euler Tail, and Last-Prime Range Helpers -/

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

lemma nat_uniform_tail_bound (S : Finset ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hS : ∀ p ∈ S, m + 1 ≤ p) :
    (∏ p ∈ S, p) * m ^ S.card ≤ (∏ p ∈ S, (p - 1)) * (m + 1) ^ S.card := by
  have h_prod : ∏ p ∈ S, (p * m) ≤ ∏ p ∈ S, ((p - 1) * (m + 1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hge := hS p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  simpa [Finset.prod_mul_distrib, Finset.prod_const] using h_prod

lemma eNumOf_eDenOf_eq {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    eNumOf es = ∏ p ∈ (es.map (·.p)).toFinset, p ∧
    eDenOf es = ∏ p ∈ (es.map (·.p)).toFinset, (p - 1) := by
  induction es with
  | nil => simp [ReflectiveCertCore.eNumOf, ReflectiveCertCore.eDenOf]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not : a.p ∉ (as.map (·.p)).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map (·.p)).toFinset = insert a.p (as.map (·.p)).toFinset := by
      simp [List.toFinset_cons]
    obtain ⟨ihN, ihD⟩ := ih has
    constructor
    · rw [hset, Finset.prod_insert ha_not, ← ihN]; rfl
    · rw [hset, Finset.prod_insert ha_not, ← ihD]; rfl

lemma hasEntryGe_sound {N p eMin : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (h : hasEntryGe p eMin es = true) :
    p ∈ N.primeFactors ∧ p ∈ (es.map (·.p)).toFinset ∧ eMin ≤ N.factorization p := by
  induction es with
  | nil => simp [hasEntryGe] at h
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    unfold hasEntryGe at h
    simp only [cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    split_ifs at h with hc
    · rcases hc with ⟨rfl, hle⟩
      exact ⟨ha.1, by simp [List.toFinset_cons], le_trans hle ha.2.1⟩
    · obtain ⟨h1, h2, h3⟩ := ih has h
      exact ⟨h1, by simp [List.toFinset_cons, h2], h3⟩

/-- Tightened `3 ∣ N` Euler ceiling refutation backed by `ReflectiveCertSoundness.isEulerCeilingExceeded_sound`. -/
lemma isEulerCeilingExceeded_contra {N : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hT : T ⊆ N.primeFactors)
    (hcheck : isEulerCeilingExceeded (∏ p ∈ T, p) (∏ p ∈ T, (p - 1)) = true) :
    False := by
  have hN_gt1 : N > 1 := qpn_gt_one h_qpn
  have hden_pos : 0 < ∏ p ∈ T, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors (hT hp)).two_le; omega
  have hpref := prefix_euler_prod_le_totient_ratio hN_gt1 hT
  have hcast : ((∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) =
      ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (hT hp)).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [← hcast] at hpref
  exact UALBF.QPN.ReflectiveCertSoundness.isEulerCeilingExceeded_sound (has3 := true)
    h_qpn h3 hden_pos hpref hcheck

private lemma sigma_pp_eq_six {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 6) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

lemma checkHiLoop_sound {N l5n l5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hpMin : pMin ≤ N)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q) :
    ∀ steps hi,
      (∀ q ∈ N.primeFactors \ T5, q ≤ hi) →
      checkHiLoop l5n l5d pMin x hi steps = true →
      N.primeFactors \ T5 = ∅ :=
  UALBF.QPN.ReflectiveCertSoundness.checkHiLoop_sound h_qpn hT5 hlo5 hpMin hgt

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard : (N.primeFactors \ T5).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkRangeLU_sound
    h_qpn hT5 hlo5 hhi5 hu5d_pos hpMin hcard hgt hcheck

lemma isSmallCompWheel_sound {n : ℕ} (h : isSmallCompWheel n = true) : ¬ n.Prime := by
  unfold isSmallCompWheel at h
  simp only [cond_eq_ite, nat_mod_eq, Nat.ble_eq, Nat.beq_eq] at h
  by_cases h23 : n ≤ 23
  · simp [h23] at h
  · simp only [h23, ↓reduceIte] at h
    intro hp
    split_ifs at h with h7 h11 h13 h17 h19
    · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h11) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h13) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 17 (Nat.dvd_of_mod_eq_zero h17) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 19 (Nat.dvd_of_mod_eq_zero h19) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 23 (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) with h' | h' <;> omega

lemma checkTwoPrimeFast_sound {useEuler : Bool} {N ln ld un ud pMin x : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ T4)
    (hcard : (N.primeFactors \ insert x T4).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ insert x T4, x < q)
    (hcheck : checkTwoPrimeFast useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin x = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
  have hx_even := qpn_factorization_even h_qpn x
  have hT5 : insert x T4 ⊆ N.primeFactors := Finset.insert_subset_iff.mpr ⟨hx_mem, hT4⟩
  have hP5 : prodPow N (insert x T4) = x ^ (N.factorization x) * prodPow N T4 := by
    rw [prodPow, Finset.prod_insert hx_not]; rfl
  have hS5 : prodSigma N (insert x T4) = sigma (x ^ (N.factorization x)) * prodSigma N T4 := by
    rw [prodSigma, Finset.prod_insert hx_not]; rfl
  have hhi_eul : prodSigma N (insert x T4) * (ud * (x - 1)) ≤
      prodPow N (insert x T4) * (un * x) := by
    rw [hP5, hS5]
    have heul := le_of_lt (sigma_pp_lt_euler (e := N.factorization x) hx_prime)
    calc sigma (x ^ (N.factorization x)) * prodSigma N T4 * (ud * (x - 1))
        = (sigma (x ^ (N.factorization x)) * (x - 1)) * (prodSigma N T4 * ud) := by ring
      _ ≤ (x ^ (N.factorization x) * x) * (prodPow N T4 * un) := Nat.mul_le_mul heul hhi4
      _ = x ^ (N.factorization x) * prodPow N T4 * (un * x) := by ring
  have hudx_pos : 0 < ud * (x - 1) := Nat.mul_pos hud_pos (by have := hx_prime.two_le; omega)
  have hsc : isSmallCompWheel x = false := by
    cases h : isSmallCompWheel x
    · rfl
    · exact absurd hx_prime (isSmallCompWheel_sound h)
  have hc : isComposite x = false := by
    cases h : isComposite x
    · rfl
    · exact absurd hx_prime (not_prime_of_isComposite h)
  have heul_false : isEulerCeilingExceeded ((∏ p ∈ T4, p) * x) ((∏ p ∈ T4, (p - 1)) * (x - 1)) = false := by
    cases h : isEulerCeilingExceeded ((∏ p ∈ T4, p) * x) ((∏ p ∈ T4, (p - 1)) * (x - 1))
    · rfl
    · exfalso
      have hN_ins : ∏ p ∈ insert x T4, p = (∏ p ∈ T4, p) * x := by
        rw [Finset.prod_insert hx_not, mul_comm]
      have hD_ins : ∏ p ∈ insert x T4, (p - 1) = (∏ p ∈ T4, (p - 1)) * (x - 1) := by
        rw [Finset.prod_insert hx_not, mul_comm]
      rw [← hN_ins, ← hD_ins] at h
      exact isEulerCeilingExceeded_contra h_qpn h3 hT5 h
  have hmono2 : (x * x + x + 1) * x ^ (N.factorization x) ≤
      (x * x) * sigma (x ^ (N.factorization x)) := by
    have h := sigma_pp_mono hx_prime hx_ge2
    rw [sigma_pp_eq_two hx_prime, sq] at h; exact h
  have hlo2 : (ln * (x * x + x + 1)) * prodPow N (insert x T4) ≤
      (ld * (x * x)) * prodSigma N (insert x T4) := by
    rw [hP5, hS5]
    calc ln * (x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
        = ((x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
      _ ≤ ((x * x) * sigma (x ^ (N.factorization x))) * (ld * prodSigma N T4) :=
          Nat.mul_le_mul hmono2 hlo4
      _ = ld * (x * x) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
  unfold checkTwoPrimeFast at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq,
    hsc, hc, heul_false, ite_self, Bool.false_eq_true, ↓reduceIte] at hcheck
  split_ifs at hcheck with hfast hm5 hrl6 hm31 hrl4 h2
  · exact checkRangeLU_sound h_qpn hT5 hlo2 hhi_eul hudx_pos hpMin hcard hgt hfast
  · have hm5' : x % 8 = 5 := by simpa [Nat.beq_eq] using hm5
    have hge6 : 6 ≤ N.factorization x := val_ge_6_of_mod8_5 h_qpn hx_mem hm5'
    have hmono6 : (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x) * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h := sigma_pp_mono hx_prime hge6
      rw [sigma_pp_eq_six hx_prime] at h
      have h1 : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
          x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 6 = x * x * (x * x) * (x * x) := by ring
      rw [h1, h2] at h; exact h
    have hlo6 : (ln * (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
        (ld * (x * x * (x * x) * (x * x))) * prodSigma N (insert x T4) := by
      rw [hP5, hS5]
      calc ln * (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
              x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
          = ((x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
              x * x * x + x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
        _ ≤ ((x * x * (x * x) * (x * x)) * sigma (x ^ (N.factorization x))) *
              (ld * prodSigma N T4) := Nat.mul_le_mul hmono6 hlo4
        _ = ld * (x * x * (x * x) * (x * x)) *
              (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
    exact checkRangeLU_sound h_qpn hT5 hlo6 hhi_eul hudx_pos hpMin hcard hgt hrl6
  · have hm31' : x % 8 = 3 ∨ x % 3 = 1 := by
      simpa [Bool.or_eq_true, Nat.beq_eq] using hm31
    have hge4 : 4 ≤ N.factorization x :=
      qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (by rcases hm31' with h | h <;> tauto)
    have hmono4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at h
      have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 4 = x * x * (x * x) := by ring
      rw [h1, h2] at h; exact h
    have hlo4' : (ln * (x * x * (x * x) + x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
        (ld * (x * x * (x * x))) * prodSigma N (insert x T4) := by
      rw [hP5, hS5]
      calc ln * (x * x * (x * x) + x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
          = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
            (ln * prodPow N T4) := by ring
        _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
            (ld * prodSigma N T4) := Nat.mul_le_mul hmono4 hlo4
        _ = ld * (x * x * (x * x)) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
    exact checkRangeLU_sound h_qpn hT5 hlo4' hhi_eul hudx_pos hpMin hcard hgt hrl4
  · by_cases hv2 : N.factorization x = 2
    · have hhi2 : prodSigma N (insert x T4) * (ud * (x * x)) ≤
          prodPow N (insert x T4) * (un * (x * x + x + 1)) := by
        rw [hP5, hS5, hv2, sigma_pp_eq_two hx_prime, sq]
        calc (x * x + x + 1) * prodSigma N T4 * (ud * (x * x))
            = (x * x + x + 1) * (x * x) * (prodSigma N T4 * ud) := by ring
          _ ≤ (x * x + x + 1) * (x * x) * (prodPow N T4 * un) := Nat.mul_le_mul_left _ hhi4
          _ = x * x * prodPow N T4 * (un * (x * x + x + 1)) := by ring
      exact checkRangeLU_sound h_qpn hT5 hlo2 hhi2
        (Nat.mul_pos hud_pos (Nat.mul_pos hx_prime.pos hx_prime.pos)) hpMin hcard hgt h2
    · have hge4 : 4 ≤ N.factorization x := by obtain ⟨k, hk⟩ := hx_even; omega
      have hmono4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
          (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
        have h := sigma_pp_mono hx_prime hge4
        rw [sigma_pp_eq_four hx_prime] at h
        have h1' : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
        have h2' : x ^ 4 = x * x * (x * x) := by ring
        rw [h1', h2'] at h; exact h
      have hlo4' : (ln * (x * x * (x * x) + x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
          (ld * (x * x * (x * x))) * prodSigma N (insert x T4) := by
        rw [hP5, hS5]
        calc ln * (x * x * (x * x) + x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
            = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
              (ln * prodPow N T4) := by ring
          _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
              (ld * prodSigma N T4) := Nat.mul_le_mul hmono4 hlo4
          _ = ld * (x * x * (x * x)) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
      exact checkRangeLU_sound h_qpn hT5 hlo4' hhi_eul hudx_pos hpMin hcard hgt hcheck

lemma nat_tail_bound_le2 (S : Finset ℕ) (hi : ℕ) (hhi : 1 ≤ hi)
    (hcard : S.card ≤ 2) (hge : ∀ p ∈ S, hi + 1 ≤ p) :
    (∏ p ∈ S, p) * (hi * hi) ≤ (∏ p ∈ S, (p - 1)) * ((hi + 1) * (hi + 1)) :=
  UALBF.QPN.ReflectiveCertSoundness.nat_tail_bound_le2 S hi hhi hcard hge

lemma checkTwoPrimeWheel_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hcheck : checkTwoPrimeWheel useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1))
      ln ld un ud pMin exceptions lo hi p5 = true) :
    memBTree p5 exceptions = true := by
  unfold checkTwoPrimeWheel at hcheck
  simp only [cond_eq_ite] at hcheck
  have hblt1 : Nat.blt p5 lo = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  have hblt2 : Nat.blt hi p5 = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  simp only [hblt1, hblt2, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hfast : checkTwoPrimeFast useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin p5 = true
  · exact absurd (checkTwoPrimeFast_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin
      hp5_mem hp5_not hcard_rem hgt_rem hfast) id
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact hcheck

lemma checkWheelBlock_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi base : ℕ) (hbase_mod : base % 30 = 0)
    (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hbase_le : base ≤ p5) (hp5_lt : p5 < base + 30)
    (hcheck : checkWheelBlock useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1))
      ln ld un ud pMin exceptions lo hi base = true) :
    memBTree p5 exceptions = true := by
  have hp5_ok := UALBF.QPN.ReflectiveCertSoundness.checkWheelBlock_sound
    (Nat.prime_of_mem_primeFactors hp5_mem) hp5_ge7 hbase_mod hbase_le hp5_lt hcheck
  exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions
    p5 hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi hp5_ok

lemma sweepWheel_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi) :
    ∀ d base,
      sweepWheel useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin exceptions lo hi d base = true →
      base % 30 = 0 → base ≤ p5 → p5 < base + 30 * Nat.shiftLeft 1 d →
      memBTree p5 exceptions = true := by
  intro d base hcheck hbase_mod hbase_le hp5_lt_end
  have hp5_ok := UALBF.QPN.ReflectiveCertSoundness.sweepWheel_sound
    (Nat.prime_of_mem_primeFactors hp5_mem) hp5_ge7 hp5_le_hi d base hcheck hbase_mod hbase_le hp5_lt_end
  exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions
    p5 hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi hp5_ok

lemma checkTwoPrimeSweepHeader_sound {α : Type} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    {st : PartitionState} (hs : ValidState N st)
    {ln ld un ud lo hi depth : ℕ} {exceptions : BTree α}
    (hcheck : checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions = true) :
    ∃ p5 ∈ N.primeFactors,
      st.lastP < p5 ∧
      (∀ q ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset, p5 ≤ q) ∧
      memBTree p5 exceptions = true := by
  unfold checkTwoPrimeSweepHeader at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrem2, h7lo⟩, hld_pos⟩, hud_pos⟩, hln_le⟩, hun_ge⟩, _hu2⟩, hlt_lo⟩, hlo_hi⟩, hlm⟩, hhi_def⟩, hdepth⟩, hsweep⟩ := hcheck
  set T4 := (st.entries.map (·.p)).toFinset
  set Stail := N.primeFactors \ T4
  have hsub := validEntries_subset hs.entries_valid
  have hb := validEntries_bounds hs.entries_valid
  have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
  obtain ⟨heN, heD⟩ := eNumOf_eDenOf_eq hs.entries_valid
  rw [heN, heD] at hsweep
  have hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4 := by
    have h1 : ln * prodPow N T4 * lDenOf st.entries ≤ ld * prodSigma N T4 * lDenOf st.entries := by
      calc ln * prodPow N T4 * lDenOf st.entries
          = (ln * lDenOf st.entries) * prodPow N T4 := by ring
        _ ≤ (lNumOf st.entries * ld) * prodPow N T4 := Nat.mul_le_mul_right _ hln_le
        _ = ld * (lNumOf st.entries * prodPow N T4) := by ring
        _ ≤ ld * (lDenOf st.entries * prodSigma N T4) := Nat.mul_le_mul_left _ hb.2.2.2.1
        _ = ld * prodSigma N T4 * lDenOf st.entries := by ring
    exact Nat.le_of_mul_le_mul_right h1 hb.1
  have hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un := by
    have h1 : prodSigma N T4 * ud * uDenOf st.entries ≤ prodPow N T4 * un * uDenOf st.entries := by
      calc prodSigma N T4 * ud * uDenOf st.entries
          = (prodSigma N T4 * uDenOf st.entries) * ud := by ring
        _ ≤ (prodPow N T4 * uNumOf st.entries) * ud := Nat.mul_le_mul_right _ hb.2.2.2.2
        _ = prodPow N T4 * (uNumOf st.entries * ud) := by ring
        _ ≤ prodPow N T4 * (un * uDenOf st.entries) := Nat.mul_le_mul_left _ hun_ge
        _ = prodPow N T4 * un * uDenOf st.entries := by ring
    exact Nat.le_of_mul_le_mul_right h1 hb.2.1
  have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq, hrem2]; omega)
  set p5 := Stail.min' hne
  have hp5_in : p5 ∈ Stail := Finset.min'_mem Stail hne
  have hp5_mem : p5 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp5_in).1
  have hp5_not : p5 ∉ T4 := (Finset.mem_sdiff.mp hp5_in).2
  have hp5_gt : st.lastP < p5 := validState_tail_gt hs hp5_in
  have hp5_min : ∀ q ∈ Stail, p5 ≤ q := fun q hq => Finset.min'_le Stail q hq
  by_cases hp5_lt_lo : p5 < lo
  · exfalso
    rcases hlm with hle_last | hab
    · omega
    · exact abundant_at_upper_bound h_qpn hsub hlo4 hpMin hp5_mem hp5_not (by omega) hab
  · by_cases hp5_gt_hi : hi < p5
    · exfalso
      have hhi_ge1 : 1 ≤ hi := by omega
      have hge_all : ∀ q ∈ Stail, hi + 1 ≤ q := fun q hq => by have := hp5_min q hq; omega
      have hcard2 : Stail.card ≤ 2 := by rw [hs.rem_eq, hrem2]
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
    · refine ⟨p5, hp5_mem, hp5_gt, hp5_min, ?_⟩
      set base0 := 30 * (lo / 30)
      have hbase0_mod : base0 % 30 = 0 := by dsimp only [base0]; omega
      have hbase0_le : base0 ≤ p5 := by dsimp only [base0]; omega
      have hp5_ge7 : 7 ≤ p5 := by omega
      have hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1 := by
        have hdiff_eq : N.primeFactors \ insert p5 T4 = Stail.erase p5 := by
          ext q; simp [Stail, and_left_comm]
        rw [hdiff_eq, Finset.card_erase_of_mem hp5_in, hs.rem_eq, hrem2]
      have hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q := by
        intro q hq
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hq
        have hq_in : q ∈ Stail := Finset.mem_sdiff.mpr ⟨hq.1, hq.2.2⟩
        have hle := hp5_min q hq_in
        omega
      have h1_le_N : 1 ≤ N := by have := h_qpn.1; omega
      split_ifs at hsweep with hbig1 hbig2 hbig3
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos h1_le_N exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)


end UALBF.QPN.Div3Omega8
