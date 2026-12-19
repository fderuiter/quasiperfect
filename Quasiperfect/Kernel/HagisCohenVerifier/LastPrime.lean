import Quasiperfect.Kernel.HagisCohenVerifier.Primitives

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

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
  | oddSpecial =>
    simp [checkP6Wit] at hcheck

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


end UALBF.QPN.HagisCohen
