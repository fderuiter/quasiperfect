import Quasiperfect.Kernel.Div3Omega8Verifier.Sweep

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
    rw [sigma_pp_eq_geom hx_prime, Finset.sum_range_succ']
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

lemma abundant_at_upper_bound {N lNum lDen pMin p hi : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N)
    (hp_mem : p ∈ N.primeFactors) (hp_not : p ∉ T)
    (hp_le : p ≤ hi)
    (hab : isAbundantNat (lNum * (hi * hi + hi + 1)) (lDen * (hi * hi)) pMin = true) :
    False := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have hT' : insert p T ⊆ N.primeFactors := Finset.insert_subset hp_mem hT
  have hP' : prodPow N (insert p T) = p ^ (N.factorization p) * prodPow N T := by
    rw [prodPow, Finset.prod_insert hp_not]; rfl
  have hS' : prodSigma N (insert p T) = sigma (p ^ (N.factorization p)) * prodSigma N T := by
    rw [prodSigma, Finset.prod_insert hp_not]; rfl
  have hsig_p : (p * p + p + 1) * p ^ (N.factorization p) ≤
      (p * p) * sigma (p ^ (N.factorization p)) := by
    have h1 := sigma_pp_mono hp_prime hp_ge2
    rw [sigma_pp_eq_two hp_prime] at h1
    simpa [pow_two] using h1
  have hdec := quad_ratio_decreasing hp_le
  have hhi_p : (hi * hi + hi + 1) * p ^ (N.factorization p) ≤
      (hi * hi) * sigma (p ^ (N.factorization p)) := by
    have hp2_pos : 0 < p * p := Nat.mul_pos hp_prime.pos hp_prime.pos
    have h1 : (hi * hi + hi + 1) * p ^ (N.factorization p) * (p * p) ≤
        (hi * hi) * sigma (p ^ (N.factorization p)) * (p * p) := by
      calc (hi * hi + hi + 1) * p ^ (N.factorization p) * (p * p)
          = ((hi * hi + hi + 1) * (p * p)) * p ^ (N.factorization p) := by ring
        _ ≤ ((p * p + p + 1) * (hi * hi)) * p ^ (N.factorization p) := Nat.mul_le_mul_right _ hdec
        _ = (hi * hi) * ((p * p + p + 1) * p ^ (N.factorization p)) := by ring
        _ ≤ (hi * hi) * ((p * p) * sigma (p ^ (N.factorization p))) := Nat.mul_le_mul_left _ hsig_p
        _ = (hi * hi) * sigma (p ^ (N.factorization p)) * (p * p) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hp2_pos
  have hlo' : (lNum * (hi * hi + hi + 1)) * prodPow N (insert p T) ≤
      (lDen * (hi * hi)) * prodSigma N (insert p T) := by
    rw [hP', hS']
    calc (lNum * (hi * hi + hi + 1)) * (p ^ (N.factorization p) * prodPow N T)
        = (lNum * prodPow N T) * ((hi * hi + hi + 1) * p ^ (N.factorization p)) := by ring
      _ ≤ (lDen * prodSigma N T) * ((hi * hi) * sigma (p ^ (N.factorization p))) :=
          Nat.mul_le_mul hlo hhi_p
      _ = (lDen * (hi * hi)) * (sigma (p ^ (N.factorization p)) * prodSigma N T) := by ring
  obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
  exact qpn_abundant_contra h_qpn hT' hlo' hpMin hgt hgap

private lemma allFixed_prodPow_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodPow N (es.map (·.p)).toFinset = lDenOf es := by
  induction es with
  | nil => simp [prodPow, ReflectiveCertCore.lDenOf]
  | cons a as ih =>
    simp only [ReflectiveCertCore.allFixed, Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
    have ha_not : a.p ∉ (as.map (·.p)).toFinset := by simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map (·.p)).toFinset = insert a.p (as.map (·.p)).toFinset := by
      simp [List.toFinset_cons]
    rw [hset, prodPow, Finset.prod_insert ha_not]
    change a.p ^ (N.factorization a.p) * prodPow N (as.map (·.p)).toFinset = a.p ^ a.e * lDenOf as
    rw [(hv.2 a (List.mem_cons_self ..)).2.2 hfix.1, ih has hfix.2]

private lemma allFixed_prodSigma_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map (·.p)).toFinset = lNumOf es := by
  induction es with
  | nil => simp [prodSigma, ReflectiveCertCore.lNumOf]
  | cons a as ih =>
    simp only [ReflectiveCertCore.allFixed, Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
    have ha_not : a.p ∉ (as.map (·.p)).toFinset := by simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map (·.p)).toFinset = insert a.p (as.map (·.p)).toFinset := by
      simp [List.toFinset_cons]
    rw [hset, prodSigma, Finset.prod_insert ha_not]
    change sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map (·.p)).toFinset =
      sigmaPP a.p a.e * lNumOf as
    rw [(hv.2 a (List.mem_cons_self ..)).2.2 hfix.1,
      sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors (hv.2 a (List.mem_cons_self ..)).1),
      ih has hfix.2]

lemma checkP7Wit_sound {N lNum lDen uNum uDen pMin x : ℕ} {es : List Entry} {w : P7Witness}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map (·.p)).toFinset ≤
      lDen * prodSigma N (es.map (·.p)).toFinset)
    (hhi : prodSigma N (es.map (·.p)).toFinset * uDen ≤
      prodPow N (es.map (·.p)).toFinset * uNum)
    (huDen : 0 < uDen) (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ (es.map (·.p)).toFinset)
    (hdiff : N.primeFactors \ (es.map (·.p)).toFinset = {x})
    (hcheck : checkP7Wit es lNum lDen uNum uDen pMin x w = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hsub := validEntries_subset hv
  have hT' : insert x (es.map (·.p)).toFinset ⊆ N.primeFactors := Finset.insert_subset hx_mem hsub
  have hP' : prodPow N (insert x (es.map (·.p)).toFinset) =
      x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset := by
    rw [prodPow, Finset.prod_insert hx_not]; rfl
  have hS' : prodSigma N (insert x (es.map (·.p)).toFinset) =
      sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset := by
    rw [prodSigma, Finset.prod_insert hx_not]; rfl
  have hab_of_ge4 : 4 ≤ N.factorization x →
      isAbundantNat
        (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1))
        (lDen * (x * x * (x * x))) pMin = true → False := by
    intro hge4 hab
    have hsig4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h1 := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at h1
      have ha : x * x * (x * x) + x * x * x + x * x + x + 1 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by ring
      have hb : x * x * (x * x) = x ^ 4 := by ring
      rw [ha, hb]; exact h1
    have hlo' : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
          prodPow N (insert x (es.map (·.p)).toFinset) ≤
        (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map (·.p)).toFinset) := by
      rw [hP', hS']
      calc (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
            (x ^ (N.factorization x) * prodPow N (es.map (·.p)).toFinset)
          = (lNum * prodPow N (es.map (·.p)).toFinset) *
            ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) := by ring
        _ ≤ (lDen * prodSigma N (es.map (·.p)).toFinset) *
            ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) := Nat.mul_le_mul hlo hsig4
        _ = (lDen * (x * x * (x * x))) *
            (sigma (x ^ (N.factorization x)) * prodSigma N (es.map (·.p)).toFinset) := by ring
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT' hlo' hpMin hgt hgap
  cases w with
  | comp d =>
    unfold checkP7Wit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
    obtain ⟨⟨hd1, hdx⟩, hmod⟩ := hcheck
    rcases hx_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
  | minExp =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨hcond, hab⟩ := hcheck
    have hge4 : 4 ≤ N.factorization x :=
      qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (by rcases hcond with (h | h) | h <;> tauto)
    exact hab_of_ge4 hge4 hab
  | split2 =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hdef2, hab4⟩ := hcheck
    have hge2 := qpn_factorization_ge_two h_qpn hx_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    by_cases heq2 : N.factorization x = 2
    · have htail : prodSigma N (N.primeFactors \ (es.map (·.p)).toFinset) * (x * x) ≤
          prodPow N (N.primeFactors \ (es.map (·.p)).toFinset) * (x * x + x + 1) := by
        rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton, heq2,
          sigma_pp_eq_two hx_prime, pow_two]
        linarith
      exact qpn_deficient_contra h_qpn hsub huDen hhi (Nat.mul_pos hx_prime.pos hx_prime.pos) htail hdef2
    · exact hab_of_ge4 (by omega) hab4
  | modM =>
    unfold checkP7Wit at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false_iff] at hcheck
    obtain ⟨⟨hfix, hx1⟩, hne1⟩ := hcheck
    have hmod_eq := sigmaModList_sound hv hfix (x := x)
    have hmod_one := qpn_sigma_prefix_mod_last h_qpn hsub hx_mem hdiff hx1
    rw [hmod_eq] at hmod_one
    exact hne1 hmod_one
  | disc s =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hfix, hS_lt⟩, hS_ge1⟩, hs_lt⟩, hd_lt⟩, hab4⟩ := hcheck
    have hge2 := qpn_factorization_ge_two h_qpn hx_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    by_cases heq2 : N.factorization x = 2
    · have hM_eq : prodPow N (es.map (·.p)).toFinset = lDenOf es := allFixed_prodPow_eq hv hfix
      have hS_eq : prodSigma N (es.map (·.p)).toFinset = lNumOf es := allFixed_prodSigma_eq hv hfix
      have hN_eq : N = lDenOf es * (x * x) := by
        have hsp := prodPow_split h_qpn.1.ne' hsub
        rw [hM_eq, hdiff, prodPow, Finset.prod_singleton, heq2, pow_two] at hsp
        exact hsp
      have hsig_eq : sigma N = lNumOf es * (x * x + x + 1) := by
        have hsp := sigma_split h_qpn.1.ne' hsub
        rw [hS_eq, hdiff, prodSigma, Finset.prod_singleton, heq2, sigma_pp_eq_two hx_prime] at hsp
        exact hsp
      have hqpn_eq : lNumOf es * (x * x + x + 1) = 2 * (lDenOf es * (x * x)) + 1 := by
        rw [← hsig_eq, ← hN_eq, h_qpn.2]
      set M := lDenOf es
      set S := lNumOf es
      set A := 2 * M - S
      set D := S * S + 4 * (A * (S - 1))
      have hsq : (2 * A * x - S) ^ 2 = D := by
        have hA_eq : (A : ℤ) = 2 * (M : ℤ) - (S : ℤ) := by
          dsimp only [A]; omega
        have hS1_eq : ((S - 1 : ℕ) : ℤ) = (S : ℤ) - 1 := by omega
        have hqpn_z : (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1) =
            2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 := by exact_mod_cast hqpn_eq
        have hquad_z : (A : ℤ) * ((x : ℤ) * (x : ℤ)) = (S : ℤ) * (x : ℤ) + ((S : ℤ) - 1) := by
          linear_combination ((x : ℤ) * (x : ℤ)) * hA_eq - hqpn_z
        have hD_z : (D : ℤ) = (S : ℤ) * (S : ℤ) + 4 * ((A : ℤ) * ((S : ℤ) - 1)) := by
          dsimp only [D]
          push_cast [hS1_eq]
          rfl
        have hge_S : S ≤ 2 * A * x := by
          have hx1 : (1 : ℤ) ≤ (x : ℤ) := by
            have := hx_prime.two_le; exact_mod_cast (show 1 ≤ x by omega)
          have hA1 : (1 : ℤ) ≤ (A : ℤ) := by
            have : 1 ≤ A := by dsimp only [A]; omega
            exact_mod_cast this
          have hS1 : (1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS_ge1
          have hge_z : (S : ℤ) ≤ 2 * (A : ℤ) * (x : ℤ) := by
            nlinarith only [hquad_z, hx1, hA1, hS1]
          exact_mod_cast hge_z
        have h_z : ((2 * A * x - S : ℕ) : ℤ) ^ 2 = (D : ℤ) := by
          have hsub_z : ((2 * A * x - S : ℕ) : ℤ) = 2 * (A : ℤ) * (x : ℤ) - (S : ℤ) := by
            rw [Nat.cast_sub hge_S]
            push_cast
            ring
          rw [hsub_z, hD_z]
          linear_combination 4 * (A : ℤ) * hquad_z
        exact_mod_cast h_z
      set t := 2 * A * x - S
      have ht_sq : t * t = D := by simpa [sq] using hsq
      have ht_gt : s < t := by nlinarith only [ht_sq, hs_lt]
      have ht_lt : t < s + 1 := by nlinarith only [ht_sq, hd_lt]
      omega
    · exact hab_of_ge4 (by omega) hab4
  | oddSpecial =>
    unfold checkP7Wit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨hfix4, hx4⟩, heven⟩ := hcheck
    have hcount := specialFactorCount_sound hv hfix4
    have h_union : N.primeFactors = insert x (es.map (·.p)).toFinset := by
      ext q
      constructor
      · intro hq
        by_cases hm : q ∈ (es.map (·.p)).toFinset
        · exact Finset.mem_insert_of_mem hm
        · have hqin : q ∈ N.primeFactors \ (es.map (·.p)).toFinset := Finset.mem_sdiff.mpr ⟨hq, hm⟩
          rw [hdiff, Finset.mem_singleton] at hqin
          rw [hqin]
          exact Finset.mem_insert_self x _
      · intro hq
        rcases Finset.mem_insert.mp hq with rfl | hm
        · exact hx_mem
        · exact hsub hm
    have hspec_eq : specialFactors N =
        (es.map (·.p)).toFinset.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) := by
      unfold specialFactors
      rw [h_union, Finset.filter_insert]
      have hx_not1 : ¬ (x % 4 = 1 ∧ N.factorization x % 4 = 2) := by omega
      simp [hx_not1]
    have hodd := qpn_odd_special_factors h_qpn
    rw [hspec_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega

lemma checkP7Range_sound {N lNum lDen uNum uDen pMin p7 : ℕ} {es : List Entry}
    {wits : List (Nat × P7Witness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map (·.p)).toFinset ≤
      lDen * prodSigma N (es.map (·.p)).toFinset)
    (hhi : prodSigma N (es.map (·.p)).toFinset * uDen ≤
      prodPow N (es.map (·.p)).toFinset * uNum)
    (huDen : 0 < uDen) (hpMin : pMin ≤ N)
    (hp7_mem : p7 ∈ N.primeFactors) (hp7_not : p7 ∉ (es.map (·.p)).toFinset)
    (hdiff : N.primeFactors \ (es.map (·.p)).toFinset = {p7}) :
    ∀ steps start, start ≤ p7 → p7 < start + steps →
      checkP7Range es lNum lDen uNum uDen pMin wits steps start = true → False := by
  intro steps
  induction steps with
  | zero => intro start h1 h2 _; omega
  | succ steps ih =>
    intro start h1 h2 hcheck
    unfold checkP7Range at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    by_cases hpeq : p7 = start
    · subst hpeq
      have hp7_prime := Nat.prime_of_mem_primeFactors hp7_mem
      have hns : isSmallComp p7 = false := by
        cases hsc : isSmallComp p7
        · rfl
        · exact absurd hp7_prime (not_prime_of_isSmallComp hsc)
      have hnc : isComposite p7 = false := by
        cases hsc : isComposite p7
        · rfl
        · exact absurd hp7_prime (not_prime_of_isComposite hsc)
      simp only [hns, hnc, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hlu : lookupP7Wit p7 wits with
      | none => rw [hlu] at hcheck; simp at hcheck
      | some w =>
        rw [hlu] at hcheck
        dsimp only at hcheck
        cases hcw : checkP7Wit es lNum lDen uNum uDen pMin p7 w with
        | false => simp [hcw] at hcheck
        | true =>
          exact checkP7Wit_sound h_qpn h3 hv hlo hhi huDen hpMin hp7_mem hp7_not hdiff hcw
    · split_ifs at hcheck
      all_goals exact ih (start + 1) (by omega) (by omega) hcheck

lemma checkLastPrimeRange_sound {N lo hi : ℕ} {st : PartitionState}
    {wits : List (Nat × P7Witness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hs : ValidState N st)
    (hcheck : checkLastPrimeRange st lo hi wits = true) :
    False := by
  unfold checkLastPrimeRange at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨hrem1, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
  set Tpref := (st.entries.map (·.p)).toFinset
  set Stail := N.primeFactors \ Tpref
  have hsub := validEntries_subset hs.entries_valid
  have hb := validEntries_bounds hs.entries_valid
  have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
  have hcard1 : Stail.card = 1 := by rw [hs.rem_eq, hrem1]
  obtain ⟨p7, hdiff⟩ := Finset.card_eq_one.mp hcard1
  have hp7_in : p7 ∈ Stail := by rw [hdiff]; exact Finset.mem_singleton_self p7
  have hp7_mem : p7 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp7_in).1
  have hp7_not : p7 ∉ Tpref := (Finset.mem_sdiff.mp hp7_in).2
  have hp7_gt : st.lastP < p7 := validState_tail_gt hs hp7_in
  have hp7_prime := Nat.prime_of_mem_primeFactors hp7_mem
  by_cases hgt_hi : hi < p7
  · have hhi_pos : 0 < hi := by
      by_contra h0
      have hhi0 : hi = 0 := by omega
      rw [hhi0, mul_zero] at hhi_def
      have hu_pos : 0 < uNumOf st.entries := by
        by_contra hu0
        have : uNumOf st.entries = 0 := by omega
        have hhi' : prodSigma N Tpref * uDenOf st.entries ≤ prodPow N Tpref * uNumOf st.entries :=
          hb.2.2.2.2
        rw [this, mul_zero] at hhi'
        have hS_pos : 0 < prodSigma N Tpref := by
          rw [← sigma_prodPow hsub]
          exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
        have := Nat.mul_pos hS_pos hb.2.1; omega
      omega
    have hbound : uNumOf st.entries * p7 ≤ 2 * uDenOf st.entries * (p7 - 1) := by
      have hp7_ge : hi + 1 ≤ p7 := by omega
      have hstep : p7 * hi ≤ (p7 - 1) * (hi + 1) := by
        zify [show 1 ≤ p7 by have := hp7_prime.two_le; omega]; nlinarith
      have h1 : uNumOf st.entries * p7 * hi ≤ 2 * uDenOf st.entries * (p7 - 1) * hi := by
        calc uNumOf st.entries * p7 * hi
            = uNumOf st.entries * (p7 * hi) := by ring
          _ ≤ uNumOf st.entries * ((p7 - 1) * (hi + 1)) := Nat.mul_le_mul_left _ hstep
          _ = (uNumOf st.entries * (hi + 1)) * (p7 - 1) := by ring
          _ ≤ (2 * uDenOf st.entries * hi) * (p7 - 1) := Nat.mul_le_mul_right _ hhi_def
          _ = 2 * uDenOf st.entries * (p7 - 1) * hi := by ring
      exact Nat.le_of_mul_le_mul_right h1 hhi_pos
    have htail : prodSigma N Stail * (p7 - 1) ≤ prodPow N Stail * p7 := by
      rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
      exact le_of_lt (sigma_pp_lt_euler hp7_prime)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2
      (by have := hp7_prime.two_le; omega) htail hbound
  · by_cases hhi_lt_lo : hi < lo
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hbody
      rcases hbody with hle_last | hab
      · omega
      · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hbody
      obtain ⟨hlm, hrange⟩ := hbody
      by_cases hp7_lt_lo : p7 < lo
      · rcases hlm with hle_last | hab
        · omega
        · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
      · exact checkP7Range_sound h_qpn h3 hs.entries_valid hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
          hp7_mem hp7_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange

lemma applyMultilinearLifts_valid {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    ∀ (lifts : List (Nat × Nat × List (Nat × ExpWitness))) {st : PartitionState} {es' : List Entry},
      applyMultilinearLifts lifts st.entries = some es' →
      ValidState N st →
      ValidState N { st with entries := es' } := by
  intro lifts st es' hml hs
  obtain ⟨hv', hmap', hmem'⟩ := UALBF.QPN.ReflectiveCertSoundness.applyMultilinearLifts_valid
    h_qpn (fun es p wits steps start hv hp h2s hchk =>
      checkEvenRange_sound h_qpn h3 hv hp steps start h2s hchk) lifts hml hs.entries_valid
  exact ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
    by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩


end UALBF.QPN.Div3Omega8
