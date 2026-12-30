import Quasiperfect.AbundancyBound.StarvationPruning

/-!
# Mod-9 Exempt-Prime Head-Product Helpers (`7 ≤ p ≤ 251`)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Mod-9 (`N % 9 ∈ {1, 7}`) 1-Exempt-Prime Head-Product Ceilings (`7 ≤ p ≤ 251`) -/

/-- Pure-kernel helper: numerator product `∏_{p ∈ L} p^(expFn p + 1)`. -/
def headProdNum (expFn : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ (expFn p + 1) * headProdNum expFn ps

/-- Pure-kernel helper: denominator product `∏_{p ∈ L} (p^(expFn p + 1) - 1)`. -/
def headProdDen (expFn : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p ^ (expFn p + 1) - 1) * headProdDen expFn ps

lemma headProd_eq_div (expFn : ℕ → ℕ) :
    ∀ L : List ℕ, L.Nodup → (∀ p ∈ L, 2 ≤ p) →
      ∏ p ∈ L.toFinset, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) =
        (headProdNum expFn L : ℚ) / (headProdDen expFn L : ℚ)
  | [], _, _ => by simp [headProdNum, headProdDen]
  | p :: ps, hnodup, hge2 => by
    rw [List.nodup_cons] at hnodup
    have hp_not_mem : p ∉ ps.toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => hge2 q (List.mem_cons_of_mem p hq)
    have hp_ge2 : 2 ≤ p := hge2 p (List.mem_cons_self ..)
    have hpow_ge1 : 1 ≤ p ^ (expFn p + 1) := Nat.one_le_pow _ _ (by omega)
    have hcast_sub : ((p ^ (expFn p + 1) - 1 : ℕ) : ℚ) = (p : ℚ) ^ (expFn p + 1) - 1 := by
      rw [Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one]
    rw [List.toFinset_cons, Finset.prod_insert hp_not_mem,
      headProd_eq_div expFn ps hnodup.2 hps_ge2]
    change (p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1) *
        ((headProdNum expFn ps : ℚ) / (headProdDen expFn ps : ℚ)) =
      ((p ^ (expFn p + 1) * headProdNum expFn ps : ℕ) : ℚ) /
        (((p ^ (expFn p + 1) - 1) * headProdDen expFn ps : ℕ) : ℚ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcast_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring

lemma headProdDen_pos (expFn : ℕ → ℕ) :
    ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → 0 < headProdDen expFn L
  | [], _ => by simp [headProdDen]
  | p :: ps, hge2 => by
    unfold headProdDen
    have hp_ge2 : 2 ≤ p := hge2 p (List.mem_cons_self ..)
    have hpow_gt1 : 1 < p ^ (expFn p + 1) :=
      one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
    have hsub_pos : 0 < p ^ (expFn p + 1) - 1 := by omega
    exact Nat.mul_pos hsub_pos (headProdDen_pos expFn ps (fun q hq => hge2 q (List.mem_cons_of_mem p hq)))

lemma headProd_lt_of_nat (expFn : ℕ → ℕ) {L : List ℕ} {num den : ℕ}
    (hnodup : L.Nodup) (hge2 : ∀ p ∈ L, 2 ≤ p) (hden : 0 < den)
    (hnat : den * headProdNum expFn L < num * headProdDen expFn L) :
    ∏ p ∈ L.toFinset, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) <
      (num : ℚ) / (den : ℚ) := by
  rw [headProd_eq_div expFn L hnodup hge2]
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hpd_q : (0 : ℚ) < (headProdDen expFn L : ℚ) := by
    exact_mod_cast headProdDen_pos expFn L hge2
  rw [div_lt_div_iff₀ hpd_q hden_q]
  have hq : ((den * headProdNum expFn L : ℕ) : ℚ) < ((num * headProdDen expFn L : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  linarith

/-- Lookup a certified unconditional valuation floor in `improvedPrimeFloorTable`, defaulting to `2`. -/
def headCertFloorAux (p : ℕ) : List UALBF.QPN.ValuationOrder.PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else headCertFloorAux p rest

/-- Certified valuation floor `max (headExpFloor div3 p) (certifiedFloor p)` using the
    70-prime kernel-certified table `improvedPrimeFloorTable`. -/
def headExpFloorCert (div3 : Bool) (p : ℕ) : ℕ :=
  Nat.max (headExpFloor div3 p)
    (headCertFloorAux p UALBF.QPN.ValuationOrder.improvedPrimeFloorTable)

/-- Certified upper-bound factor `p^(k(p)+1) / (p^(k(p)+1) - 1)` for a head prime `p`. -/
def headFactorCert (div3 : Bool) (p : ℕ) : ℚ :=
  (p : ℚ) ^ (headExpFloorCert div3 p + 1) / ((p : ℚ) ^ (headExpFloorCert div3 p + 1) - 1)

lemma headCertFloorAux_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ table : List UALBF.QPN.ValuationOrder.PrimeFloorEntry,
      (∀ e ∈ table, e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p) →
      headCertFloorAux p table ≤ N.factorization p
  | [], _ => qpn_factorization_ge_two h_qpn hp
  | e :: rest, hsound => by
    unfold headCertFloorAux
    by_cases heq : (e.p == p) = true
    · rw [if_pos heq]
      have hep : e.p = p := beq_iff_eq.mp heq
      rw [← hep]
      exact hsound e (by simp) (hep.symm ▸ hp)
    · rw [if_neg heq]
      exact headCertFloorAux_le_factorization h_qpn hp rest
        (fun e' he' => hsound e' (by simp [he']))

lemma headFactor_ge_one_of_exp (expFn : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) ≤ (p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1) := by
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h_gt1 : (1 : ℚ) < (p : ℚ) ^ (expFn p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by linarith
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (expFn p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma headProd_mono_subset (expFn : ℕ → ℕ) {S T : Finset ℕ}
    (hsub : S ⊆ T) (hT : ∀ p ∈ T, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) ≤
      ∏ p ∈ T, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by
  have h_eq :
      ∏ p ∈ T, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) =
      (∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))) *
      (∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))) :=
    (Finset.prod_sdiff hsub).symm
  have h_sdiff_ge1 :
      (1 : ℚ) ≤ ∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by
    calc (1 : ℚ) = ∏ _p ∈ T \ S, (1 : ℚ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) :=
          Finset.prod_le_prod (fun _ _ => zero_le_one)
            (fun p hp => headFactor_ge_one_of_exp expFn (hT p (Finset.mem_sdiff.mp hp).1))
  have hS_pos :
      (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) :=
    Finset.prod_pos fun p hp =>
      lt_of_lt_of_le zero_lt_one (headFactor_ge_one_of_exp expFn (hT p (hsub hp)))
  calc ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))
      = 1 * ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)
    _ = _ := h_eq.symm

/-- Explicit list of all 51 primes in `[7, 251]`. -/
def primes_7_251_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, (60 + 1),
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251]

def checkPrimes7_251 : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if decide (7 ≤ n) &&
        (n == 7 || n == 11 || n == 13 ||
          (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0))
     then primes_7_251_list.contains n
     else true) && checkPrimes7_251 n

lemma checkPrimes7_251_sound :
    ∀ bound : ℕ, checkPrimes7_251 bound = true →
      ∀ p < bound, 7 ≤ p →
        (p = 7 ∨ p = 11 ∨ p = 13 ∨
          (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0)) →
        p ∈ primes_7_251_list
  | 0, _, p, hp, _, _ => by omega
  | n + 1, hcheck, p, hp, hp7, hcond => by
    unfold checkPrimes7_251 at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkPrimes7_251_sound n hcheck.2 p hlt hp7 hcond
    · have h1 := hcheck.1
      have hcond_b :
          (p == 7 || p == 11 || p == 13 ||
            (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0)) = true := by
        rcases hcond with rfl | rfl | rfl | ⟨h2, h3, h5, h7, h11, h13⟩
        · decide
        · decide
        · decide
        · simp [h3, h5, h7, h11, h13]; omega
      simp only [hp7, decide_true, hcond_b, and_self, ↓reduceIte] at h1
      exact List.contains_iff_mem.mp h1

set_option maxRecDepth 2048 in
lemma checkPrimes7_251_ok : checkPrimes7_251 252 = true := by decide

lemma primes_7_251_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251) ⊆ primes_7_251_list.toFinset := by
  intro p hp
  rw [Finset.mem_filter] at hp
  have hlo := (Finset.mem_Icc.mp hp.1).1
  have hhi := (Finset.mem_Icc.mp hp.1).2
  apply List.mem_toFinset.mpr
  apply checkPrimes7_251_sound 252 checkPrimes7_251_ok p (by omega) hlo
  by_cases h7 : p = 7
  · exact Or.inl h7
  by_cases h11 : p = 11
  · exact Or.inr (Or.inl h11)
  by_cases h13 : p = 13
  · exact Or.inr (Or.inr (Or.inl h13))
  have hge17 : 17 ≤ p := by
    have hp_prime := hp.2
    have hnot : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 12 ∧ p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rintro rfl; exact absurd hp_prime (by decide))
    omega
  exact Or.inr (Or.inr (Or.inr (prime_ge17_not_dvd_small hp.2 hge17)))

lemma head_product_bound_div3_7_251_tight :
    ∏ p ∈ primes_7_251_list.toFinset, headFactor true p < 1000381952 / 1000000000 := by
  have h := headProd_lt_of_nat (headExpFloor true) (L := primes_7_251_list)
    (num := 1000381952) (den := 1000000000) (by decide) (by decide) (by decide) (by decide)
  exact h

lemma head_product_bound_div3_cert_7_251 :
    ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p < 10002823281 / 10000000000 := by
  have h := headProd_lt_of_nat (headExpFloorCert true) (L := primes_7_251_list)
    (num := 10002823281) (den := 10000000000) (by decide) (by decide) (by decide) (by decide)
  exact h

/-- Worst-case 1-exempt-prime correction-factor ratio for `p ∈ [11, 251]` (excluding `p = 7`):
    achieved at `p₀ = 31`, where `headFactor false 31 / headFactor true 31 = 954305 / 954273`. -/
lemma headFactor_exempt_ratio_le_31 {p : ℕ} (hp : p ∈ primes_7_251_list) (hp7 : p ≠ 7) :
    headFactor false p ≤ (954305 / 954273 : ℚ) * headFactor true p := by
  have hcheck :
      ∀ q ∈ primes_7_251_list, q ≠ 7 →
        954273 * q ^ (headExpFloor false q + 1) * (q ^ (headExpFloor true q + 1) - 1) ≤
          954305 * q ^ (headExpFloor true q + 1) * (q ^ (headExpFloor false q + 1) - 1) := by
    decide
  have hnat := hcheck p hp hp7
  have hp_ge2 : 2 ≤ p := (by decide : ∀ q ∈ primes_7_251_list, 2 ≤ q) p hp
  have h1 : 1 < p ^ (headExpFloor false p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have h2 : 1 < p ^ (headExpFloor true p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have hden1 : (0 : ℚ) < (p : ℚ) ^ (headExpFloor false p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloor false p + 1) := by exact_mod_cast h1
    linarith
  have hden2 : (0 : ℚ) < (p : ℚ) ^ (headExpFloor true p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloor true p + 1) := by exact_mod_cast h2
    linarith
  have hq :
      (954273 : ℚ) * (p : ℚ) ^ (headExpFloor false p + 1) *
        ((p : ℚ) ^ (headExpFloor true p + 1) - 1) ≤
      (954305 : ℚ) * (p : ℚ) ^ (headExpFloor true p + 1) *
        ((p : ℚ) ^ (headExpFloor false p + 1) - 1) := by
    have h' :
        ((954273 * p ^ (headExpFloor false p + 1) * (p ^ (headExpFloor true p + 1) - 1) : ℕ) : ℚ) ≤
        ((954305 * p ^ (headExpFloor true p + 1) * (p ^ (headExpFloor false p + 1) - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hsub1 : ((p ^ (headExpFloor false p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloor false p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hsub2 : ((p ^ (headExpFloor true p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloor true p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hsub1, hsub2] using h'
  unfold headFactor
  rw [div_le_iff₀ hden1]
  have hmul :
      (954305 / 954273 : ℚ) *
          ((p : ℚ) ^ (headExpFloor true p + 1) / ((p : ℚ) ^ (headExpFloor true p + 1) - 1)) *
          ((p : ℚ) ^ (headExpFloor false p + 1) - 1) =
        ((954305 : ℚ) * (p : ℚ) ^ (headExpFloor true p + 1) *
            ((p : ℚ) ^ (headExpFloor false p + 1) - 1)) /
          ((954273 : ℚ) * ((p : ℚ) ^ (headExpFloor true p + 1) - 1)) := by
    field_simp [hden2.ne']
  rw [hmul, le_div_iff₀ (mul_pos (by norm_num) hden2)]
  linarith

/-- Certified-floor worst-case 1-exempt-prime correction-factor ratio for `p ∈ [11, 251]`
    (excluding `p = 7`): also achieved at `p₀ = 31` (`954305 / 954273`). -/
lemma headFactorCert_exempt_ratio_le_31 {p : ℕ} (hp : p ∈ primes_7_251_list) (hp7 : p ≠ 7) :
    headFactorCert false p ≤ (954305 / 954273 : ℚ) * headFactorCert true p := by
  have hcheck :
      ∀ q ∈ primes_7_251_list, q ≠ 7 →
        954273 * q ^ (headExpFloorCert false q + 1) * (q ^ (headExpFloorCert true q + 1) - 1) ≤
          954305 * q ^ (headExpFloorCert true q + 1) * (q ^ (headExpFloorCert false q + 1) - 1) := by
    decide
  have hnat := hcheck p hp hp7
  have hp_ge2 : 2 ≤ p := (by decide : ∀ q ∈ primes_7_251_list, 2 ≤ q) p hp
  have h1 : 1 < p ^ (headExpFloorCert false p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have h2 : 1 < p ^ (headExpFloorCert true p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have hden1 : (0 : ℚ) < (p : ℚ) ^ (headExpFloorCert false p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloorCert false p + 1) := by exact_mod_cast h1
    linarith
  have hden2 : (0 : ℚ) < (p : ℚ) ^ (headExpFloorCert true p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloorCert true p + 1) := by exact_mod_cast h2
    linarith
  have hq :
      (954273 : ℚ) * (p : ℚ) ^ (headExpFloorCert false p + 1) *
        ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1) ≤
      (954305 : ℚ) * (p : ℚ) ^ (headExpFloorCert true p + 1) *
        ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1) := by
    have h' :
        ((954273 * p ^ (headExpFloorCert false p + 1) * (p ^ (headExpFloorCert true p + 1) - 1) : ℕ) : ℚ) ≤
        ((954305 * p ^ (headExpFloorCert true p + 1) * (p ^ (headExpFloorCert false p + 1) - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hsub1 : ((p ^ (headExpFloorCert false p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloorCert false p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hsub2 : ((p ^ (headExpFloorCert true p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloorCert true p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hsub1, hsub2] using h'
  unfold headFactorCert
  rw [div_le_iff₀ hden1]
  have hmul :
      (954305 / 954273 : ℚ) *
          ((p : ℚ) ^ (headExpFloorCert true p + 1) / ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1)) *
          ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1) =
        ((954305 : ℚ) * (p : ℚ) ^ (headExpFloorCert true p + 1) *
            ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1)) /
          ((954273 : ℚ) * ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1)) := by
    field_simp [hden2.ne']
  rw [hmul, le_div_iff₀ (mul_pos (by norm_num) hden2)]
  linarith

/-- Generic 1-exempt-prime head-product inequality: if every `p ∈ S \ {p₀}` has
    `f p ≤ g p` and `p₀` (when in `S`) has `f p₀ ≤ R * g p₀` with `1 ≤ R`, then
    `∏ p ∈ S, f p ≤ R * ∏ p ∈ S, g p`. -/
lemma prod_le_one_exempt {S : Finset ℕ} {f g : ℕ → ℚ} {p₀ : ℕ} {R : ℚ}
    (hR : 1 ≤ R)
    (hf_nonneg : ∀ p ∈ S, 0 ≤ f p)
    (hg_nonneg : ∀ p ∈ S, 0 ≤ g p)
    (hnormal : ∀ p ∈ S, p ≠ p₀ → f p ≤ g p)
    (hexempt : p₀ ∈ S → f p₀ ≤ R * g p₀) :
    ∏ p ∈ S, f p ≤ R * ∏ p ∈ S, g p := by
  by_cases hp₀ : p₀ ∈ S
  · have hsplit_f : ∏ p ∈ S, f p = f p₀ * ∏ p ∈ S.erase p₀, f p :=
      (Finset.mul_prod_erase S f hp₀).symm
    have hsplit_g : ∏ p ∈ S, g p = g p₀ * ∏ p ∈ S.erase p₀, g p :=
      (Finset.mul_prod_erase S g hp₀).symm
    have hrest : ∏ p ∈ S.erase p₀, f p ≤ ∏ p ∈ S.erase p₀, g p :=
      Finset.prod_le_prod
        (fun p hp => hf_nonneg p (Finset.mem_erase.mp hp).2)
        (fun p hp => hnormal p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    have hrest_nonneg : 0 ≤ ∏ p ∈ S.erase p₀, f p :=
      Finset.prod_nonneg (fun p hp => hf_nonneg p (Finset.mem_erase.mp hp).2)
    have hRg_nonneg : 0 ≤ R * g p₀ :=
      mul_nonneg (le_trans zero_le_one hR) (hg_nonneg p₀ hp₀)
    rw [hsplit_f, hsplit_g, ← mul_assoc]
    exact mul_le_mul (hexempt hp₀) hrest hrest_nonneg hRg_nonneg
  · have hall : ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p :=
      Finset.prod_le_prod hf_nonneg (fun p hp => hnormal p hp (fun h => hp₀ (h ▸ hp)))
    have hg_prod_nonneg : 0 ≤ ∏ p ∈ S, g p := Finset.prod_nonneg hg_nonneg
    calc ∏ p ∈ S, f p
        ≤ 1 * ∏ p ∈ S, g p := by simpa only [one_mul] using hall
      _ ≤ R * ∏ p ∈ S, g p := mul_le_mul_of_nonneg_right hR hg_prod_nonneg

lemma qpn_head_exp_floor_true_of_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    headExpFloor true p ≤ N.factorization p := by
  unfold headExpFloor
  split_ifs with h85 h83 h31
  · exact val_ge_6_of_mod8_5 h_qpn hp h85
  · have hge2 := qpn_factorization_ge_two h_qpn hp
    have h4 := qpn_exp_mod8_3 h_qpn hp h83
    omega
  · simp only [Bool.true_and, decide_eq_true_eq] at h31
    exact hmod3 h31
  · exact qpn_factorization_ge_two h_qpn hp

end UALBF.QPN.AbundancyBound
