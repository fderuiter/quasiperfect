import UALBF.QPN.HagisCohen
import UALBF.QPN.HagisCohenCore
import UALBF.QPN.ReflectiveCertSoundness

/-!
# Hagis & Cohen (1982) Reflective Certificate Verifier Soundness

Proves soundness of the Hagis-Cohen certificate language (`Cert`) and wheel-sweep
verifier (`verifyCert`) defined in `UALBF.QPN.HagisCohenCore`, delegating all
shared primality, entry arithmetic, exponent-witness, last-prime-witness, and
multilinear-lift soundness lemmas to `UALBF.QPN.ReflectiveCertSoundness`.

Zero `sorry`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.HagisCohen

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ReflectiveCert

/-- Hagis-Cohen state invariant: `ValidState` from `ReflectiveCertSoundness` in `.le` mode. -/
abbrev ValidState (N : ℕ) (es : List Entry) (lastP rem : ℕ) : Prop :=
  ReflectiveCert.ValidState .le N { entries := es, lastP := lastP, rem := rem }

private lemma hs_ev {N : ℕ} {es : List Entry} {lastP rem : ℕ}
    (hs : ValidState N es lastP rem) : ValidEntries N es :=
  hs.entries_valid

private lemma hs_rem {N : ℕ} {es : List Entry} {lastP rem : ℕ}
    (hs : ValidState N es lastP rem) :
    (N.primeFactors \ (es.map Entry.p).toFinset).card ≤ rem :=
  hs.rem_ok

lemma not_prime_of_isSmallCompWheel {n : ℕ} (h : isSmallCompWheel n = true) : ¬ n.Prime := by
  unfold isSmallCompWheel at h
  simp only [ReflectiveCert.cond_eq_ite, nat_mod_eq] at h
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

lemma checkHiLoop_sound {N l5n l5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hpMin : pMin ≤ N)
    {p6 : ℕ} (hp6_mem : p6 ∈ N.primeFactors) (hp6_not : p6 ∉ T5)
    (hp6_gt : x < p6) :
    ∀ steps hi, p6 ≤ hi → checkHiLoop l5n l5d pMin x hi steps = true → False := by
  intro steps
  induction steps with
  | zero => intro hi _ h; simp [checkHiLoop] at h
  | succ steps ih =>
    intro hi hle hcheck
    unfold checkHiLoop at hcheck
    simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
    by_cases hhi_le : hi ≤ x
    · omega
    · simp only [Nat.ble_eq, hhi_le, ↓reduceIte] at hcheck
      by_cases hab : isAbundantNat (l5n * (hi * hi + hi + 1)) (l5d * (hi * hi)) pMin = true
      · exact abundant_at_upper_bound h_qpn hT5 hlo5 hpMin hp6_mem hp6_not hle hab
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hcomp : isSmallComp hi = true
        · simp only [hcomp, ↓reduceIte] at hcheck
          have hnotp : ¬ hi.Prime := not_prime_of_isSmallComp hcomp
          have hne : p6 ≠ hi := fun heq => hnotp (heq ▸ Nat.prime_of_mem_primeFactors hp6_mem)
          exact ih (hi - 1) (by omega) hcheck
        · simp [hcomp] at hcheck

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard_rem : (N.primeFactors \ T5).card ≤ 1)
    (hgt_rem : ∀ p ∈ N.primeFactors \ T5, x < p)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False := by
  unfold checkRangeLU at hcheck
  simp only [ReflectiveCert.cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_div_eq] at hcheck
  by_cases hab : isAbundantNat l5n l5d pMin = true
  · obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT5 hlo5 hpMin hgt hgap
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hu : 2 * u5d ≤ u5n
    · simp [hu] at hcheck
    · simp only [Nat.ble_eq, hu, ↓reduceIte] at hcheck
      by_cases hemp : (N.primeFactors \ T5) = ∅
      · have htail : prodSigma N (N.primeFactors \ T5) * 1 ≤ prodPow N (N.primeFactors \ T5) * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5 Nat.one_pos htail (by omega)
      · obtain ⟨p6, hp6⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hdiff : N.primeFactors \ T5 = {p6} := by
          have hc1 : (N.primeFactors \ T5).card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨p6, hp6⟩
            omega
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
          rw [hq] at hp6 ⊢
          have : p6 = q := Finset.mem_singleton.mp hp6
          subst this; rfl
        have hp6_mem : p6 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp6).1
        have hp6_not : p6 ∉ T5 := (Finset.mem_sdiff.mp hp6).2
        have hp6_gt : x < p6 := hgt_rem p6 hp6
        have hp6_prime := Nat.prime_of_mem_primeFactors hp6_mem
        set hi := (2 * u5d - 1) / (2 * u5d - u5n)
        by_cases hle : p6 ≤ hi
        · exact checkHiLoop_sound h_qpn hT5 hlo5 hpMin hp6_mem hp6_not hp6_gt 12 hi hle hcheck
        · have hD_pos : 0 < 2 * u5d - u5n := by omega
          have hp6_ge : hi + 1 ≤ p6 := by omega
          have hmul : 2 * u5d ≤ (2 * u5d - u5n) * p6 := by
            have hdiv := Nat.lt_mul_div_succ (2 * u5d - 1) hD_pos
            have h1 : 2 * u5d ≤ (2 * u5d - u5n) * (hi + 1) := by
              have : (2 * u5d - u5n) * (hi + 1) = (2 * u5d - u5n) * ((2 * u5d - 1) / (2 * u5d - u5n) + 1) := rfl
              omega
            exact le_trans h1 (Nat.mul_le_mul_left _ hp6_ge)
          have hbound : u5n * p6 ≤ 2 * u5d * (p6 - 1) := by
            have hp6_1 : 1 ≤ p6 := hp6_prime.one_lt.le
            zify [hp6_1, le_of_lt (show u5n < 2 * u5d by omega)] at hmul ⊢
            linarith
          have htail : prodSigma N (N.primeFactors \ T5) * (p6 - 1) ≤
              prodPow N (N.primeFactors \ T5) * p6 := by
            rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
            exact le_of_lt (sigma_pp_lt_euler hp6_prime)
          have hp6_sub_pos : 0 < p6 - 1 := by have := hp6_prime.two_le; omega
          exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5 hp6_sub_pos htail hbound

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
  simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq] at hcheck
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

lemma nat_tail_bound_le2 (S : Finset ℕ) (hi : ℕ) (hhi : 1 ≤ hi)
    (hcard : S.card ≤ 2) (hge : ∀ p ∈ S, hi + 1 ≤ p) :
    (∏ p ∈ S, p) * (hi * hi) ≤ (∏ p ∈ S, (p - 1)) * ((hi + 1) * (hi + 1)) := by
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => by have := hge p hp; omega
  have h1 : ∀ p ∈ S, p * hi ≤ (p - 1) * (hi + 1) := by
    intro p hp
    have := hge p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  have h_pos : ∀ p ∈ S, (0 : ℚ) < (p : ℚ) - 1 := by
    intro p hp; have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS2 p hp
    linarith
  have hhi_pos : (0 : ℚ) < (hi : ℚ) := by exact_mod_cast (show 0 < hi by omega)
  have h_each : ∀ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    intro p hp
    rw [div_le_div_iff₀ (h_pos p hp) hhi_pos]
    have hp1 : 1 ≤ p := by have := hS2 p hp; omega
    have hq : ((p * hi : ℕ) : ℚ) ≤ (((p - 1) * (hi + 1) : ℕ) : ℚ) := by exact_mod_cast h1 p hp
    push_cast [Nat.cast_sub hp1] at hq
    linarith
  have h_prod : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos p hp))
    · exact h_each
  have h_ge1 : (1 : ℚ) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    rw [le_div_iff₀ hhi_pos]; linarith
  have h_pow : (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 :=
    pow_le_pow_right₀ h_ge1 hcard
  have h_comb := le_trans h_prod h_pow
  have hS_div : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1; apply Finset.prod_congr rfl; intro p hp
    have := hS2 p hp; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hS_pred_pos : (0 : ℚ) < ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => by have := hS2 p hp; omega)
  have h_rhs : (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 =
      ((((hi + 1) * (hi + 1) : ℕ) : ℚ)) / (((hi * hi : ℕ) : ℚ)) := by
    push_cast; field_simp [ne_of_gt hhi_pos]
  rw [hS_div, h_rhs, div_le_div_iff₀ hS_pred_pos (by exact_mod_cast Nat.mul_pos (show 0 < hi by omega) (show 0 < hi by omega))] at h_comb
  rw [mul_comm ((((hi + 1) * (hi + 1) : ℕ) : ℚ))] at h_comb
  exact_mod_cast h_comb

lemma verifyBranchList_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert))
    (es : List Entry) (lastP T rem : ℕ)
    (hcheck : verifyBranchList checkChild ps es lastP T rem = true)
    (hs : ValidState N es lastP rem)
    (pMin : ℕ) (hp_mem : pMin ∈ N.primeFactors) (hp_gt : lastP < pMin)
    (hp_min : ∀ q ∈ N.primeFactors \ (es.map Entry.p).toFinset, pMin ≤ q)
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
    (hlo4 : ln * prodPow N (es.map Entry.p).toFinset ≤ ld * prodSigma N (es.map Entry.p).toFinset)
    (hhi4 : prodSigma N (es.map Entry.p).toFinset * ud ≤ prodPow N (es.map Entry.p).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map Entry.p).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map Entry.p).toFinset, p5 ≤ q)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map Entry.p).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map Entry.p).toFinset, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hcheck : checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi p5 = true) :
    False := by
  unfold checkP5Wheel at hcheck
  simp only [ReflectiveCert.cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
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
    (hlo4 : ln * prodPow N (es.map Entry.p).toFinset ≤ ld * prodSigma N (es.map Entry.p).toFinset)
    (hhi4 : prodSigma N (es.map Entry.p).toFinset * ud ≤ prodPow N (es.map Entry.p).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map Entry.p).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map Entry.p).toFinset, p5 ≤ q)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map Entry.p).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map Entry.p).toFinset, p5 < q)
    (lo hi base : ℕ) (hbase_mod : base % 30 = 0)
    (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hbase_le : base ≤ p5) (hp5_lt : p5 < base + 30)
    (hcheck : checkWheelBlock checkChild div3 ln ld un ud pMin es rem exceptions lo hi base = true) :
    False := by
  unfold checkWheelBlock at hcheck
  simp only [ReflectiveCert.cond_eq_ite, nat_add_eq] at hcheck
  have hp5_prime := Nat.prime_of_mem_primeFactors hp5_mem
  have hm2 : p5 % 2 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm3 : p5 % 3 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm5 : p5 % 5 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hr_eq : p5 = base + (p5 - base) := by omega
  have hr_lt : p5 - base < 30 := by omega
  have hr2 : (p5 - base) % 2 ≠ 0 := by omega
  have hr3 : (p5 - base) % 3 ≠ 0 := by omega
  have hr5 : (p5 - base) % 5 ≠ 0 := by omega
  have hcases : p5 = base + 1 ∨ p5 = base + 7 ∨ p5 = base + 11 ∨ p5 = base + 13 ∨
      p5 = base + 17 ∨ p5 = base + 19 ∨ p5 = base + 23 ∨ p5 = base + 29 := by
    have hr_lt' : p5 - base < 30 := hr_lt
    interval_cases h : p5 - base <;> omega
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
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h1
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h2
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h3'
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h4
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h5
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h6
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h7
  · exact checkP5Wheel_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions hs hlo4 hhi4 hud_pos hpMin _ hp5_mem hp5_not hp5_gt hp5_min hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h8

lemma sweepWheel_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {checkChild : Cert → List Entry → Nat → Nat → Bool}
    (hChild : ∀ c es lastP rem, checkChild c es lastP rem = true → ValidState N es lastP rem → False)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N)
    (ln ld un ud pMin : ℕ) (es : List Entry) (lastP rem : ℕ)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (hs : ValidState N es lastP rem)
    (hlo4 : ln * prodPow N (es.map Entry.p).toFinset ≤ ld * prodSigma N (es.map Entry.p).toFinset)
    (hhi4 : prodSigma N (es.map Entry.p).toFinset * ud ≤ prodPow N (es.map Entry.p).toFinset * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ (es.map Entry.p).toFinset)
    (hp5_gt : lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (es.map Entry.p).toFinset, p5 ≤ q)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 (es.map Entry.p).toFinset).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 (es.map Entry.p).toFinset, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi) :
    ∀ d base,
      sweepWheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi d base = true →
      base % 30 = 0 → base ≤ p5 → p5 < base + 30 * Nat.shiftLeft 1 d → False := by
  intro d
  induction d with
  | zero =>
    intro base hcheck hbase_mod hbase_le hp5_lt_end
    have hshift : Nat.shiftLeft 1 0 = 1 := rfl
    rw [hshift] at hp5_lt_end
    unfold sweepWheel at hcheck
    simp only [ReflectiveCert.cond_eq_ite] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact checkWheelBlock_sound h_qpn hChild div3 hdiv3 ln ld un ud pMin es lastP rem exceptions
      hs hlo4 hhi4 hud_pos hpMin p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
      lo hi base hbase_mod hlo_le hp5_le_hi hbase_le (by omega) hcheck
  | succ d ih =>
    intro base hcheck hbase_mod hbase_le hp5_lt_end
    unfold sweepWheel at hcheck
    simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_mul_eq] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases h1 : sweepWheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi d base with
    | false => rw [h1] at hcheck; simp at hcheck
    | true =>
      rw [h1] at hcheck
      simp only [↓reduceIte] at hcheck
      have hshift_eq : Nat.shiftLeft 1 (d + 1) = Nat.shiftLeft 1 d + Nat.shiftLeft 1 d := by
        have h1' : Nat.shiftLeft 1 (d + 1) = 1 * 2 ^ (d + 1) := Nat.shiftLeft_eq 1 (d + 1)
        have h2' : Nat.shiftLeft 1 d = 1 * 2 ^ d := Nat.shiftLeft_eq 1 d
        rw [h1', h2']; ring
      have hmid_mod : (base + 30 * Nat.shiftLeft 1 d) % 30 = 0 := by omega
      by_cases hlt_mid : p5 < base + 30 * Nat.shiftLeft 1 d
      · exact ih base h1 hbase_mod hbase_le hlt_mid
      · exact ih (base + 30 * Nat.shiftLeft 1 d) hcheck hmid_mod (by omega) (by rw [hshift_eq] at hp5_lt_end; omega)

lemma verifyCert_sound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ fuel c es lastP rem,
      verifyCert fuel c es lastP rem = true →
      ValidState N es lastP rem → False := by
  intro fuel
  induction fuel with
  | zero => intro c es lastP rem h _; simp [verifyCert] at h
  | succ fuel ih =>
    intro c es lastP rem hcheck hs
    cases c with
    | abundant =>
      unfold verifyCert at hcheck
      obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
      have hsub := validEntries_subset hs.entries_valid
      have hlo := (validEntries_bounds hs.entries_valid).2.2.2.1
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
    | deficient qs T =>
      unfold verifyCert at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨⟨hlen, hlt⟩, hrange⟩, hcomp⟩, hbound⟩ := hcheck
      set Tpref := (es.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset (hs_ev hs)
      have hb := validEntries_bounds (hs_ev hs)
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
              · simp [prodPredList, hq1]
              · simp [prodPredList, iha hq']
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
            | nil => simp [prodList]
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
          simp [prodList, prodPredList] at hlen hbound
          have hrem0 : Stail.card = 0 := by
            have hrem_st : Stail.card ≤ rem := hs_rem hs
            omega
          have hemp : Stail = ∅ := Finset.card_eq_zero.mp hrem0
          have htail : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
            rw [hemp]; simp [prodSigma, prodPow]
          exact absurd (qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos htail (by omega)) False.elim
      have hS2 : ∀ p ∈ Stail, 2 ≤ p := fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
      have hhead : ∀ p ∈ Stail, p < T → p ∈ qs := by
        intro p hp hpT
        have hgt : lastP < p := validState_tail_gt hs hp
        have hprime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        exact checkCompOutside_sound (T - lastP - 1) (lastP + 1) hcomp p (by omega) (by omega) hprime
      have hcard : Stail.card ≤ qs.length := by rw [hlen]; exact hs_rem hs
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
      unfold verifyCert at hcheck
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
        · have hs' := updateEntry_validState (f' := true) hs hget hx_v.2.1 (fun _ => hveq)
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
          have hs' := updateEntry_validState (f' := false) hs hget hge_next (fun h => by cases h)
          exact ih cGe _ _ _ hGe hs'
    | branchNext ps T cTail =>
      unfold verifyCert at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨hrem1, hu2⟩, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (es.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset (hs_ev hs)
      have hb := validEntries_bounds (hs_ev hs)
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
             fun x hx => by have hle : x.p ≤ lastP := hs.entries_le_last x hx; dsimp only; omega,
             fun q hq => by
               rcases hs.all_covered q hq with hm | _
               · left; exact hm
               · by_cases hqm : q ∈ Tpref
                 · left; exact hqm
                 · right
                   have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                   dsimp only; omega,
             hs.rem_ok⟩
          exact ih cTail es (T - 1) rem htail hs'
    | lastPrimeRange lo hi wits =>
      unfold verifyCert at hcheck
      simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hu2⟩, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
      set Tpref := (es.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset (hs_ev hs)
      have hb := validEntries_bounds (hs_ev hs)
      have hpMin := validEntries_lDen_le_N h_qpn (hs_ev hs)
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · obtain ⟨p6, hp6⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hdiff : Stail = {p6} := by
          have hc1 : Stail.card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨p6, hp6⟩
            have hrem_st : Stail.card ≤ rem := hs_rem hs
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
            · exact checkLastPrimeRange_sound h_qpn (fun h => by cases h)
                (hs_ev hs) hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
                hp6_mem hp6_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange
    | p5Sweep ln ld un ud lo hi depth exceptions =>
      unfold verifyCert at hcheck
      simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq,
        Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrem2, h7lo⟩, hld_pos⟩, hud_pos⟩, hln_le⟩, hun_ge⟩, hu2⟩, hlt_lo⟩, hlo_hi⟩, hlm⟩, hhi_def⟩, hdepth⟩, hsweep⟩ := hcheck
      set T4 := (es.map Entry.p).toFinset
      set Stail := N.primeFactors \ T4
      have hsub := validEntries_subset (hs_ev hs)
      have hb := validEntries_bounds (hs_ev hs)
      have hpMin := validEntries_lDen_le_N h_qpn (hs_ev hs)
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
            have hcard2 : Stail.card ≤ 2 := le_trans (hs_rem hs) hrem2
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
              have hrem_st : Stail.card ≤ rem := hs_rem hs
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
      simp only [verifyCert] at hcheck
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
      · right; dsimp only; have := hp_prime.two_le; omega
    · dsimp only [RemMode.holds]
      have hset : (([{ p := 3, e := 4, fixed := false }] : List Entry).map Entry.p).toFinset = {3} := by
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
      dsimp only
      omega
    · dsimp only [RemMode.holds]; simp [h_lek]
  exact verifyCert_sound h_qpn fuel c [] 3 k hcert hs

end UALBF.QPN.HagisCohen
