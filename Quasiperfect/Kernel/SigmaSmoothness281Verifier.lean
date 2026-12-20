import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import NumberTheory.Attributes
import Quasiperfect.Basic
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.SigmaSmoothness281Core
/-!
# Soundness Verifier for Pure-Kernel `P^+(σ(N)) ≥ 281` Small-Prime Exclusion

Proves that the zero-Mathlib sharded pure-kernel `rfl` certificates covering:
- `[3, 65539)` for all 12 buckets `r ∈ R281`
- `[65539, 262147)` for the 7 buckets `r ∈ R281_mid`
- `[262147, 1048579)` for the 3 dense buckets `r ∈ R281_high`

imply that among all odd primes `3 ≤ p < P_cut_281 r` and all `r ∈ R281`, the ONLY pairs
`(p, r)` for which `σ(p^(r - 1))` is `DForR281 r`-smooth are `(7, 3)` and `(3, 5)`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness281

private lemma not_prime_of_isSmallComp31 {n : ℕ} (h : isSmallComp31 n = true) : ¬ n.Prime := by
  unfold isSmallComp31 at h
  simp only [Bool.cond_eq_ite, nat_ble_eq_decide, decide_eq_true_eq, nat_beq_eq_beq, nat_mod_eq] at h
  split at h
  · cases h
  · rename_i hgt
    push Not at hgt
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    intro hp
    have hdiv : ∀ d : ℕ, 2 ≤ d → d ≤ 31 → n % d = 0 → False := by
      intro d hd2 hd31 hm
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hm
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    rcases h with (((((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm)
    · exact hdiv 3 (by omega) (by omega) hm
    · exact hdiv 5 (by omega) (by omega) hm
    · exact hdiv 7 (by omega) (by omega) hm
    · exact hdiv 11 (by omega) (by omega) hm
    · exact hdiv 13 (by omega) (by omega) hm
    · exact hdiv 17 (by omega) (by omega) hm
    · exact hdiv 19 (by omega) (by omega) hm
    · exact hdiv 23 (by omega) (by omega) hm
    · exact hdiv 29 (by omega) (by omega) hm
    · exact hdiv 31 (by omega) (by omega) hm

private lemma sigma_pp_eq_geom' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_pp_mul_sub_one'' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [sigma_pp_eq_geom' hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
  zify [hp1, hpow]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

private lemma sigma_sq_eq {p : ℕ} (hp : p.Prime) : sigma (p ^ 2) = 1 + (p + p * p) := by
  rw [sigma_pp_eq_geom' hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private lemma sigma_pow4_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) := by
  rw [sigma_pp_eq_geom' hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private lemma sigma_pp_gt_sq {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    p * p < sigma (p ^ (r - 1)) := by
  rw [sigma_pp_eq_geom' hp]
  have h0 : 0 ∈ Finset.range (r - 1 + 1) := Finset.mem_range.mpr (by omega)
  have h2 : 2 ∈ Finset.range (r - 1 + 1) := Finset.mem_range.mpr (by omega)
  have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (r - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => p ^ k) hsub
    (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), pow_zero, pow_two] at hsum
  omega

private lemma one_add_pow_of_sq_zero' {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) :
    ∀ j : ℕ, (1 + x) ^ j = 1 + (j : R) * x
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero' hx j]
    push_cast
    have hx2 : x * x = 0 := by simpa [pow_two] using hx
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * (x * x) := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx2, mul_zero, add_zero]

private lemma sigma_pp_fact_r_le_one {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r) :
    (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hr2_dvd : r ^ 2 ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (Nat.pow_dvd_pow r hgt) (Nat.ordProj_dvd (sigma (p ^ (r - 1))) r)
  have hr_dvd_sig : r ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_dvd
  have hr_dvd_sub : r ∣ p - 1 := by
    by_contra hndvd
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_dvd_pow : r ∣ p ^ r - 1 := by
      have hmul := sigma_pp_mul_sub_one'' (e := r - 1) hp
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
      rw [← hmul]
      exact dvd_mul_of_dvd_left hr_dvd_sig (p - 1)
    have hp_pow_zmod : (p : ZMod r) ^ r = 1 := by
      have h1 : ((p ^ r - 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff (p ^ r - 1) r).mpr hr_dvd_pow
      have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.one_lt.le
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
      exact sub_eq_zero.mp h1
    have hp_ne_zero : (p : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
      exact zero_ne_one hp_pow_zmod
    have hp_fermat : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
    set d := orderOf (p : ZMod r)
    have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
    have hd_dvd_r1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have hp1 : (p : ZMod r) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
      have hsub0 : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, hp1, sub_self]
      exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) r).mp hsub0)
    have hd_eq_r : d = r := (hr.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
    rw [hd_eq_r] at hd_dvd_r1
    have hle : r ≤ r - 1 := Nat.le_of_dvd (by omega) hd_dvd_r1
    omega
  obtain ⟨k, hk⟩ := hr_dvd_sub
  have hp_eq : p = 1 + k * r := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [mul_comm] at hk
    omega
  set x : ZMod (r ^ 2) := (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))
  have hr2_z : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (r ^ 2)
  have hx2 : x ^ 2 = 0 := by
    dsimp only [x]
    calc ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) ^ 2
        = (k : ZMod (r ^ 2)) ^ 2 * (r : ZMod (r ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hr2_z, mul_zero]
  have hp_zmod : (p : ZMod (r ^ 2)) = 1 + x := by rw [hp_eq]; push_cast; rfl
  have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [sigma_pp_eq_geom' hp, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    push_cast
    have hterm : ∀ j ∈ Finset.range r, (p : ZMod (r ^ 2)) ^ j = 1 + (j : ZMod (r ^ 2)) * x := by
      intro j _; rw [hp_zmod]; exact one_add_pow_of_sq_zero' hx2 j
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    have hsum_nat : ∑ j ∈ Finset.range r, j = r * ((r - 1) / 2) := by
      have h2 := Finset.sum_range_id_mul_two r
      obtain ⟨t, ht⟩ := hr.odd_of_ne_two (by omega)
      have hdiv : (r - 1) / 2 = t := by omega
      have hmul : r * (r - 1) = (r * t) * 2 := by
        have hsub : r - 1 = 2 * t := by omega
        rw [hsub]; ring
      rw [hdiv]; omega
    rw [show (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2))) =
        ((r * ((r - 1) / 2) : ℕ) : ZMod (r ^ 2)) by rw [← hsum_nat, Nat.cast_sum]]
    dsimp only [x]
    push_cast
    have hzero :
        (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
          ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
      calc (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
              ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)))
          = (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) *
              (r : ZMod (r ^ 2)) ^ 2 := by ring
        _ = 0 := by rw [hr2_z, mul_zero]
    rw [hzero, add_zero]
  have hsig_zero : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hr2_dvd
  rw [hsig_zmod] at hsig_zero
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r (r ^ 2)).mp hsig_zero)
  nlinarith

private lemma powModFast_sound (p r m : ℕ) (hm : 1 < m) :
    powModFast p r m = p ^ r % m := by
  unfold powModFast
  split
  · simp only [nat_mod_eq, nat_mul_eq]
    rw [show p ^ 7 = ((p * p) * p) * ((p * p) * p) * p by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  · simp only [nat_mod_eq, nat_mul_eq]
    rw [show p ^ 11 = (((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p) * p by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  · simp only [nat_mod_eq, nat_mul_eq]
    rw [show p ^ 29 = (((((p * p) * p) * ((p * p) * p)) * p) *
        ((((p * p) * p) * ((p * p) * p)) * p)) *
        (((((p * p) * p) * ((p * p) * p)) * p) *
        ((((p * p) * p) * ((p * p) * p)) * p)) * p by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  · simp only [nat_mod_eq, nat_mul_eq]
    rw [show p ^ 89 =
        (((((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p) *
          (((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p)) *
         ((((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p) *
          (((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p))) *
        (((((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p) *
          (((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p)) *
         ((((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p) *
          (((((p * p) * (p * p)) * p) * (((p * p) * (p * p)) * p)) * p))) * p by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  · simp only [nat_mod_eq, nat_mul_eq]
    rw [show p ^ 113 =
        (((((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)) *
          (((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p))) *
         ((((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)) *
          (((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)))) *
        (((((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)) *
          (((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p))) *
         ((((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)) *
          (((((p * p) * p) * ((p * p) * p)) * p) *
           ((((p * p) * p) * ((p * p) * p)) * p)))) * p by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  · exact modPow_sound p r m hm

private lemma pow_fact_le_of_not_dvd_pow {s q k : ℕ} (hq : q.Prime)
    (hndvd : ¬ (q ^ (k + 1) ∣ s)) : q ^ (s.factorization q) ≤ q ^ k := by
  apply Nat.pow_le_pow_right hq.pos
  by_contra hgt
  push Not at hgt
  exact hndvd (dvd_trans (Nat.pow_dvd_pow q hgt) (Nat.ordProj_dvd s q))

private lemma factorBoundDirect_sound {s q : ℕ} (hq : q.Prime) :
    factorBoundDirect s q = 0 ∨ q ^ (s.factorization q) ≤ factorBoundDirect s q := by
  unfold factorBoundDirect
  simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq]
  by_cases h1 : s % q = 0
  · simp only [beq_iff_eq, h1, ↓reduceIte]
    by_cases h2 : s % (q * q) = 0
    · simp only [h2, ↓reduceIte]
      by_cases h3 : s % (q * q * q) = 0
      · left; simp [h3]
      · right
        simp only [h3, ↓reduceIte]
        have hnd : ¬ (q ^ 3 ∣ s) := fun hd => h3 (by
          rw [show q * q * q = q ^ 3 by ring]
          exact Nat.mod_eq_zero_of_dvd hd)
        simpa [pow_two] using pow_fact_le_of_not_dvd_pow (k := 2) hq hnd
    · right
      simp only [h2, ↓reduceIte]
      have hnd : ¬ (q ^ 2 ∣ s) := fun hd => h2 (by
        rw [show q * q = q ^ 2 by ring]
        exact Nat.mod_eq_zero_of_dvd hd)
      simpa [pow_one] using pow_fact_le_of_not_dvd_pow (k := 1) hq hnd
  · right
    simp only [beq_iff_eq, h1, ↓reduceIte]
    have hnd : ¬ (q ^ 1 ∣ s) := fun hd => h1 (Nat.mod_eq_zero_of_dvd (by simpa using hd))
    simpa [pow_zero] using pow_fact_le_of_not_dvd_pow (k := 0) hq hnd

private lemma not_dvd_sigma_of_pow_mod_ne_one {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hm : 1 < m) (hmod : p ^ r % m ≠ 1) : ¬ (m ∣ sigma (p ^ (r - 1))) := by
  intro hdvd
  have hmul := sigma_pp_mul_sub_one'' (e := r - 1) hp
  rw [Nat.sub_add_cancel hr] at hmul
  have hdvd_pow : m ∣ p ^ r - 1 := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left hdvd (p - 1)
  have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.one_lt.le
  obtain ⟨k, hk⟩ := hdvd_pow
  have heq : p ^ r = m * k + 1 := by omega
  apply hmod
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private lemma factorBoundMod_sound {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r)
    (hq : q.Prime) :
    factorBoundMod p r q = 0 ∨
      q ^ ((sigma (p ^ (r - 1))).factorization q) ≤ factorBoundMod p r q := by
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    have := sigma_pp_gt_sq hp hr3
    omega
  unfold factorBoundMod
  simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq]
  by_cases hmod1 : p % q = 1
  · simp only [beq_iff_eq, hmod1, ↓reduceIte]
    by_cases hqr : q = r
    · right
      simp only [hqr, ↓reduceIte]
      have hle := sigma_pp_fact_r_le_one hp hr hr3
      calc r ^ (sigma (p ^ (r - 1))).factorization r
          ≤ r ^ 1 := Nat.pow_le_pow_right hr.pos hle
        _ = r := pow_one r
    · right
      simp only [hqr, ↓reduceIte]
      haveI : Fact q.Prime := ⟨hq⟩
      have hndvd : ¬ (q ∣ sigma (p ^ (r - 1))) := by
        intro hdvd
        have hp_zmod : (p : ZMod q) = 1 := by
          have hdiv := Nat.div_add_mod p q
          rw [hmod1] at hdiv
          have hcast : ((q * (p / q) + 1 : ℕ) : ZMod q) = (p : ZMod q) := by rw [hdiv]
          push_cast at hcast
          simp only [ZMod.natCast_self, zero_mul, zero_add] at hcast
          exact hcast.symm
        have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod q) = (r : ZMod q) := by
          rw [sigma_pp_eq_geom' hp, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          push_cast
          simp [hp_zmod]
        have hsig_zero : (sigma (p ^ (r - 1)) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
        rw [hsig_zmod] at hsig_zero
        have hq_dvd_r : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsig_zero
        exact hqr ((hr.eq_one_or_self_of_dvd q hq_dvd_r).resolve_left hq.ne_one)
      have hnd : ¬ (q ^ 1 ∣ sigma (p ^ (r - 1))) := by simpa using hndvd
      simpa [pow_zero] using pow_fact_le_of_not_dvd_pow (k := 0) hq hnd
  · simp only [beq_iff_eq, hmod1, ↓reduceIte]
    have hq_gt1 : 1 < q := hq.one_lt
    have hq2_gt1 : 1 < q * q := by nlinarith
    have hq3_gt1 : 1 < q * q * q := by nlinarith
    rw [powModFast_sound p r q hq_gt1]
    by_cases h1 : p ^ r % q = 1
    · simp only [h1, ↓reduceIte]
      rw [powModFast_sound p r (q * q) hq2_gt1]
      by_cases h2 : p ^ r % (q * q) = 1
      · simp only [h2, ↓reduceIte]
        rw [powModFast_sound p r (q * q * q) hq3_gt1]
        by_cases h3 : p ^ r % (q * q * q) = 1
        · left; simp [h3]
        · right
          simp only [h3, ↓reduceIte]
          have hnd : ¬ (q ^ 3 ∣ sigma (p ^ (r - 1))) := by
            rw [show q ^ 3 = q * q * q by ring]
            exact not_dvd_sigma_of_pow_mod_ne_one hp (by omega) hq3_gt1 h3
          simpa [pow_two] using pow_fact_le_of_not_dvd_pow (k := 2) hq hnd
      · right
        simp only [h2, ↓reduceIte]
        have hnd : ¬ (q ^ 2 ∣ sigma (p ^ (r - 1))) := by
          rw [show q ^ 2 = q * q by ring]
          exact not_dvd_sigma_of_pow_mod_ne_one hp (by omega) hq2_gt1 h2
        simpa [pow_one] using pow_fact_le_of_not_dvd_pow (k := 1) hq hnd
    · right
      simp only [h1, ↓reduceIte]
      have hnd : ¬ (q ^ 1 ∣ sigma (p ^ (r - 1))) := by
        simpa [pow_one] using not_dvd_sigma_of_pow_mod_ne_one hp (by omega) hq_gt1 h1
      simpa [pow_zero] using pow_fact_le_of_not_dvd_pow (k := 0) hq hnd

private lemma list_prod_bound_ge_smooth {s : ℕ} {ds : List ℕ} {f : ℕ → ℕ}
    (hs_ne0 : s ≠ 0) (hnodup : ds.Nodup)
    (hs_smooth : ∀ q ∈ s.primeFactors, q ∈ ds)
    (hf : ∀ q ∈ ds, f q = 0 ∨ q ^ (s.factorization q) ≤ f q)
    (hprod_pos : 0 < (ds.map f).prod) :
    s ≤ (ds.map f).prod := by
  have hf_le : ∀ q ∈ ds, q ^ (s.factorization q) ≤ f q := by
    intro q hq
    rcases hf q hq with hf0 | hle
    · exfalso
      have h0 : 0 ∈ ds.map f := List.mem_map.mpr ⟨q, hq, hf0⟩
      have hprod0 : (ds.map f).prod = 0 := List.prod_eq_zero h0
      omega
    · exact hle
  have hsub : s.primeFactors ⊆ ds.toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (hs_smooth q hq)
  have hprod_s : ∏ q ∈ ds.toFinset, q ^ (s.factorization q) = s := by
    have hself := Nat.prod_factorization_pow_eq_self hs_ne0
    conv_rhs => rw [← hself]
    symm
    apply Finset.prod_subset hsub
    intro q _ hq_not
    have h0 : s.factorization q = 0 := by
      by_contra hne
      exact hq_not (Finsupp.mem_support_iff.mpr hne)
    dsimp only
    rw [h0, pow_zero]
  have hlist_eq : ∏ q ∈ ds.toFinset, f q = (ds.map f).prod := by
    rw [List.prod_toFinset _ hnodup]
  rw [← hprod_s, ← hlist_eq]
  apply Finset.prod_le_prod'
  intro q hq
  exact hf_le q (List.mem_toFinset.mp hq)

private lemma stripPrime_dvd (q fuel v : ℕ) : stripPrime q fuel v ∣ v := by
  induction fuel generalizing v with
  | zero => exact dvd_refl v
  | succ fuel ih =>
    unfold stripPrime
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_div_eq]
    split
    · rename_i hm
      simp only [beq_iff_eq] at hm
      exact dvd_trans (ih (v / q)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hm))
    · exact dvd_refl v

private lemma stripList_dvd (ds : List ℕ) (v : ℕ) : stripList ds v ∣ v := by
  induction ds generalizing v with
  | nil => exact dvd_refl v
  | cons q qs ih =>
    unfold stripList
    exact dvd_trans (ih (stripPrime q 150 v)) (stripPrime_dvd q 150 v)

private lemma allNotDvd_sound {ds : List ℕ} {v : ℕ} (h : allNotDvd ds v = true) :
    ∀ q ∈ ds, ¬ (q ∣ v) := by
  induction ds with
  | nil => intro _ hq; cases hq
  | cons q qs ih =>
    unfold allNotDvd at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq, nat_mod_eq] at h
    split at h
    · cases h
    · rename_i hne
      simp only [beq_iff_eq] at hne
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · intro hdvd
        exact hne (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h x hmem

private lemma strip_fallback_sound {s : ℕ} {ds : List ℕ} (hs_ne0 : s ≠ 0)
    (h : (Nat.blt 1 (stripList ds s) && allNotDvd ds (stripList ds s)) = true) :
    ¬ (∀ q ∈ s.primeFactors, q ∈ ds) := by
  intro h_smooth
  simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at h
  rcases h with ⟨hv_gt1, hnotdvd⟩
  set v := stripList ds s
  have hv_dvd : v ∣ s := stripList_dvd ds s
  have hmin_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd_v : v.minFac ∣ v := Nat.minFac_dvd v
  have hmin_dvd_s : v.minFac ∣ s := dvd_trans hmin_dvd_v hv_dvd
  have hmin_mem : v.minFac ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd_s, hs_ne0⟩
  exact allNotDvd_sound hnotdvd v.minFac (h_smooth v.minFac hmin_mem) hmin_dvd_v

private lemma prodFactorBoundMod_eq_list_prod (p r : ℕ) (ds : List ℕ) :
    prodFactorBoundMod p r ds = (ds.map (factorBoundMod p r)).prod := by
  induction ds with
  | nil => rfl
  | cons q qs ih =>
    unfold prodFactorBoundMod
    simp only [nat_mul_eq, List.map_cons, List.prod_cons, ih]

private lemma DForR281_primes {r : ℕ} (hr : r ∈ R281) : ∀ q ∈ DForR281 r, q.Prime := by
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro q hq
     simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       norm_num)

private lemma DForR281_nodup {r : ℕ} (hr : r ∈ R281) : (DForR281 r).Nodup := by
  have hdec : ∀ x ∈ R281, (DForR281 x).Nodup := by decide
  exact hdec r hr

private lemma R281_prime {r : ℕ} (hr : r ∈ R281) : r.Prime := by
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma R281_ge_3 {r : ℕ} (hr : r ∈ R281) : 3 ≤ r := by
  have hdec : ∀ x ∈ R281, 3 ≤ x := by decide
  exact hdec r hr

private lemma checkR3_sound {p : ℕ} (hp : p.Prime) (h : checkR3 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ DForR281 3) := by
  have hs_eq : 1 + (p + p * p) = sigma (p ^ 2) := (sigma_sq_eq hp).symm
  have hs_ne0 : sigma (p ^ 2) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 3); omega
  unfold checkR3 at h
  simp only [Bool.cond_eq_ite, nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  split at h
  · rename_i hbound
    intro h_smooth
    simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hbound
    have hprod_eq :
        factorBoundDirect (sigma (p ^ 2)) 3 *
          (factorBoundDirect (sigma (p ^ 2)) 19 *
          (factorBoundDirect (sigma (p ^ 2)) 43 *
          (factorBoundDirect (sigma (p ^ 2)) 67 *
          (factorBoundDirect (sigma (p ^ 2)) 73 *
          (factorBoundDirect (sigma (p ^ 2)) 97 *
          (factorBoundDirect (sigma (p ^ 2)) 139 *
          (factorBoundDirect (sigma (p ^ 2)) 163 *
          (factorBoundDirect (sigma (p ^ 2)) 193 *
          (factorBoundDirect (sigma (p ^ 2)) 211 *
           factorBoundDirect (sigma (p ^ 2)) 241))))))))) =
        ((DForR281 3).map (factorBoundDirect (sigma (p ^ 2)))).prod := by
      simp [DForR281]
    rw [hprod_eq] at hbound
    have hle := list_prod_bound_ge_smooth hs_ne0
      (DForR281_nodup (by decide : 3 ∈ R281)) h_smooth
      (fun q hq => factorBoundDirect_sound (DForR281_primes (by decide : 3 ∈ R281) q hq))
      hbound.1
    exact absurd hle (not_le.mpr hbound.2)
  · exact strip_fallback_sound hs_ne0 h

private lemma checkR5_sound {p : ℕ} (hp : p.Prime) (h : checkR5 p = true) :
    ¬ (∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ DForR281 5) := by
  have hs_eq : 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) = sigma (p ^ 4) :=
    (sigma_pow4_eq hp).symm
  have hs_ne0 : sigma (p ^ 4) ≠ 0 := by have := sigma_pp_gt_sq hp (by decide : 3 ≤ 5); omega
  unfold checkR5 at h
  simp only [Bool.cond_eq_ite, nat_add_eq, nat_mul_eq] at h
  rw [hs_eq] at h
  split at h
  · rename_i hbound
    intro h_smooth
    simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hbound
    have hprod_eq :
        factorBoundDirect (sigma (p ^ 4)) 11 *
          (factorBoundDirect (sigma (p ^ 4)) 41 *
          (factorBoundDirect (sigma (p ^ 4)) 131 *
          (factorBoundDirect (sigma (p ^ 4)) 211 *
          (factorBoundDirect (sigma (p ^ 4)) 241 *
           factorBoundDirect (sigma (p ^ 4)) 251)))) =
        ((DForR281 5).map (factorBoundDirect (sigma (p ^ 4)))).prod := by
      simp [DForR281]
    rw [hprod_eq] at hbound
    have hle := list_prod_bound_ge_smooth hs_ne0
      (DForR281_nodup (by decide : 5 ∈ R281)) h_smooth
      (fun q hq => factorBoundDirect_sound (DForR281_primes (by decide : 5 ∈ R281) q hq))
      hbound.1
    exact absurd hle (not_le.mpr hbound.2)
  · exact strip_fallback_sound hs_ne0 h

private lemma checkNotSmooth281_sound {p r : ℕ}
    (hp : p.Prime) (hr_mem : r ∈ R281)
    (h : checkNotSmooth281 p r = true) :
    ¬ (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) := by
  have hr_prime : r.Prime := R281_prime hr_mem
  have hr3 : 3 ≤ r := R281_ge_3 hr_mem
  have hs_gt : p * p < sigma (p ^ (r - 1)) := sigma_pp_gt_sq hp hr3
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by omega
  unfold checkNotSmooth281 at h
  split at h
  · exact checkR3_sound hp h
  · exact checkR5_sound hp h
  · simp only [Bool.cond_eq_ite] at h
    split at h
    · rename_i hbound
      intro h_smooth
      simp only [Bool.and_eq_true, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq,
        decide_eq_true_eq] at hbound
      rw [prodFactorBoundMod_eq_list_prod] at hbound
      have hle := list_prod_bound_ge_smooth hs_ne0 (DForR281_nodup hr_mem) h_smooth
        (fun q hq => factorBoundMod_sound hp hr_prime hr3 (DForR281_primes hr_mem q hq))
        hbound.1
      exact absurd (le_trans hle hbound.2) (not_le.mpr hs_gt)
    · have hsig : SigmaSmoothness281.sigmaPP p (Nat.sub r 1) = sigma (p ^ (r - 1)) := by
        dsimp only [SigmaSmoothness281.sigmaPP]
        rw [nat_sub_eq, sigmaPP_eq_sigma hp]
      rw [hsig] at h
      exact strip_fallback_sound hs_ne0 h

private lemma checkPrimeRs_sound {p : ℕ} {rs : List ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R281)
    (h : checkPrimeRs p rs = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons r rs ih =>
    unfold checkPrimeRs at h
    simp only [Bool.cond_eq_ite, nat_beq_eq_beq] at h
    have hr_mem : r ∈ R281 := hrs_sub r (List.mem_cons_self ..)
    by_cases hex : (((p == 7) && (r == 3)) || ((p == 3) && (r == 5))) = true
    · rw [if_pos hex, if_pos rfl] at h
      intro r' hr' hsmooth
      rcases List.mem_cons.mp hr' with rfl | hrest
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        exact hex
      · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
    · rw [if_neg hex] at h
      by_cases hns : checkNotSmooth281 p r = true
      · rw [if_pos hns] at h
        intro r' hr' hsmooth
        rcases List.mem_cons.mp hr' with rfl | hrest
        · exact False.elim (checkNotSmooth281_sound hp hr_mem hns hsmooth)
        · exact ih (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx)) h r' hrest hsmooth
      · rw [if_neg hns] at h
        cases h

private lemma checkOddCandidate_sound {rs : List ℕ} {p : ℕ}
    (hp : p.Prime) (hrs_sub : ∀ r ∈ rs, r ∈ R281)
    (h : checkOddCandidate rs p = true) :
    ∀ r ∈ rs, (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  unfold checkOddCandidate at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i hcomp
    exact False.elim (not_prime_of_isSmallComp31 hcomp hp)
  · exact checkPrimeRs_sound hp hrs_sub h

private lemma checkOddTree_sound {rs : List ℕ} {lo d k : ℕ}
    (h : checkOddTree rs lo d = true) (hk : k < 2 ^ d) :
    checkOddCandidate rs (lo + 2 * k) = true := by
  induction d generalizing lo k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [checkOddTree] using h
  | succ d ih =>
    unfold checkOddTree at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hleft
      by_cases hlt : k < 2 ^ d
      · exact ih hleft hlt
      · have hshift : Nat.shiftLeft 1 (Nat.add d 1) = 2 ^ (d + 1) := by
          simp [Nat.shiftLeft_eq]
        rw [nat_add_eq, hshift] at h
        have hk' : k - 2 ^ d < 2 ^ d := by
          rw [pow_succ] at hk
          omega
        have hres := ih h hk'
        have heq : lo + 2 ^ (d + 1) + 2 * (k - 2 ^ d) = lo + 2 * k := by
          rw [pow_succ]
          omega
        rwa [heq] at hres
    · cases h

private lemma R281_mid_sub : ∀ r ∈ R281_mid, r ∈ R281 := by decide
private lemma R281_high_sub : ∀ r ∈ R281_high, r ∈ R281 := by decide

private lemma mem_R281_mid_of_pcut {r : ℕ} (hr : r ∈ R281) (hge : 65539 < P_cut_281 r) :
    r ∈ R281_mid := by
  have hdec : ∀ x ∈ R281, 65539 < P_cut_281 x → x ∈ R281_mid := by decide
  exact hdec r hr hge

private lemma mem_R281_high_of_pcut {r : ℕ} (hr : r ∈ R281) (hge : 262147 < P_cut_281 r) :
    r ∈ R281_high := by
  have hdec : ∀ x ∈ R281, 262147 < P_cut_281 x → x ∈ R281_high := by decide
  exact hdec r hr hge

private lemma pcut_le_1048579 {r : ℕ} (hr : r ∈ R281) : P_cut_281 r ≤ 1048579 := by
  have hdec : ∀ x ∈ R281, P_cut_281 x ≤ 1048579 := by decide
  exact hdec r hr

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_281 r`,
    parameterized by the verified odd-tree certificates covering `[3, 65539)` (12 buckets),
    `[65539, 262147)` (7 buckets), and `[262147, 1048579)` (3 buckets). -/
theorem sigma_smoothness_281_small_primes_of_cert
    (h_t1_small :
      (checkOddCandidate R281 3 &&
       checkOddCandidate R281 5 &&
       checkOddCandidate R281 7 &&
       checkOddCandidate R281 11 &&
       checkOddCandidate R281 13) = true)
    (h_t1_hi0 : checkOddTree R281 17 11 = true)
    (h_t1_rest1 : checkOddTree R281 4099 11 = true)
    (h_t1_rest2 : checkOddTree R281 8195 12 = true)
    (h_t1_rest3 : checkOddTree R281 16387 13 = true)
    (h_t1_rest4 : checkOddTree R281 32771 14 = true)
    (h_t2a : checkOddTree R281_mid 65539 15 = true)
    (h_t2b : checkOddTree R281_mid 131075 16 = true)
    (h_t3a : checkOddTree R281_high 262147 17 = true)
    (h_t3b : checkOddTree R281_high 524291 18 = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_281 r)
    (hr : r ∈ R281)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.odd_of_ne_two hne2 with ⟨m, hm⟩
    omega
  have hp_le_max : p < 1048579 := lt_of_lt_of_le hp_lt (pcut_le_1048579 hr)
  by_cases h1 : p < 65539
  · have hcand : checkOddCandidate R281 p = true := by
      by_cases hlt17 : p < 17
      · simp only [Bool.and_eq_true] at h_t1_small
        rcases h_t1_small with ⟨⟨⟨⟨h3, h5⟩, h7⟩, h11⟩, h13⟩
        interval_cases p
        · exact h3
        · exact absurd hp (by decide)
        · exact h5
        · exact absurd hp (by decide)
        · exact h7
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact h11
        · exact absurd hp (by decide)
        · exact h13
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      · by_cases h4099 : p < 4099
        · set k := (p - 17) / 2
          have hk_lt : k < 2 ^ 11 := by omega
          have hp_eq : 17 + 2 * k = p := by omega
          rw [← hp_eq]; exact checkOddTree_sound h_t1_hi0 hk_lt
        · by_cases h8195 : p < 8195
          · set k := (p - 4099) / 2
            have hk_lt : k < 2 ^ 11 := by omega
            have hp_eq : 4099 + 2 * k = p := by omega
            rw [← hp_eq]; exact checkOddTree_sound h_t1_rest1 hk_lt
          · by_cases h16387 : p < 16387
            · set k := (p - 8195) / 2
              have hk_lt : k < 2 ^ 12 := by omega
              have hp_eq : 8195 + 2 * k = p := by omega
              rw [← hp_eq]; exact checkOddTree_sound h_t1_rest2 hk_lt
            · by_cases h32771 : p < 32771
              · set k := (p - 16387) / 2
                have hk_lt : k < 2 ^ 13 := by omega
                have hp_eq : 16387 + 2 * k = p := by omega
                rw [← hp_eq]; exact checkOddTree_sound h_t1_rest3 hk_lt
              · set k := (p - 32771) / 2
                have hk_lt : k < 2 ^ 14 := by omega
                have hp_eq : 32771 + 2 * k = p := by omega
                rw [← hp_eq]; exact checkOddTree_sound h_t1_rest4 hk_lt
    exact checkOddCandidate_sound hp (fun _ h => h) hcand r hr h_smooth
  · by_cases h2a : p < 131075
    · have hr_mid : r ∈ R281_mid := mem_R281_mid_of_pcut hr (by omega)
      set k := (p - 65539) / 2
      have hk_lt : k < 2 ^ 15 := by omega
      have hp_eq : 65539 + 2 * k = p := by omega
      have hcand : checkOddCandidate R281_mid p = true := by
        rw [← hp_eq]
        exact checkOddTree_sound h_t2a hk_lt
      exact checkOddCandidate_sound hp R281_mid_sub hcand r hr_mid h_smooth
    · by_cases h2b : p < 262147
      · have hr_mid : r ∈ R281_mid := mem_R281_mid_of_pcut hr (by omega)
        set k := (p - 131075) / 2
        have hk_lt : k < 2 ^ 16 := by omega
        have hp_eq : 131075 + 2 * k = p := by omega
        have hcand : checkOddCandidate R281_mid p = true := by
          rw [← hp_eq]
          exact checkOddTree_sound h_t2b hk_lt
        exact checkOddCandidate_sound hp R281_mid_sub hcand r hr_mid h_smooth
      · have hr_high : r ∈ R281_high := mem_R281_high_of_pcut hr (by omega)
        by_cases h3a : p < 524291
        · set k := (p - 262147) / 2
          have hk_lt : k < 2 ^ 17 := by omega
          have hp_eq : 262147 + 2 * k = p := by omega
          have hcand : checkOddCandidate R281_high p = true := by
            rw [← hp_eq]
            exact checkOddTree_sound h_t3a hk_lt
          exact checkOddCandidate_sound hp R281_high_sub hcand r hr_high h_smooth
        · set k := (p - 524291) / 2
          have hk_lt : k < 2 ^ 18 := by omega
          have hp_eq : 524291 + 2 * k = p := by omega
          have hcand : checkOddCandidate R281_high p = true := by
            rw [← hp_eq]
            exact checkOddTree_sound h_t3b hk_lt
          exact checkOddCandidate_sound hp R281_high_sub hcand r hr_high h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
