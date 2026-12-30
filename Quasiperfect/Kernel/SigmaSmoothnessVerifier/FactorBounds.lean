import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Basic
import Quasiperfect.Kernel.SigmaSmoothnessCore
/-!
# Soundness of Factor-Bound Primitives for `SigmaSmoothness` Verification

Proves soundness of the pure-kernel compositeness filter (`isSmallComp31`),
unrolled modular exponentiation (`powModFast`), direct and modular smooth-part
factor upper bounds (`factorBoundDirect`, `factorBoundMod`), and the smooth-part
product inequality (`list_prod_bound_ge_smooth`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.SigmaSmoothness281

lemma not_prime_of_isSmallComp31 {n : ℕ} (h : isSmallComp31 n = true) : ¬ n.Prime := by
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

lemma sigma_sq_eq {p : ℕ} (hp : p.Prime) : sigma (p ^ 2) = 1 + (p + p * p) := by
  rw [sigma_pp_eq_geom' hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

lemma sigma_pow4_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = 1 + (p + (p * p + (p * p * p + (p * p) * (p * p)))) := by
  rw [sigma_pp_eq_geom' hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

lemma sigma_pp_gt_sq {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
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

lemma factorBoundDirect_sound {s q : ℕ} (hq : q.Prime) :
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

lemma factorBoundMod_sound {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r)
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

lemma list_prod_bound_ge_smooth {s : ℕ} {ds : List ℕ} {f : ℕ → ℕ}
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

end UALBF.QPN.SigmaSmoothness281Verifier
