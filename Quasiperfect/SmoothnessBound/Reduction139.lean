import Quasiperfect.SmoothnessBound.Smooth18

/-!
# Prime-`minFac` Reduction for `P^+(σ(N)) ≥ 139`
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation

/-! ### Prime-`minFac` Reduction, `3 ∣ N` Coprimality Split, and Rankin Tail Proof (`P^+(σ(N)) ≥ 139`) -/

def Q139 : List ℕ :=
  [3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137]

/-- The 9 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<139}`. -/
def R139 : List ℕ := [3, 5, 7, 11, 13, 17, 29, 41, 53]

/-- The allowed prime factors `D_r = {q ∈ Q_{<139} | q = r ∨ q ≡ 1 (mod r)}`. -/
def DForR (r : ℕ) : List ℕ :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97]
  | 5 => [11, 41, 131]
  | 7 => [43, 113]
  | 11 => [11, 67, 89]
  | 13 => [131]
  | 17 => [17, 137]
  | 29 => [59]
  | 41 => [41, 83]
  | 53 => [107]
  | _ => []

lemma prime_lt_139_mod_8_mem_Q139 {q : ℕ} (hq : q.Prime) (hlt : q < 139)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) : q ∈ Q139 := by
  have hdec : ∀ x < 139, x.Prime → (x % 8 = 1 ∨ x % 8 = 3) → x ∈ Q139 := by decide
  exact hdec q hlt hq hmod

lemma odd_prime_dvd_pred_Q139_mem_R139 {q r : ℕ} (hq : q ∈ Q139)
    (hr : r.Prime) (hr_ne_2 : r ≠ 2) (hdvd : r ∣ q - 1) : r ∈ R139 := by
  have hq_dvd_M : q - 1 ∣ 2 ^ 5 * (3 ^ 2 * (5 * (7 * (11 * (13 * (17 * (29 * (41 * 53)))))))) := by
    have hdec : ∀ x ∈ Q139,
        x - 1 ∣ 2 ^ 5 * (3 ^ 2 * (5 * (7 * (11 * (13 * (17 * (29 * (41 * 53)))))))) := by decide
    exact hdec q hq
  have hr_dvd_M := dvd_trans hdvd hq_dvd_M
  have hr_ndvd_2 : ¬ (r ∣ 2 ^ 5) := fun h => hr_ne_2
    ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
  have hr_dvd_odd := (hr.dvd_mul.mp hr_dvd_M).resolve_left hr_ndvd_2
  simp only [R139, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr.dvd_mul.mp hr_dvd_odd with h3 | hrest
  · left; exact (Nat.prime_three.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h5 | hrest
  · right; left; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd r h5).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h7 | hrest
  · right; right; left; exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd r h7).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h11 | hrest
  · right; right; right; left
    exact ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd r h11).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h13 | hrest
  · right; right; right; right; left
    exact ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd r h13).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h17 | hrest
  · right; right; right; right; right; left
    exact ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd r h17).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h29 | hrest
  · right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 29).eq_one_or_self_of_dvd r h29).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h41 | h53
  · right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 41).eq_one_or_self_of_dvd r h41).resolve_left hr.ne_one
  · right; right; right; right; right; right; right; right
    exact ((by decide : Nat.Prime 53).eq_one_or_self_of_dvd r h53).resolve_left hr.ne_one

lemma mem_DForR_of_Q139 {q r : ℕ} (hq : q ∈ Q139) (hr : r ∈ R139)
    (hrel : q = r ∨ r ∣ q - 1) : q ∈ DForR r := by
  have hdec : ∀ x ∈ Q139, ∀ y ∈ R139, (x = y ∨ y ∣ x - 1) → x ∈ DForR y := by decide
  exact hdec q hq r hr hrel

lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) :
    ∀ j : ℕ, (1 + x) ^ j = 1 + (j : R) * x
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hx j]
    push_cast
    have hx2 : x * x = 0 := by simpa [pow_two] using hx
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * (x * x) := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx2, mul_zero, add_zero]

/-- For any prime `p` and odd prime `r ≥ 3`, `v_r(σ(p^(r - 1))) ≤ 1`. -/
lemma sigma_pp_factorization_r_le_one {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r) :
    (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hsig_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    rw [sigma_pp_eq_geom hp]
    have hpos : 0 < ∑ k ∈ Finset.range (r - 1 + 1), p ^ k :=
      Finset.sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hr2_dvd : r ^ 2 ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (Nat.pow_dvd_pow r hgt) (Nat.ordProj_dvd (sigma (p ^ (r - 1))) r)
  have hr_dvd_sig : r ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_dvd
  -- First show r ∣ p - 1
  have hr_dvd_sub : r ∣ p - 1 := by
    by_contra hndvd
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_dvd_pow : r ∣ p ^ r - 1 := by
      have hmul := sigma_pp_mul_sub_one' (e := r - 1) hp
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
  -- Write p = 1 + k * r and expand σ(p^(r - 1)) in ZMod (r^2)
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
  have hp_zmod : (p : ZMod (r ^ 2)) = 1 + x := by
    rw [hp_eq]
    push_cast
    rfl
  have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [sigma_pp_eq_geom hp, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    push_cast
    have hterm : ∀ j ∈ Finset.range r, (p : ZMod (r ^ 2)) ^ j = 1 + (j : ZMod (r ^ 2)) * x := by
      intro j _
      rw [hp_zmod]
      exact one_add_pow_of_sq_zero hx2 j
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    have hsum_nat : ∑ j ∈ Finset.range r, j = r * ((r - 1) / 2) := by
      have h2 := Finset.sum_range_id_mul_two r
      have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hr_odd
      have hdiv : (r - 1) / 2 = t := by omega
      have hmul : r * (r - 1) = (r * t) * 2 := by
        have hsub : r - 1 = 2 * t := by omega
        rw [hsub]
        ring
      rw [hdiv]
      omega
    have hsum_cast : (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2))) =
        ((r * ((r - 1) / 2) : ℕ) : ZMod (r ^ 2)) := by
      rw [← hsum_nat, Nat.cast_sum]
    rw [hsum_cast]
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
  have hr2_dvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp hsig_zero
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd (by omega) hr2_dvd_r
  nlinarith

/-- Prime-`minFac` reduction for 138-smooth `σ(N)`:
    for every `p ∈ N.primeFactors`, letting `r = (N.factorization p + 1).minFac`,
    we have `r.Prime`, `3 ≤ r`, `r ∈ R(Q_{<139})`, `σ(p^(r - 1)) ∣ σ(N)`,
    every prime factor of `σ(p^(r - 1))` lies in `D_r`, and `v_r(σ(p^(r - 1))) ≤ 1`. -/
@[ualbf_core_theorem]
theorem prime_minFac_reduction_139 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 139)
    (hp : p ∈ N.primeFactors) :
    let r := (N.factorization p + 1).minFac
    r.Prime ∧ 3 ≤ r ∧ r ∈ R139 ∧ sigma (p ^ (r - 1)) ∣ sigma N ∧
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) ∧
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  intro r
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := h_odd_N
      obtain ⟨c, hc⟩ := h2
      omega
    have := hp_prime.two_le
    omega
  have he_even : 2 ∣ N.factorization p := qpn_factorization_even h_qpn p
  have he_ge_2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ N.factorization p + 1 := Nat.minFac_dvd _
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hr_dvd
    obtain ⟨k, hk⟩ := he_even
    obtain ⟨c, hc⟩ := hr_dvd
    omega
  have hr_ge_3 : 3 ≤ r := by
    have := hr_prime.two_le
    omega
  have hsig_r_dvd_e : sigma (p ^ (r - 1)) ∣ sigma (p ^ N.factorization p) := by
    have h := sigma_pp_dvd_sigma_pp_of_dvd hp_prime (a := r) (b := N.factorization p + 1)
      (by omega) (by omega) hr_dvd
    rwa [Nat.add_sub_cancel] at h
  have hsig_e_dvd_N : sigma (p ^ N.factorization p) ∣ sigma N := by
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne']
    exact Finset.dvd_prod_of_mem _ hp
  have hsig_r_dvd_N : sigma (p ^ (r - 1)) ∣ sigma N := dvd_trans hsig_r_dvd_e hsig_e_dvd_N
  have hsig_ne0 : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  -- Apply Zsigmondy to prove r ∈ R139
  have hr_mem_R139 : r ∈ R139 := by
    obtain ⟨t, ht⟩ := hr_prime.odd_of_ne_two hr_ne_2
    obtain ⟨q, hq_prime, hq_dvd_sig_t, _, hq_mod⟩ :=
      zsigmondy_theorem p t hp_prime hp_ge_3 (by omega)
    have hr_sub : r - 1 = 2 * t := by omega
    have hq_dvd_N : q ∣ sigma N := dvd_trans (hr_sub ▸ hq_dvd_sig_t) hsig_r_dvd_N
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_N, hsig_ne0⟩
    have hq_Q139 : q ∈ Q139 :=
      prime_lt_139_mod_8_mem_Q139 hq_prime (h_smooth q hq_mem) (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem)
    have hr_dvd_q1 : r ∣ q - 1 := by
      rw [← ht] at hq_mod
      have hq_ge : 1 ≤ q := hq_prime.one_lt.le
      have hdiv := Nat.div_add_mod q r
      rw [hq_mod] at hdiv
      exact ⟨q / r, by omega⟩
    exact odd_prime_dvd_pred_Q139_mem_R139 hq_Q139 hr_prime hr_ne_2 hr_dvd_q1
  -- Show every prime factor of σ(p^(r - 1)) lies in DForR r
  have h_Dr_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sig : q ∣ sigma (p ^ (r - 1)) := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_N : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sig hsig_r_dvd_N, hsig_ne0⟩
    have hq_Q139 : q ∈ Q139 :=
      prime_lt_139_mod_8_mem_Q139 hq_prime (h_smooth q hq_mem_N)
        (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem_N)
    haveI : Fact q.Prime := ⟨hq_prime⟩
    have hrel : q = r ∨ r ∣ q - 1 := by
      by_cases hq_sub : q ∣ p - 1
      · left
        have hp_zmod : (p : ZMod q) = 1 := by
          have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_sub
          rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod q) = (r : ZMod q) := by
          rw [sigma_pp_eq_geom hp_prime, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          push_cast
          simp [hp_zmod]
        have hsig_zero : (sigma (p ^ (r - 1)) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_sig
        rw [hsig_zmod] at hsig_zero
        have hq_dvd_r : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsig_zero
        exact (hr_prime.eq_one_or_self_of_dvd q hq_dvd_r).resolve_left hq_prime.ne_one
      · right
        have hq_dvd_pow : q ∣ p ^ r - 1 := by
          have hmul := sigma_pp_mul_sub_one' (e := r - 1) hp_prime
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
          rw [← hmul]
          exact dvd_mul_of_dvd_left hq_dvd_sig (p - 1)
        have hp_pow_zmod : (p : ZMod q) ^ r = 1 := by
          have h1 : ((p ^ r - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff (p ^ r - 1) q).mpr hq_dvd_pow
          have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp_prime.one_lt.le
          rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hp_ne_zero : (p : ZMod q) ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
          exact zero_ne_one hp_pow_zmod
        have hp_fermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
        set d := orderOf (p : ZMod q)
        have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
        have hd_dvd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
        have hd_ne_one : d ≠ 1 := by
          intro h1
          have hp1 : (p : ZMod q) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
          have hsub0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one, hp1, sub_self]
          exact hq_sub ((ZMod.natCast_eq_zero_iff (p - 1) q).mp hsub0)
        have hd_eq_r : d = r := (hr_prime.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
        rwa [← hd_eq_r]
    exact mem_DForR_of_Q139 hq_Q139 hr_mem_R139 hrel
  exact ⟨hr_prime, hr_ge_3, hr_mem_R139, hsig_r_dvd_N, h_Dr_smooth,
    sigma_pp_factorization_r_le_one hp_prime hr_prime hr_ge_3⟩


end UALBF.QPN.SmoothnessBound
