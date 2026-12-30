import Quasiperfect.SmoothnessBound.Smooth138

/-!
# Prime-`minFac` Reduction for `P^+(σ(N)) ≥ 281`
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation

/-! ### Generalized Per-Bucket Rankin & Fiber Weierstrass Proof (`P^+(σ(N)) ≥ 281`) -/

open UALBF.QPN.SigmaSmoothness281

def Q281 : List ℕ :=
  [3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137,
   139, 163, 179, 193, 211, 227, 233, 241, 251, 257]

lemma prime_lt_281_mod_8_mem_Q281 {q : ℕ} (hq : q.Prime) (hlt : q < 281)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) : q ∈ Q281 := by
  have hnot_comp : ∀ d : ℕ, 2 ≤ d → d * d ≤ q → q % d ≠ 0 := by
    intro d hd2 hsq hm
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h1 | hself
    · omega
    · nlinarith
  have hq2 : 2 ≤ q := hq.two_le
  have hk_lt : q / 8 < 36 := by omega
  rcases hmod with h1 | h3
  · have hq_eq : q = 8 * (q / 8) + 1 := by omega
    have hdec : ∀ k ∈ List.range 36,
        let x := 8 * k + 1
        x < 281 → 2 ≤ x → (∀ d ∈ List.range 17, 2 ≤ d → d * d ≤ x → x % d ≠ 0) → x ∈ Q281 := by
      decide
    rw [hq_eq]
    exact hdec (q / 8) (List.mem_range.mpr hk_lt) (by omega) (by omega)
      (fun d _ hd2 hsq => by rw [← hq_eq] at hsq ⊢; exact hnot_comp d hd2 hsq)
  · have hq_eq : q = 8 * (q / 8) + 3 := by omega
    have hdec : ∀ k ∈ List.range 36,
        let x := 8 * k + 3
        x < 281 → 2 ≤ x → (∀ d ∈ List.range 17, 2 ≤ d → d * d ≤ x → x % d ≠ 0) → x ∈ Q281 := by
      decide
    rw [hq_eq]
    exact hdec (q / 8) (List.mem_range.mpr hk_lt) (by omega) (by omega)
      (fun d _ hd2 hsq => by rw [← hq_eq] at hsq ⊢; exact hnot_comp d hd2 hsq)

lemma odd_prime_dvd_pred_Q281_mem_R281 {q r : ℕ} (hq : q ∈ Q281)
    (hr : r.Prime) (hr_ne_2 : r ≠ 2) (hdvd : r ∣ q - 1) : r ∈ R281 := by
  -- Note: Fermat prime 257 satisfies 257 - 1 = 2^8, contributing zero odd prime divisors.
  have hq_dvd_M : q - 1 ∣
      2 ^ 8 * (3 ^ 4 * (5 ^ 3 * (7 * (11 * (13 * (17 * (23 * (29 * (41 * (53 * (89 * 113))))))))))) := by
    have hdec : ∀ x ∈ Q281, x - 1 ∣
        2 ^ 8 * (3 ^ 4 * (5 ^ 3 * (7 * (11 * (13 * (17 * (23 * (29 * (41 * (53 * (89 * 113))))))))))) := by
      decide
    exact hdec q hq
  have hr_dvd_M := dvd_trans hdvd hq_dvd_M
  have hr_ndvd_2 : ¬ (r ∣ 2 ^ 8) := fun h => hr_ne_2
    ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
  have hr_dvd_odd := (hr.dvd_mul.mp hr_dvd_M).resolve_left hr_ndvd_2
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr.dvd_mul.mp hr_dvd_odd with h3 | hrest
  · left; exact (Nat.prime_three.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h5 | hrest
  · right; left; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h5)).resolve_left hr.ne_one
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
  rcases hr.dvd_mul.mp hrest with h23 | hrest
  · right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 23).eq_one_or_self_of_dvd r h23).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h29 | hrest
  · right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 29).eq_one_or_self_of_dvd r h29).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h41 | hrest
  · right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 41).eq_one_or_self_of_dvd r h41).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h53 | hrest
  · right; right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 53).eq_one_or_self_of_dvd r h53).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h89 | h113
  · right; right; right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 89).eq_one_or_self_of_dvd r h89).resolve_left hr.ne_one
  · right; right; right; right; right; right; right; right; right; right; right
    exact ((by decide : Nat.Prime 113).eq_one_or_self_of_dvd r h113).resolve_left hr.ne_one

lemma mem_DForR281_of_Q281 {q r : ℕ} (hq : q ∈ Q281) (hr : r ∈ R281)
    (hrel : q = r ∨ r ∣ q - 1) : q ∈ DForR281 r := by
  have hdec : ∀ x ∈ Q281, ∀ y ∈ R281, (x = y ∨ y ∣ x - 1) → x ∈ DForR281 y := by decide
  exact hdec q hq r hr hrel

/-- Prime-`minFac` reduction for 280-smooth `σ(N)`:
    for every `p ∈ N.primeFactors`, letting `r = (N.factorization p + 1).minFac`,
    we have `r.Prime`, `3 ≤ r`, `r ∈ R281`, `σ(p^(r - 1)) ∣ σ(N)`,
    every prime factor of `σ(p^(r - 1))` lies in `DForR281 r`, and `v_r(σ(p^(r - 1))) ≤ 1`. -/
@[ualbf_core_theorem]
theorem prime_minFac_reduction_281 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (hp : p ∈ N.primeFactors) :
    let r := (N.factorization p + 1).minFac
    r.Prime ∧ 3 ≤ r ∧ r ∈ R281 ∧ sigma (p ^ (r - 1)) ∣ sigma N ∧
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) ∧
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  intro r
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := h_odd_N
      obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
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
  have hr_mem_R281 : r ∈ R281 := by
    obtain ⟨t, ht⟩ := hr_prime.odd_of_ne_two hr_ne_2
    obtain ⟨q, hq_prime, hq_dvd_sig_t, _, hq_mod⟩ :=
      zsigmondy_theorem p t hp_prime hp_ge_3 (by omega)
    have hr_sub : r - 1 = 2 * t := by omega
    have hq_dvd_N : q ∣ sigma N := dvd_trans (hr_sub ▸ hq_dvd_sig_t) hsig_r_dvd_N
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_N, hsig_ne0⟩
    have hq_Q281 : q ∈ Q281 :=
      prime_lt_281_mod_8_mem_Q281 hq_prime (h_smooth q hq_mem) (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem)
    have hr_dvd_q1 : r ∣ q - 1 := by
      rw [← ht] at hq_mod
      have hq_ge : 1 ≤ q := hq_prime.one_lt.le
      have hdiv := Nat.div_add_mod q r
      rw [hq_mod] at hdiv
      exact ⟨q / r, by omega⟩
    exact odd_prime_dvd_pred_Q281_mem_R281 hq_Q281 hr_prime hr_ne_2 hr_dvd_q1
  have h_Dr_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sig : q ∣ sigma (p ^ (r - 1)) := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_N : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sig hsig_r_dvd_N, hsig_ne0⟩
    have hq_Q281 : q ∈ Q281 :=
      prime_lt_281_mod_8_mem_Q281 hq_prime (h_smooth q hq_mem_N)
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
          have hmul := sigma_pp_mul_sub_one (e := r - 1) hp_prime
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
    exact mem_DForR281_of_Q281 hq_Q281 hr_mem_R281 hrel
  exact ⟨hr_prime, hr_ge_3, hr_mem_R281, hsig_r_dvd_N, h_Dr_smooth,
    sigma_pp_factorization_r_le_one hp_prime hr_prime hr_ge_3⟩

end UALBF.QPN.SmoothnessBound
