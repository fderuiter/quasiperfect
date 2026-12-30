import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.Ljunggren.OddExponent

/-!
# Fermat's Infinite Descent on `u^4 - v^4 = w^2`

Pure Layer 1 formalization of Fermat's infinite descent showing that `u^4 - v^4 = w^2`
has no positive integer solutions, and the immediate corollary `X^4 + 1 = 2 Z^2 → X = 1`.
-/

namespace NumberTheory.Ljunggren

lemma isSquare_of_mul_coprime_right {A B : ℕ} (hcop : Nat.Coprime A B)
    (hsq : IsSquare (A * B)) : IsSquare B := by
  rw [mul_comm] at hsq
  exact isSquare_left_of_mul_coprime hcop.symm hsq

lemma even_of_two_dvd_mul_self {a : ℕ} (h : 2 ∣ a * a) : Even a :=
  even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp h).elim id id)

/-- Helper for Case 1 of Fermat's descent: given `u, v, w > 0` with `gcd(u, v) = 1`, `u` odd,
    `v` even, and `u^4 = v^4 + w^2`, construct a strictly smaller solution `c < u`. -/
private lemma fermat_descent_odd_even {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hcop_uv : Nat.Coprime u v) (hu_odd : Odd u) (hv_even : Even v)
    (heq : u ^ 4 = v ^ 4 + w ^ 2) :
    ∃ c d b : ℕ, c < u ∧ 0 < c ∧ 0 < d ∧ 0 < b ∧ c ^ 4 = d ^ 4 + b ^ 2 := by
  obtain ⟨u', hu'⟩ := hu_odd
  obtain ⟨v', hv'⟩ := hv_even
  have heqZ : (u : ℤ) ^ 4 = (v : ℤ) ^ 4 + (w : ℤ) ^ 2 := by exact_mod_cast heq
  have hpyth : PythagoreanTriple (v ^ 2 : ℤ) (w : ℤ) (u ^ 2 : ℤ) := by
    unfold PythagoreanTriple; linear_combination -heqZ
  have hcop_vw : Int.gcd (v ^ 2 : ℤ) (w : ℤ) = 1 := by
    change Nat.gcd (v ^ 2) w = 1
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqv : q ∣ v ^ 2 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqw : q ∣ w := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqu4 : q ∣ u ^ 4 := by
      rw [heq]; exact dvd_add (dvd_trans hqv ⟨v ^ 2, by ring⟩) (dvd_trans hqw ⟨w, by ring⟩)
    exact hq.not_dvd_one (by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd (hq.dvd_of_dvd_pow hqu4) (hq.dvd_of_dvd_pow hqv))
  obtain ⟨m, n, hmn_eq, hmn_cop⟩ := PythagoreanTriple.isPrimitiveClassified_of_coprime hpyth hcop_vw
  have hmn_branch : (v ^ 2 : ℤ) = 2 * m * n ∧ (u ^ 2 : ℤ) = m ^ 2 + n ^ 2 := by
    rcases hmn_eq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have hv4 : (v : ℤ) ^ 4 % 4 = 0 := by rw [hv']; push_cast; ring_nf; omega
      have hw2 : (w : ℤ) ^ 2 % 4 = 0 := by rw [h2]; ring_nf; omega
      have hu4 : (u : ℤ) ^ 4 % 4 = 1 := by
        rw [hu']; push_cast
        have : (2 * (u' : ℤ) + 1) ^ 4 = 4 * (4 * (u' : ℤ) ^ 4 + 8 * (u' : ℤ) ^ 3 + 6 * (u' : ℤ) ^ 2 + 2 * (u' : ℤ)) + 1 := by ring
        rw [this]; omega
      omega
    · have hu2 : (u ^ 2 : ℤ) = m ^ 2 + n ^ 2 := by
        have hsq : (u ^ 2 : ℤ) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
          have hv2 : (v : ℤ) ^ 4 = ((v ^ 2 : ℤ)) ^ 2 := by ring
          rw [hv2, h1, h2] at heqZ; linear_combination heqZ
        have hu_pos : (0 : ℤ) < (u ^ 2 : ℤ) := by positivity
        have hmn_pos : (0 : ℤ) ≤ m ^ 2 + n ^ 2 := by positivity
        nlinarith
      exact ⟨h1, hu2⟩
  obtain ⟨hv2_eq, hu2_eq⟩ := hmn_branch
  set r := m.natAbs
  set s := n.natAbs
  have hrs_cop : Nat.Coprime r s := hmn_cop.1
  have hv2_nat : v ^ 2 = 2 * r * s := by
    have := congr_arg Int.natAbs hv2_eq
    simpa [Int.natAbs_mul, Int.natAbs_pow, r, s, mul_assoc] using this
  have hu2_nat : u ^ 2 = r ^ 2 + s ^ 2 := by
    have hr2 : (r : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
    have hs2 : (s : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
    have : ((u ^ 2 : ℕ) : ℤ) = ((r ^ 2 + s ^ 2 : ℕ) : ℤ) := by push_cast; rw [hr2, hs2]; exact hu2_eq
    exact_mod_cast this
  have hr_pos : 0 < r := by nlinarith
  have hs_pos : 0 < s := by nlinarith
  have h2rs_sq : IsSquare (2 * r * s) := ⟨v, by rw [← sq, hv2_nat]⟩
  have hpair : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime (2 * a ^ 2) (b ^ 2) ∧
      u ^ 2 = (2 * a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by
    rcases Nat.even_or_odd r with ⟨r', hr'⟩ | hr_odd
    · have hs_odd : Odd s := by
        rcases Nat.even_or_odd s with ⟨s', hs'⟩ | ho
        · exfalso; have : 2 ∣ Nat.gcd r s := Nat.dvd_gcd ⟨r', by omega⟩ ⟨s', by omega⟩
          rw [hrs_cop.gcd_eq_one] at this; omega
        · exact ho
      have hcop_2r_s : Nat.Coprime (2 * r) s :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by obtain ⟨k, hk⟩ := hs_odd; omega)).mul_left hrs_cop
      obtain ⟨a2, ha2⟩ := isSquare_left_of_mul_coprime hcop_2r_s h2rs_sq
      obtain ⟨b, hb⟩ := isSquare_of_mul_coprime_right hcop_2r_s h2rs_sq
      obtain ⟨a, ha⟩ := even_of_two_dvd_mul_self (a := a2) ⟨r, by linarith⟩
      have hr_eq : r = 2 * a ^ 2 := by
        have h4 : 2 * r = 4 * a ^ 2 := by rw [ha2, ha]; ring
        omega
      have hs_eq : s = b ^ 2 := by rw [hb, sq]
      have ha_pos : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        subst this; simp at hr_eq; omega
      have hb_pos : 0 < b := by
        by_contra h0; have : b = 0 := by omega
        subst this; simp at hs_eq; omega
      refine ⟨a, b, ha_pos, hb_pos, by rwa [← hr_eq, ← hs_eq], by rw [hu2_nat, hr_eq, hs_eq]⟩
    · have hcop_r_2s : Nat.Coprime r (2 * s) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by obtain ⟨k, hk⟩ := hr_odd; omega)).symm.mul_right hrs_cop
      have hsq' : IsSquare (r * (2 * s)) := by rwa [show 2 * r * s = r * (2 * s) by ring] at h2rs_sq
      obtain ⟨b, hb⟩ := isSquare_left_of_mul_coprime hcop_r_2s hsq'
      obtain ⟨a2, ha2⟩ := isSquare_of_mul_coprime_right hcop_r_2s hsq'
      obtain ⟨a, ha⟩ := even_of_two_dvd_mul_self (a := a2) ⟨s, by linarith⟩
      have hs_eq : s = 2 * a ^ 2 := by
        have h4 : 2 * s = 4 * a ^ 2 := by rw [ha2, ha]; ring
        omega
      have hr_eq : r = b ^ 2 := by rw [hb, sq]
      have ha_pos : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        subst this; simp at hs_eq; omega
      have hb_pos : 0 < b := by
        by_contra h0; have : b = 0 := by omega
        subst this; simp at hr_eq; omega
      refine ⟨a, b, ha_pos, hb_pos, by rw [← hs_eq, ← hr_eq]; exact hrs_cop.symm, by rw [hu2_nat, hr_eq, hs_eq]; ring⟩
  obtain ⟨a, b, ha_pos, hb_pos, hab_cop, hu2_ab⟩ := hpair
  have hu2_abZ : (u : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2) ^ 2 + ((b : ℤ) ^ 2) ^ 2 := by exact_mod_cast hu2_ab
  have hpyth2 : PythagoreanTriple (2 * a ^ 2 : ℤ) (b ^ 2 : ℤ) (u : ℤ) := by
    unfold PythagoreanTriple; linear_combination -hu2_abZ
  obtain ⟨p, q, hpq_eq, hpq_cop⟩ := PythagoreanTriple.isPrimitiveClassified_of_coprime hpyth2 (by exact hab_cop)
  have hpq_branch : (2 * a ^ 2 : ℤ) = 2 * p * q ∧ (b ^ 2 : ℤ) = p ^ 2 - q ^ 2 ∧
      (u : ℤ) = p ^ 2 + q ^ 2 := by
    rcases hpq_eq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have hb_even : 2 ∣ b ^ 2 := by
        have h2Z : (2 : ℤ) ∣ (b ^ 2 : ℤ) := ⟨p * q, by linarith⟩
        exact_mod_cast h2Z
      have h2g : 2 ∣ Nat.gcd (2 * a ^ 2) (b ^ 2) := Nat.dvd_gcd ⟨a ^ 2, by ring⟩ hb_even
      rw [hab_cop.gcd_eq_one] at h2g; omega
    · have hu_eq : (u : ℤ) = p ^ 2 + q ^ 2 := by
        have hsq : (u : ℤ) ^ 2 = (p ^ 2 + q ^ 2) ^ 2 := by rw [h1, h2] at hu2_abZ; linear_combination hu2_abZ
        exact (sq_eq_sq₀ (by positivity : (0 : ℤ) ≤ u) (by positivity : (0 : ℤ) ≤ p ^ 2 + q ^ 2)).mp hsq
      exact ⟨h1, h2, hu_eq⟩
  obtain ⟨ha2_eq, hb2_eq, hu_pq⟩ := hpq_branch
  set P := p.natAbs
  set Q := q.natAbs
  have hPQ_cop : Nat.Coprime P Q := hpq_cop.1
  have ha2_nat : a ^ 2 = P * Q := by
    have h1 : (a ^ 2 : ℤ) = p * q := by linarith
    have := congr_arg Int.natAbs h1
    simpa [Int.natAbs_mul, Int.natAbs_pow, P, Q] using this
  obtain ⟨c, hc⟩ := isSquare_left_of_mul_coprime hPQ_cop ⟨a, by rw [← sq, ha2_nat]⟩
  obtain ⟨d, hd⟩ := isSquare_of_mul_coprime_right hPQ_cop ⟨a, by rw [← sq, ha2_nat]⟩
  have hP_eq : P = c ^ 2 := by rw [hc, sq]
  have hQ_eq : Q = d ^ 2 := by rw [hd, sq]
  have hP_pos : 0 < P := by
    by_contra h0; have hP0 : P = 0 := by omega
    rw [hP0, zero_mul] at ha2_nat
    have : a = 0 := by simpa using ha2_nat
    omega
  have hQ_pos : 0 < Q := by
    by_contra h0; have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at ha2_nat
    have : a = 0 := by simpa using ha2_nat
    omega
  have hc_pos : 0 < c := by
    by_contra h0; have hc0 : c = 0 := by omega
    rw [hc0] at hP_eq; simp at hP_eq; omega
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0] at hQ_eq; simp at hQ_eq; omega
  have hP2 : (P : ℤ) ^ 2 = p ^ 2 := Int.natAbs_sq p
  have hQ2 : (Q : ℤ) ^ 2 = q ^ 2 := Int.natAbs_sq q
  have hc2Z : (c : ℤ) ^ 2 = (P : ℤ) := by exact_mod_cast hP_eq.symm
  have hd2Z : (d : ℤ) ^ 2 = (Q : ℤ) := by exact_mod_cast hQ_eq.symm
  have hc4_eq : c ^ 4 = d ^ 4 + b ^ 2 := by
    have hZ : (c : ℤ) ^ 4 = (d : ℤ) ^ 4 + (b : ℤ) ^ 2 := by
      have h1 : (c : ℤ) ^ 4 = p ^ 2 := by rw [← hP2, ← hc2Z]; ring
      have h2 : (d : ℤ) ^ 4 = q ^ 2 := by rw [← hQ2, ← hd2Z]; ring
      linarith
    exact_mod_cast hZ
  have hc_lt_u : c < u := by
    have hu_nat : u = c ^ 4 + d ^ 4 := by
      have hZ : (u : ℤ) = (c : ℤ) ^ 4 + (d : ℤ) ^ 4 := by
        rw [hu_pq, ← hP2, ← hQ2, ← hc2Z, ← hd2Z]; ring
      exact_mod_cast hZ
    have h1 : c ≤ c ^ 4 := le_self_pow₀ (by omega) (by decide)
    have h2 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d hd_pos
    omega
  exact ⟨c, d, b, hc_lt_u, hc_pos, hd_pos, hb_pos, hc4_eq⟩

/-- Fermat's infinite descent: there are no positive integers `u, v, w` with `u^4 - v^4 = w^2`. -/
@[ualbf_core_theorem]
theorem fermat_pow_four_sub_pow_four_ne_sq :
    ∀ (u v w : ℕ), 0 < u → 0 < v → 0 < w → u ^ 4 ≠ v ^ 4 + w ^ 2 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v w hu hv hw heq
    set g := Nat.gcd u v
    by_cases hg1 : g = 1
    · have hcop_uv : Nat.Coprime u v := hg1
      rcases Nat.even_or_odd u with ⟨u', hu'⟩ | hu_odd
      · have hv_odd : Odd v := by
          rcases Nat.even_or_odd v with ⟨v', hv'⟩ | hodd
          · exfalso; have h2g : 2 ∣ g := Nat.dvd_gcd ⟨u', by omega⟩ ⟨v', by omega⟩; omega
          · exact hodd
        obtain ⟨v', hv'⟩ := hv_odd
        have hmod4 : w ^ 2 % 4 = 3 := by
          have h1 : (u ^ 4) % 4 = 0 := by rw [hu']; ring_nf; omega
          have h2 : (v ^ 4) % 4 = 1 := by
            rw [hv']
            have : (2 * v' + 1) ^ 4 = 4 * (4 * v' ^ 4 + 8 * v' ^ 3 + 6 * v' ^ 2 + 2 * v') + 1 := by ring
            rw [this]; omega
          omega
        have hw_cases : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
        rcases hw_cases with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hmod4; norm_num at hmod4)
      · rcases Nat.even_or_odd v with hv_even | ⟨v', hv'⟩
        · obtain ⟨c, d, b, hlt, hc, hd, hb, hceq⟩ :=
            fermat_descent_odd_even hu hv hw hcop_uv hu_odd hv_even heq
          exact ih c hlt d b hc hd hb hceq
        · obtain ⟨u', hu'⟩ := hu_odd
          have hu2_gt_v2 : v ^ 2 < u ^ 2 := by nlinarith
          have hadd_even : Even (u ^ 2 + v ^ 2) := by
            rw [hu', hv']; refine ⟨2 * u' ^ 2 + 2 * u' + 2 * v' ^ 2 + 2 * v' + 1, ?_⟩; ring
          have hsub_even : Even (u ^ 2 - v ^ 2) := by
            obtain ⟨k, hk⟩ := hadd_even
            have : (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) = 2 * v ^ 2 := by omega
            refine ⟨(u ^ 2 - v ^ 2) / 2, ?_⟩; omega
          obtain ⟨A, hA⟩ := hadd_even
          obtain ⟨B, hB⟩ := hsub_even
          have hA_eq : u ^ 2 + v ^ 2 = 2 * A := by omega
          have hB_eq : u ^ 2 - v ^ 2 = 2 * B := by omega
          have hprod_w : (u ^ 2 + v ^ 2) * (u ^ 2 - v ^ 2) = w ^ 2 := by
            have heqZ : (u : ℤ) ^ 4 = (v : ℤ) ^ 4 + (w : ℤ) ^ 2 := by exact_mod_cast heq
            zify [le_of_lt hu2_gt_v2]; linear_combination heqZ
          obtain ⟨w', hw'⟩ := even_of_two_dvd_mul_self (a := w) ⟨B * (u ^ 2 + v ^ 2), by rw [← sq, ← hprod_w, hB_eq]; ring⟩
          have hAB_sq : A * B = w' ^ 2 := by rw [hA_eq, hB_eq, hw'] at hprod_w; linarith
          have hcop_AB : Nat.Coprime A B := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
            have hqA : q ∣ A := dvd_trans hqd (Nat.gcd_dvd_left _ _)
            have hqB : q ∣ B := dvd_trans hqd (Nat.gcd_dvd_right _ _)
            have hqu2 : q ∣ u ^ 2 := by rw [show u ^ 2 = A + B by omega]; exact dvd_add hqA hqB
            have hqv2 : q ∣ v ^ 2 := by rw [show v ^ 2 = A - B by omega]; exact Nat.dvd_sub hqA hqB
            exact hq.not_dvd_one (by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd (hq.dvd_of_dvd_pow hqu2) (hq.dvd_of_dvd_pow hqv2))
          obtain ⟨r, hr⟩ := isSquare_left_of_mul_coprime hcop_AB ⟨w', by rw [← sq, hAB_sq]⟩
          obtain ⟨s, hs⟩ := isSquare_of_mul_coprime_right hcop_AB ⟨w', by rw [← sq, hAB_sq]⟩
          have hr_eq : A = r ^ 2 := by rw [hr, sq]
          have hs_eq : B = s ^ 2 := by rw [hs, sq]
          have hA_pos : 0 < A := by omega
          have hB_pos : 0 < B := by omega
          have hr_pos : 0 < r := by
            by_contra h0; have : r = 0 := by omega
            subst this; simp at hr_eq; omega
          have hs_pos : 0 < s := by
            by_contra h0; have : s = 0 := by omega
            subst this; simp at hs_eq; omega
          have hu2_rs : u ^ 2 = r ^ 2 + s ^ 2 := by omega
          have hv2_rs : v ^ 2 = r ^ 2 - s ^ 2 := by omega
          have hr4_eq : r ^ 4 = s ^ 4 + (u * v) ^ 2 := by
            have h1 : s ^ 2 ≤ r ^ 2 := by omega
            have hu2Z : (u : ℤ) ^ 2 = (r : ℤ) ^ 2 + (s : ℤ) ^ 2 := by exact_mod_cast hu2_rs
            have hv2Z : (v : ℤ) ^ 2 = (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
              have : v ^ 2 + s ^ 2 = r ^ 2 := by omega
              have hZ : (v : ℤ) ^ 2 + (s : ℤ) ^ 2 = (r : ℤ) ^ 2 := by exact_mod_cast this
              linarith
            have hdiff : (r : ℤ) ^ 4 - (s : ℤ) ^ 4 = ((u : ℤ) * (v : ℤ)) ^ 2 := by
              calc (r : ℤ) ^ 4 - (s : ℤ) ^ 4 = ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) * ((r : ℤ) ^ 2 - (s : ℤ) ^ 2) := by ring
                _ = (u : ℤ) ^ 2 * (v : ℤ) ^ 2 := by rw [← hu2Z, ← hv2Z]
                _ = ((u : ℤ) * (v : ℤ)) ^ 2 := by ring
            have hZ : (r : ℤ) ^ 4 = (s : ℤ) ^ 4 + ((u : ℤ) * (v : ℤ)) ^ 2 := by linarith
            exact_mod_cast hZ
          have hr_lt_u : r < u := by
            have hs2_pos : 0 < s ^ 2 := by positivity
            have hsq_lt : r ^ 2 < u ^ 2 := by omega
            by_contra hle
            have hge : u ≤ r := by omega
            have : u ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hge 2
            omega
          exact ih r hr_lt_u s (u * v) hr_pos hs_pos (Nat.mul_pos hu hv) hr4_eq
    · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
      obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u v
      obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right u v
      have hg2_dvd_w : g ^ 2 ∣ w := by
        have hg4 : (g ^ 2) ^ 2 ∣ w ^ 2 := by
          refine ⟨u' ^ 4 - v' ^ 4, ?_⟩
          have h1 : w ^ 2 = g ^ 4 * u' ^ 4 - g ^ 4 * v' ^ 4 := by
            have : u ^ 4 = g ^ 4 * u' ^ 4 := by rw [hu']; ring
            have : v ^ 4 = g ^ 4 * v' ^ 4 := by rw [hv']; ring
            omega
          rw [h1, ← Nat.mul_sub_left_distrib]; ring
        exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg4
      obtain ⟨w', hw'⟩ := hg2_dvd_w
      have hg2 : 2 ≤ g := by omega
      have hu'_eq : u = g * u' := hu'
      have hu'_pos : 0 < u' := by nlinarith
      have hu'_lt : u' < u := by nlinarith
      have hv'_pos : 0 < v' := by have : v = g * v' := hv'; nlinarith
      have hw'_pos : 0 < w' := by
        by_contra h0; have hw0 : w' = 0 := by omega
        rw [hw0, mul_zero] at hw'; omega
      have heq' : u' ^ 4 = v' ^ 4 + w' ^ 2 := by
        have h1 : g ^ 4 * u' ^ 4 = g ^ 4 * (v' ^ 4 + w' ^ 2) := by
          calc g ^ 4 * u' ^ 4 = u ^ 4 := by rw [hu']; ring
            _ = v ^ 4 + w ^ 2 := heq
            _ = g ^ 4 * (v' ^ 4 + w' ^ 2) := by rw [hv', hw']; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 4) h1
      exact ih u' hu'_lt v' w' hu'_pos hv'_pos hw'_pos heq'

/-- Corollary: for `X ≥ 1` and `Z ≥ 1`, `X^4 + 1 = 2 * Z^2` implies `X = 1`. -/
theorem pow_four_add_one_eq_two_sq_imp_one {X Z : ℕ} (hX : 1 ≤ X) (hZ : 1 ≤ Z)
    (heq : X ^ 4 + 1 = 2 * Z ^ 2) : X = 1 := by
  by_contra hne
  have hX2 : 2 ≤ X := by omega
  have hX_odd : Odd X := by
    rcases Nat.even_or_odd X with ⟨k, hk⟩ | ho
    · exfalso
      have hmod : (X ^ 4 + 1) % 2 = 1 := by rw [hk]; ring_nf; omega
      omega
    · exact ho
  obtain ⟨k, hk⟩ := hX_odd
  have hA_even : 2 ∣ X ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by rw [hk]; ring⟩
  have hB_even : 2 ∣ X ^ 2 - 1 := by
    refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
    have : X ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by rw [hk]; ring
    omega
  obtain ⟨A, hA⟩ := hA_even
  obtain ⟨B, hB⟩ := hB_even
  have hX2_ge4 : 4 ≤ X ^ 2 := by nlinarith
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hA4_eq : A ^ 4 = B ^ 4 + (Z * X) ^ 2 := by
    have hAZ : 2 * (A : ℤ) = (X : ℤ) ^ 2 + 1 := by exact_mod_cast hA.symm
    have hBZ : 2 * (B : ℤ) = (X : ℤ) ^ 2 - 1 := by
      have : 2 * B + 1 = X ^ 2 := by omega
      have hZ1 : (2 * B + 1 : ℤ) = (X ^ 2 : ℤ) := by exact_mod_cast this
      linarith
    have heqZ : (X : ℤ) ^ 4 + 1 = 2 * (Z : ℤ) ^ 2 := by exact_mod_cast heq
    have h1 : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = (Z : ℤ) ^ 2 := by nlinarith
    have h2 : (A : ℤ) ^ 2 - (B : ℤ) ^ 2 = (X : ℤ) ^ 2 := by nlinarith
    have h3 : (A : ℤ) ^ 4 = (B : ℤ) ^ 4 + ((Z : ℤ) * (X : ℤ)) ^ 2 := by nlinarith
    exact_mod_cast h3
  exact fermat_pow_four_sub_pow_four_ne_sq A B (Z * X) hA_pos hB_pos (Nat.mul_pos hZ hX) hA4_eq

end NumberTheory.Ljunggren
