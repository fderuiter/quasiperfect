import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import NumberTheory.BHV.CyclotomicFactor
import NumberTheory.BHV.SplitReal

/-!
# General Primitivity Theorem for Lucas Cyclotomic Factors

For an arbitrary coprime Lucas pair `(P, Q) ∈ ℤ²` with `D = P² - 4Q ≠ 0`, we prove:
1. `not_dvd_Q_of_dvd_lucasU`: prime `q ∣ U_g(P, Q)` implies `q ∤ Q`.
2. `lucasU_zmod_of_dvd_disc`: if `q ∣ D` and `q ∤ B`, then `U_m(A, B) ≡ m * r^(m-1) (mod q)`.
3. `not_dvd_disc_of_dvd_lucasCyclotomic`: prime `q ∣ Φ_n*(P, Q)` with `q ∤ n` implies `q ∤ D`.
4. `isPrimitive_of_dvd_lucasCyclotomic_not_dvd`: prime `q ∣ Φ_n*(P, Q)` with `q ∤ n`
   implies `IsPrimitivePrimeDivisor P Q n q`.
-/

namespace NumberTheory.BHV

open Polynomial

/-- If `IsCoprime P Q`, `q` is prime, and `q ∣ U_g(P, Q)` for `g ≥ 1`, then `q ∤ Q`. -/
lemma not_dvd_Q_of_dvd_lucasU {P Q : ℤ} (hcop : IsCoprime P Q) {g q : ℕ}
    (hg : 1 ≤ g) (hq : q.Prime) (hq_dvd : (q : ℤ) ∣ lucasU P Q g) : ¬ ((q : ℤ) ∣ Q) := by
  intro hqQ
  have hU_mod : ∀ j, 1 ≤ j → (q : ℤ) ∣ lucasU P Q j - P ^ (j - 1) := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => omega
      | 1 => simp [lucasU]
      | j + 2 =>
        simp only [lucasU]
        have h1 := ih (j + 1) (by omega) (by omega)
        rw [show j + 1 - 1 = j by omega] at h1
        rw [show j + 2 - 1 = j + 1 by omega]
        have : P * lucasU P Q (j + 1) - Q * lucasU P Q j - P ^ (j + 1) =
            P * (lucasU P Q (j + 1) - P ^ j) - Q * lucasU P Q j := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right h1 P) (dvd_mul_of_dvd_left hqQ _)
  have hqP_pow : (q : ℤ) ∣ P ^ (g - 1) := by
    have h1 := hU_mod g hg
    have : P ^ (g - 1) = lucasU P Q g - (lucasU P Q g - P ^ (g - 1)) := by ring
    rw [this]; exact dvd_sub hq_dvd h1
  have hqP : (q : ℤ) ∣ P := by
    rcases eq_or_ne g 1 with rfl | hg1
    · simp [lucasU] at hq_dvd; exact absurd (Int.ofNat_dvd.mp hq_dvd) hq.not_dvd_one
    · exact Int.ofNat_dvd_left.mpr
        (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hqP_pow))
  obtain ⟨u, v, huv⟩ := hcop
  have hq1 : (q : ℤ) ∣ 1 := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqP u) (dvd_mul_of_dvd_right hqQ v)
  exact hq.not_dvd_one (Int.ofNat_dvd.mp hq1)

/-- If `q` is prime, `q ∣ lucasDisc A B`, and `q ∤ B`, then in `ZMod q` there exists `r ≠ 0`
    with `r + r = A` and `r * r = B`, and `lucasU A B m ≡ m * r^(m-1) (mod q)`. -/
lemma lucasU_zmod_of_dvd_disc {A B : ℤ} {q : ℕ} (hq : q.Prime)
    (hqD : (q : ℤ) ∣ lucasDisc A B) (hqB : ¬ ((q : ℤ) ∣ B)) :
    ∃ r : ZMod q, r ≠ 0 ∧ r + r = (A : ZMod q) ∧ r * r = (B : ZMod q) ∧
      ∀ m : ℕ, (lucasU A B m : ZMod q) = (m : ZMod q) * r ^ (m - 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hU_deg : ∀ (r : ZMod q), r + r = (A : ZMod q) → r * r = (B : ZMod q) →
      ∀ m : ℕ, (lucasU A B m : ZMod q) = (m : ZMod q) * r ^ (m - 1) := by
    intro r hs hp m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => simp [lucasU]
      | 1 => simp [lucasU]
      | m + 2 =>
        simp only [lucasU, Int.cast_sub, Int.cast_mul, ih (m + 1) (by omega), ih m (by omega), ← hs, ← hp]
        cases m with
        | zero => simp; ring
        | succ m' =>
          rw [show m' + 1 + 2 - 1 = m' + 2 by omega, show m' + 1 + 1 - 1 = m' + 1 by omega,
              show m' + 1 - 1 = m' by omega]
          push_cast; ring
  have hBne : (B : ZMod q) ≠ 0 := fun h0 => hqB ((ZMod.intCast_zmod_eq_zero_iff_dvd B q).mp h0)
  by_cases hq2 : q = 2
  · subst hq2
    have h2A : (2 : ℤ) ∣ A := by
      obtain ⟨c, hc⟩ := hqD; unfold lucasDisc at hc; push_cast at hc
      have hsq : (2 : ℤ) ∣ A ^ 2 := ⟨c + 2 * B, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow hsq
    have hA0 : (A : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mpr h2A
    have hB1 : (B : ZMod 2) = 1 := by
      have hval := (B : ZMod 2).val_lt
      have hne0 : (B : ZMod 2).val ≠ 0 := fun h0 => hBne (by rw [← ZMod.natCast_zmod_val (B : ZMod 2), h0]; simp)
      have hval1 : (B : ZMod 2).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (B : ZMod 2), hval1]; simp
    have h11 : (1 : ZMod 2) + 1 = (A : ZMod 2) := by rw [hA0]; rfl
    have h1m : (1 : ZMod 2) * 1 = (B : ZMod 2) := by rw [hB1, mul_one]
    exact ⟨1, one_ne_zero, h11, h1m, hU_deg 1 h11 h1m⟩
  · have h2ne : (2 : ZMod q) ≠ 0 := fun h0 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)))
    set r : ZMod q := (A : ZMod q) * (2 : ZMod q)⁻¹
    have hs : r + r = (A : ZMod q) := by
      dsimp only [r]; rw [← two_mul, mul_comm (2 : ZMod q), mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    have hD0 : (A : ZMod q) ^ 2 - 4 * (B : ZMod q) = 0 := by
      have h0 : ((lucasDisc A B : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqD
      unfold lucasDisc at h0; push_cast at h0; exact h0
    have hp : r * r = (B : ZMod q) := by
      have h4 : (4 : ZMod q) * (r * r) = (A : ZMod q) ^ 2 := by
        rw [show (4 : ZMod q) = 2 * 2 by norm_num]
        calc (2 * 2 : ZMod q) * (r * r) = (r + r) * (r + r) := by ring
          _ = (A : ZMod q) ^ 2 := by rw [hs]; ring
      have h4ne : (4 : ZMod q) ≠ 0 := by rw [show (4 : ZMod q) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
      exact mul_left_cancel₀ h4ne (by rw [h4, sub_eq_zero.mp hD0])
    have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp; exact hBne hp.symm
    exact ⟨r, hr0, hs, hp, hU_deg r hs hp⟩

/-- If `q` is prime, `IsCoprime P Q`, `q ∣ D`, then `q ∤ lucasCyclotomic n P Q` whenever `q ∤ n`. -/
lemma not_dvd_disc_of_dvd_lucasCyclotomic {P Q : ℤ} (hcop : IsCoprime P Q) {n q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hq_dvd : (q : ℤ) ∣ lucasCyclotomic n P Q) (hq_ndvd_n : ¬ (q ∣ n)) :
    ¬ ((q : ℤ) ∣ lucasDisc P Q) := by
  intro hqD
  have hqQ : ¬ ((q : ℤ) ∣ Q) := fun hqQ => by
    have hqP2 : (q : ℤ) ∣ P ^ 2 := by
      obtain ⟨c, hc⟩ := hqD; unfold lucasDisc at hc
      obtain ⟨d, hd⟩ := hqQ; exact ⟨c + 4 * d, by linarith⟩
    have hqP : (q : ℤ) ∣ P :=
      Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hqP2))
    obtain ⟨u, v, huv⟩ := hcop
    have hq1 : (q : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqP u) (dvd_mul_of_dvd_right hqQ v)
    exact hq.not_dvd_one (Int.ofNat_dvd.mp hq1)
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr0, hsum, hprod, _⟩ := lucasU_zmod_of_dvd_disc hq hqD hqQ
  have h0 : ((lucasCyclotomic n P Q : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd
  have hval : ((lucasCyclotomic n P Q : ℤ) : ZMod q) = r ^ n.totient * eval 1 (cyclotomic n (ZMod q)) := by
    by_cases hn2 : n = 2
    · subst hn2
      have hdef : lucasCyclotomic 2 P Q = P := by simp [lucasCyclotomic]
      simp only [hdef, Nat.totient_two, pow_one, cyclotomic_two, eval_add, eval_X, eval_one]
      rw [← hsum]; ring
    · have hn3 : 3 ≤ n := by omega
      have heven : Even n.totient := Nat.totient_even (by omega)
      set k := n.totient / 2
      have h2k : 2 * k = n.totient := by obtain ⟨t, ht⟩ := heven; omega
      have hdef : lucasCyclotomic n P Q = (cyclotomic n ℤ).coeff k * Q ^ k +
          ∑ i ∈ Finset.range k, (cyclotomic n ℤ).coeff i * Q ^ i * lucasV P Q (2 * k - 2 * i) := by
        unfold lucasCyclotomic; simp [show n ≠ 0 by omega, show n ≠ 1 by omega, hn2, k]
      rw [hdef]; push_cast
      have hV : ∀ m, (lucasV P Q m : ZMod q) = 2 * r ^ m := fun m => by
        rw [lucasV_binet hsum hprod m]; ring
      have hsum_eq : ((cyclotomic n ℤ).coeff k : ZMod q) * (Q : ZMod q) ^ k +
          ∑ i ∈ Finset.range k, ((cyclotomic n ℤ).coeff i : ZMod q) * (Q : ZMod q) ^ i *
            (lucasV P Q (2 * k - 2 * i) : ZMod q) =
          r ^ (2 * k) * ∑ i ∈ Finset.range (2 * k + 1), ((cyclotomic n ℤ).coeff i : ZMod q) := by
        rw [show 2 * k + 1 = k + 1 + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
        have htail : ∑ j ∈ Finset.range k, ((cyclotomic n ℤ).coeff (k + 1 + j) : ZMod q) =
            ∑ i ∈ Finset.range k, ((cyclotomic n ℤ).coeff i : ZMod q) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt := Finset.mem_range.mp hj
          have hpal := cyclotomic_coeff_palindromic hn3 (i := j) (by omega)
          rw [← h2k, show 2 * k - j = k + 1 + (k - 1 - j) by omega] at hpal
          rw [hpal]
        rw [htail, mul_add, mul_add, ← hprod, mul_pow,
            show r ^ k * r ^ k = r ^ (2 * k) by rw [← pow_add, two_mul]]
        have hterms : ∑ i ∈ Finset.range k, ((cyclotomic n ℤ).coeff i : ZMod q) * (r * r) ^ i *
              (lucasV P Q (2 * k - 2 * i) : ZMod q) =
            2 * ∑ i ∈ Finset.range k, r ^ (2 * k) * ((cyclotomic n ℤ).coeff i : ZMod q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt := Finset.mem_range.mp hi
          rw [hV, mul_pow]
          have hpow : r ^ i * r ^ i * r ^ (2 * k - 2 * i) = r ^ (2 * k) := by
            rw [← pow_add, ← pow_add, show i + i + (2 * k - 2 * i) = 2 * k by omega]
          calc ((cyclotomic n ℤ).coeff i : ZMod q) * (r ^ i * r ^ i) * (2 * r ^ (2 * k - 2 * i))
              = 2 * ((r ^ i * r ^ i * r ^ (2 * k - 2 * i)) * ((cyclotomic n ℤ).coeff i : ZMod q)) := by ring
            _ = 2 * (r ^ (2 * k) * ((cyclotomic n ℤ).coeff i : ZMod q)) := by rw [hpow]
        rw [hterms, ← Finset.mul_sum]; ring
      rw [hsum_eq, h2k, eval_eq_sum_range, natDegree_cyclotomic n (ZMod q)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.map_cyclotomic n (Int.castRingHom (ZMod q)), Polynomial.coeff_map, one_pow, mul_one]; rfl
  rw [hval] at h0
  have heval0 : eval 1 (cyclotomic n (ZMod q)) = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hr0)
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, e, hp, he, hpe⟩ := hpp
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    haveI : Fact p.Prime := ⟨hp_nat⟩
    have he1 : e = (e - 1) + 1 := by omega
    rw [← hpe, he1, eval_one_cyclotomic_prime_pow (e - 1)] at heval0
    have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp heval0
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_nat).mp hqp
    exact hq_ndvd_n (by rw [← hpe, hq_eq]; exact dvd_pow_self p (by omega))
  · have hnot : ∀ {p : ℕ}, p.Prime → ∀ (k : ℕ), p ^ k ≠ n := fun {p} hp k hpk => by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hpk; omega
      · exact hpp ⟨p, k, hp.prime, by omega, hpk⟩
    rw [eval_one_cyclotomic_not_prime_pow @hnot] at heval0
    exact one_ne_zero heval0

/-- General primitivity theorem: for any coprime Lucas pair `(P, Q)` with `D ≠ 0`, `n ≥ 2`,
    and prime `q ∣ lucasCyclotomic n P Q` with `q ∤ n`, `q` is a primitive prime divisor of `U_n(P, Q)`. -/
@[ualbf_core_theorem]
theorem isPrimitive_of_dvd_lucasCyclotomic_not_dvd {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n q : ℕ} (hn : 2 ≤ n)
    (hq : q.Prime) (hq_dvd : (q : ℤ) ∣ lucasCyclotomic n P Q) (hq_ndvd_n : ¬ (q ∣ n)) :
    IsPrimitivePrimeDivisor P Q n q := by
  have hq_ndvd_D : ¬ ((q : ℤ) ∣ lucasDisc P Q) :=
    not_dvd_disc_of_dvd_lucasCyclotomic hcop hn hq hq_dvd hq_ndvd_n
  have hq_dvd_Un : (q : ℤ) ∣ lucasU P Q n := dvd_trans hq_dvd (lucasCyclotomic_dvd_lucasU hD hn)
  refine ⟨hq, hq_dvd_Un, hq_ndvd_D, ?_⟩
  intro k hk1 hkn hq_dvd_Uk
  set g := Nat.gcd k n
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right k n
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_k (by omega)
  have hg_lt : g < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_k) hkn
  have hq_dvd_Ug : (q : ℤ) ∣ lucasU P Q g := by
    have hgcd := lucasU_gcd hcop k n
    have h1 : q ∣ Nat.gcd (lucasU P Q k).natAbs (lucasU P Q n).natAbs :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hq_dvd_Uk) (Int.ofNat_dvd_left.mp hq_dvd_Un)
    rw [hgcd] at h1
    exact Int.ofNat_dvd_left.mpr h1
  set m := n / g
  have hmul_gm : g * m = n := Nat.mul_div_cancel' hg_dvd_n
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    nlinarith
  have hq_ndvd_m : ¬ (q ∣ m) := fun hqm => hq_ndvd_n (dvd_trans hqm (Nat.div_dvd_of_dvd hg_dvd_n))
  have hq_dvd_Um : (q : ℤ) ∣ lucasU (lucasV P Q g) (Q ^ g) m :=
    dvd_trans hq_dvd (lucasCyclotomic_dvd_lucasU_quot P Q hg_pos hg_dvd_n hg_lt)
  have hdisc_g : (q : ℤ) ∣ lucasDisc (lucasV P Q g) (Q ^ g) := by
    have hid := lucas_fundamental_identity P Q g
    unfold lucasDisc at hid ⊢
    have hrew : lucasV P Q g ^ 2 - 4 * Q ^ g = (P ^ 2 - 4 * Q) * lucasU P Q g ^ 2 := by linarith
    rw [hrew]
    exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_Ug (by decide)) _
  have hq_ndvd_Q : ¬ ((q : ℤ) ∣ Q) := not_dvd_Q_of_dvd_lucasU hcop hg_pos hq hq_dvd_Ug
  have hq_ndvd_Qg : ¬ ((q : ℤ) ∣ Q ^ g) := fun h =>
    hq_ndvd_Q (Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h)))
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr0, _, _, hUm_eq⟩ := lucasU_zmod_of_dvd_disc hq hdisc_g hq_ndvd_Qg
  have hUm_zmod : (lucasU (lucasV P Q g) (Q ^ g) m : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd_Um
  rw [hUm_eq m] at hUm_zmod
  have hm0 : (m : ZMod q) = 0 := (mul_eq_zero.mp hUm_zmod).resolve_right (pow_ne_zero _ hr0)
  exact hq_ndvd_m ((ZMod.natCast_eq_zero_iff m q).mp hm0)

end NumberTheory.BHV
