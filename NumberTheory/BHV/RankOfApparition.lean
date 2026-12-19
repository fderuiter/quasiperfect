import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import NumberTheory.BHV.ValuationBound

/-!
# Rank of Apparition and Bilu–Hanrot–Voutier (2001) Lemma 2.1 & Corollary 2.2

For a coprime Lucas pair `(P, Q) ∈ ℤ²` with `D = P² - 4Q ≠ 0`, we formalize:
1. `maxPrimeFac n`: the largest prime factor `P(n)` of `n` (or `0` if `n ≤ 1`).
2. `lucasRank P Q q`: the rank of apparition (least positive index `m` with `q ∣ U_m(P, Q)`).
3. Core rank-of-apparition properties:
   - `dvd_lucasU_iff_lucasRank_dvd`: `(q : ℤ) ∣ lucasU P Q n ↔ lucasRank P Q q ∣ n`
   - `lucasRank_le_add_one`: `lucasRank P Q q ≤ q + 1`
   - `lucasRank_eq_of_dvd_disc`: `lucasRank P Q q = q` when `(q : ℤ) ∣ lucasDisc P Q`
4. BHV (2001) Lemma 2.1 (`lucasCyclotomic_dvd_index_eq_rank_mul_pow`) and Corollary 2.2
   (`lucasCyclotomic_dvd_prime_unique_of_gt_twelve`): for `n > 12`, at most one prime `q`
   divides both `n` and `lucasCyclotomic n P Q`.
5. `exists_primitive_of_natAbs_lucasCyclotomic_gt_maxPrimeFac`: for `n > 12`,
   `maxPrimeFac n < (lucasCyclotomic n P Q).natAbs` implies `U_n(P, Q)` has a
   primitive prime divisor.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

open Polynomial

/-! ### Largest Prime Factor `maxPrimeFac` -/

/-- The largest prime factor `P(n)` of `n` (returning `0` for `n ≤ 1`). -/
def maxPrimeFac (n : ℕ) : ℕ :=
  n.primeFactors.sup id

lemma le_maxPrimeFac_of_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    p ≤ maxPrimeFac n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

lemma maxPrimeFac_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFac n ∈ n.primeFactors := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hne : n.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
  obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  simpa [maxPrimeFac, hq_eq] using hq

lemma maxPrimeFac_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFac n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFac_mem_primeFactors hn)

lemma maxPrimeFac_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFac n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFac_mem_primeFactors hn)

lemma maxPrimeFac_pos {n : ℕ} (hn : 2 ≤ n) : 0 < maxPrimeFac n :=
  (maxPrimeFac_prime hn).pos

lemma maxPrimeFac_eq_of_mem_of_le {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n)
    (hle : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q) : maxPrimeFac n = q := by
  apply le_antisymm
  · exact Finset.sup_le fun p hp => hle p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · exact le_maxPrimeFac_of_dvd hn hq hqn

/-! ### Odd-Prime Congruences for `U_q` and `V_q` -/

private lemma lucasUV_poly_dvd (P Q : ℤ) (q : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      (X ^ 2 - C (lucasDisc P Q : ZMod q)) ∣
        (C (P : ZMod q) + X) ^ n -
          (C ((2 : ZMod q) ^ (n - 1) * (lucasV P Q n : ZMod q)) +
            C ((2 : ZMod q) ^ (n - 1) * (lucasU P Q n : ZMod q)) * X) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [lucasU, lucasV]
    | succ m =>
      have hih := ih (by omega)
      set g : (ZMod q)[X] := X ^ 2 - C (lucasDisc P Q : ZMod q)
      set a : ZMod q := (2 : ZMod q) ^ m * (lucasV P Q (m + 1) : ZMod q)
      set b : ZMod q := (2 : ZMod q) ^ m * (lucasU P Q (m + 1) : ZMod q)
      have hstep := lucasUV_step P Q (m + 1)
      have hU_z : (2 : ZMod q) * (lucasU P Q (m + 2) : ZMod q) =
          (P : ZMod q) * (lucasU P Q (m + 1) : ZMod q) + (lucasV P Q (m + 1) : ZMod q) := by
        have h := congrArg (Int.cast (R := ZMod q)) hstep.1
        push_cast at h; exact h
      have hV_z : (2 : ZMod q) * (lucasV P Q (m + 2) : ZMod q) =
          (lucasDisc P Q : ZMod q) * (lucasU P Q (m + 1) : ZMod q) +
            (P : ZMod q) * (lucasV P Q (m + 1) : ZMod q) := by
        have h := congrArg (Int.cast (R := ZMod q)) hstep.2
        push_cast at h; exact h
      have hmul : (C a + C b * X) * (C (P : ZMod q) + X) -
          (C ((2 : ZMod q) ^ (m + 1) * (lucasV P Q (m + 2) : ZMod q)) +
            C ((2 : ZMod q) ^ (m + 1) * (lucasU P Q (m + 2) : ZMod q)) * X) = C b * g := by
        have ha : (2 : ZMod q) ^ (m + 1) * (lucasV P Q (m + 2) : ZMod q) =
            a * (P : ZMod q) + b * (lucasDisc P Q : ZMod q) := by
          dsimp only [a, b]; rw [pow_succ, mul_assoc, hV_z]; ring
        have hb : (2 : ZMod q) ^ (m + 1) * (lucasU P Q (m + 2) : ZMod q) =
            a + b * (P : ZMod q) := by
          dsimp only [a, b]; rw [pow_succ, mul_assoc, hU_z]; ring
        rw [ha, hb]; dsimp only [g]; simp only [map_add, map_mul]; ring
      have hdecomp : (C (P : ZMod q) + X) ^ (m + 2) -
          (C ((2 : ZMod q) ^ (m + 1) * (lucasV P Q (m + 2) : ZMod q)) +
            C ((2 : ZMod q) ^ (m + 1) * (lucasU P Q (m + 2) : ZMod q)) * X) =
          ((C (P : ZMod q) + X) ^ (m + 1) - (C a + C b * X)) * (C (P : ZMod q) + X) + C b * g := by
        rw [pow_succ, ← hmul]; ring
      rw [show m + 1 + 1 - 1 = m + 1 by omega, hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left (by simpa [a, b, g] using hih) _) (dvd_mul_left g _)

/-- For an odd prime `q`, `U_q(P, Q) ≡ D^((q-1)/2) (mod q)` and `V_q(P, Q) ≡ P (mod q)`. -/
lemma lucasUV_zmod_prime_odd (P Q : ℤ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (lucasU P Q q : ZMod q) = (lucasDisc P Q : ZMod q) ^ ((q - 1) / 2) ∧
    (lucasV P Q q : ZMod q) = (P : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hodd : Odd q := hq.odd_of_ne_two hq2
  set t := (q - 1) / 2
  have h2t1 : 2 * t + 1 = q := by obtain ⟨r, hr⟩ := hodd; omega
  set g : (ZMod q)[X] := X ^ 2 - C (lucasDisc P Q : ZMod q)
  have h1 : g ∣ (C (P : ZMod q) + X) ^ q -
      (C ((2 : ZMod q) ^ (q - 1) * (lucasV P Q q : ZMod q)) +
        C ((2 : ZMod q) ^ (q - 1) * (lucasU P Q q : ZMod q)) * X) :=
    lucasUV_poly_dvd P Q q q hq.pos
  have hfrob : (C (P : ZMod q) + X) ^ q = C ((P : ZMod q) ^ q) + X ^ q := by
    rw [add_pow_char, map_pow]
  have hXq : g ∣ X ^ q - C ((lucasDisc P Q : ZMod q) ^ t) * X := by
    have hsub := sub_dvd_pow_sub_pow (X ^ 2 : (ZMod q)[X]) (C (lucasDisc P Q : ZMod q)) t
    have hmul := dvd_mul_of_dvd_left hsub X
    have heq : ((X ^ 2 : (ZMod q)[X]) ^ t - C (lucasDisc P Q : ZMod q) ^ t) * X =
        X ^ q - C ((lucasDisc P Q : ZMod q) ^ t) * X := by
      rw [← pow_mul, ← map_pow, sub_mul, ← pow_succ, h2t1]
    rwa [heq] at hmul
  set c0 : ZMod q := (P : ZMod q) ^ q - (2 : ZMod q) ^ (q - 1) * (lucasV P Q q : ZMod q)
  set c1 : ZMod q := (lucasDisc P Q : ZMod q) ^ t - (2 : ZMod q) ^ (q - 1) * (lucasU P Q q : ZMod q)
  have hlin : g ∣ C c0 + C c1 * X := by
    rw [hfrob] at h1
    have hrew : C c0 + C c1 * X =
        ((C ((P : ZMod q) ^ q) + X ^ q) -
          (C ((2 : ZMod q) ^ (q - 1) * (lucasV P Q q : ZMod q)) +
            C ((2 : ZMod q) ^ (q - 1) * (lucasU P Q q : ZMod q)) * X)) -
        (X ^ q - C ((lucasDisc P Q : ZMod q) ^ t) * X) := by
      dsimp only [c0, c1]; simp only [map_sub]; ring
    rw [hrew]; exact dvd_sub h1 hXq
  have hzero : C c0 + C c1 * X = 0 := by
    by_contra hne
    have hdeg_g : g.natDegree = 2 := by
      dsimp only [g]; exact natDegree_X_pow_sub_C
    have hdeg_le : (C c0 + C c1 * X).natDegree ≤ 1 := by
      calc (C c0 + C c1 * X).natDegree
          ≤ max (C c0).natDegree (C c1 * X).natDegree := natDegree_add_le _ _
        _ ≤ max 0 1 := max_le_max (by simp) (by
            calc (C c1 * X).natDegree ≤ (C c1).natDegree + X.natDegree := natDegree_mul_le
              _ ≤ 0 + 1 := by simp)
        _ = 1 := by decide
    have hle := natDegree_le_of_dvd hlin hne
    omega
  have hc0 : c0 = 0 := by
    have := congrArg (fun f : (ZMod q)[X] => f.coeff 0) hzero
    simpa using this
  have hc1 : c1 = 0 := by
    have := congrArg (fun f : (ZMod q)[X] => f.coeff 1) hzero
    simpa using this
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)))
  have h2pow : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hPpow : (P : ZMod q) ^ q = (P : ZMod q) := ZMod.pow_card (P : ZMod q)
  dsimp only [c0, c1] at hc0 hc1
  rw [h2pow, one_mul, hPpow, sub_eq_zero] at hc0
  rw [h2pow, one_mul, sub_eq_zero] at hc1
  exact ⟨hc1.symm, hc0.symm⟩

/-! ### Existence and Definition of the Rank of Apparition `lucasRank` -/

/-- For any prime `q` with `q ∤ Q`, there exists `1 ≤ m ≤ q + 1` such that `q ∣ U_m(P, Q)`. -/
lemma exists_pos_dvd_lucasU {P Q : ℤ} {q : ℕ} (hq : q.Prime) (hqQ : ¬ ((q : ℤ) ∣ Q)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ q + 1 ∧ (q : ℤ) ∣ lucasU P Q m := by
  by_cases hqD : (q : ℤ) ∣ lucasDisc P Q
  · obtain ⟨r, _, _, _, hU⟩ := lucasU_zmod_of_dvd_disc hq hqD hqQ
    have hUq : (lucasU P Q q : ZMod q) = 0 := by
      rw [hU q, ZMod.natCast_self, zero_mul]
    exact ⟨q, hq.pos, by omega, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hUq⟩
  · by_cases hq2 : q = 2
    · subst hq2
      have hP1 : (P : ZMod 2) = 1 := by
        have h2P : ¬ ((2 : ℤ) ∣ P) := fun h2P => hqD (by
          unfold lucasDisc
          exact dvd_sub (dvd_pow h2P (by decide)) (dvd_mul_of_dvd_left ⟨2, by norm_num⟩ Q))
        have hne : (P : ZMod 2) ≠ 0 := fun h => h2P ((ZMod.intCast_zmod_eq_zero_iff_dvd P 2).mp h)
        have hv := (P : ZMod 2).val_lt
        have hv0 : (P : ZMod 2).val ≠ 0 := fun h0 => hne (by rw [← ZMod.natCast_zmod_val (P : ZMod 2), h0]; simp)
        rw [← ZMod.natCast_zmod_val (P : ZMod 2), show (P : ZMod 2).val = 1 by omega]; simp
      have hQ1 : (Q : ZMod 2) = 1 := by
        have hne : (Q : ZMod 2) ≠ 0 := fun h => hqQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q 2).mp h)
        have hv := (Q : ZMod 2).val_lt
        have hv0 : (Q : ZMod 2).val ≠ 0 := fun h0 => hne (by rw [← ZMod.natCast_zmod_val (Q : ZMod 2), h0]; simp)
        rw [← ZMod.natCast_zmod_val (Q : ZMod 2), show (Q : ZMod 2).val = 1 by omega]; simp
      have hU3 : (lucasU P Q 3 : ZMod 2) = 0 := by simp [lucasU, hP1, hQ1]
      exact ⟨3, by omega, by omega, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hU3⟩
    · haveI : Fact q.Prime := ⟨hq⟩
      have ⟨hUq, hVq⟩ := lucasUV_zmod_prime_odd P Q hq hq2
      have hDne : (lucasDisc P Q : ZMod q) ≠ 0 :=
        fun h0 => hqD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
      have h2ne : (2 : ZMod q) ≠ 0 := fun h0 =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)))
      have hQne : (Q : ZMod q) ≠ 0 :=
        fun h0 => hqQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
      set ε : ZMod q := (lucasDisc P Q : ZMod q) ^ ((q - 1) / 2)
      have hε2 : ε ^ 2 = 1 := by
        dsimp only [ε]
        rw [← pow_mul]
        have hodd : Odd q := hq.odd_of_ne_two hq2
        rw [show (q - 1) / 2 * 2 = q - 1 by obtain ⟨r, hr⟩ := hodd; omega]
        exact ZMod.pow_card_sub_one_eq_one hDne
      have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε2
      rcases hε with hε1 | hεm1
      · -- `ε = 1`: `2 * Q * U_{q-1} = P * U_q - V_q ≡ 0 (mod q)`
        have hrel : 2 * Q * lucasU P Q (q - 1) = P * lucasU P Q q - lucasV P Q q := by
          have hstep := (lucasUV_step P Q q).1
          have hrec : lucasU P Q (q + 1) = P * lucasU P Q q - Q * lucasU P Q (q - 1) := by
            obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
            rw [hk]; simp [lucasU]
          linarith
        have hrel_z : (2 : ZMod q) * (Q : ZMod q) * (lucasU P Q (q - 1) : ZMod q) = 0 := by
          have hz : ((2 * Q * lucasU P Q (q - 1) : ℤ) : ZMod q) =
              ((P * lucasU P Q q - lucasV P Q q : ℤ) : ZMod q) := congrArg Int.cast hrel
          push_cast at hz
          rw [hUq, hVq, hε1, mul_one, sub_self] at hz
          exact hz
        have hU_prev : (lucasU P Q (q - 1) : ZMod q) = 0 :=
          (mul_eq_zero.mp hrel_z).resolve_left (mul_ne_zero h2ne hQne)
        exact ⟨q - 1, by have := hq.two_le; omega, by omega,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hU_prev⟩
      · -- `ε = -1`: `2 * U_{q+1} = P * U_q + V_q ≡ 0 (mod q)`
        have hstep := (lucasUV_step P Q q).1
        have hstep_z : (2 : ZMod q) * (lucasU P Q (q + 1) : ZMod q) = 0 := by
          have hz : ((2 * lucasU P Q (q + 1) : ℤ) : ZMod q) =
              ((P * lucasU P Q q + lucasV P Q q : ℤ) : ZMod q) := congrArg Int.cast hstep
          push_cast at hz
          rw [hUq, hVq, hεm1] at hz
          simpa using hz
        have hU_next : (lucasU P Q (q + 1) : ZMod q) = 0 :=
          (mul_eq_zero.mp hstep_z).resolve_left h2ne
        exact ⟨q + 1, by omega, le_refl _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hU_next⟩

/-- The rank of apparition `ω(q)` of a prime `q` in the Lucas sequence `U_m(P, Q)`:
    the least positive index `m` with `(q : ℤ) ∣ lucasU P Q m` (or `0` if none exists). -/
noncomputable def lucasRank (P Q : ℤ) (q : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m : ℕ, 0 < m ∧ (q : ℤ) ∣ lucasU P Q m then Nat.find h else 0

lemma lucasRank_pos {P Q : ℤ} {q : ℕ} (hq : q.Prime) (hqQ : ¬ ((q : ℤ) ∣ Q)) :
    0 < lucasRank P Q q := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (q : ℤ) ∣ lucasU P Q m := by
    obtain ⟨m, hm1, _, hdvd⟩ := exists_pos_dvd_lucasU hq hqQ
    exact ⟨m, by omega, hdvd⟩
  simp only [lucasRank, dif_pos hex]
  exact (Nat.find_spec hex).1

lemma dvd_lucasU_lucasRank {P Q : ℤ} {q : ℕ} (hq : q.Prime) (hqQ : ¬ ((q : ℤ) ∣ Q)) :
    (q : ℤ) ∣ lucasU P Q (lucasRank P Q q) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (q : ℤ) ∣ lucasU P Q m := by
    obtain ⟨m, hm1, _, hdvd⟩ := exists_pos_dvd_lucasU hq hqQ
    exact ⟨m, by omega, hdvd⟩
  simp only [lucasRank, dif_pos hex]
  exact (Nat.find_spec hex).2

lemma lucasRank_le {P Q : ℤ} {q m : ℕ} (hm : 0 < m) (hdvd : (q : ℤ) ∣ lucasU P Q m) :
    lucasRank P Q q ≤ m := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (q : ℤ) ∣ lucasU P Q k := ⟨m, hm, hdvd⟩
  simp only [lucasRank, dif_pos hex]
  exact Nat.find_min' hex ⟨hm, hdvd⟩

/-- Upper bound on the rank of apparition: `lucasRank P Q q ≤ q + 1`. -/
@[ualbf_core_theorem]
theorem lucasRank_le_add_one {P Q : ℤ} {q : ℕ} (hq : q.Prime) (hqQ : ¬ ((q : ℤ) ∣ Q)) :
    lucasRank P Q q ≤ q + 1 := by
  obtain ⟨m, hm1, hmq, hdvd⟩ := exists_pos_dvd_lucasU hq hqQ
  exact le_trans (lucasRank_le (by omega) hdvd) hmq

/-- Exact rank of apparition for primes dividing the discriminant: `q ∣ D → lucasRank P Q q = q`. -/
@[ualbf_core_theorem]
theorem lucasRank_eq_of_dvd_disc {P Q : ℤ} {q : ℕ} (hq : q.Prime)
    (hqD : (q : ℤ) ∣ lucasDisc P Q) (hqQ : ¬ ((q : ℤ) ∣ Q)) :
    lucasRank P Q q = q := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr0, _, _, hU⟩ := lucasU_zmod_of_dvd_disc hq hqD hqQ
  apply le_antisymm
  · exact lucasRank_le hq.pos ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [hU q, ZMod.natCast_self, zero_mul]))
  · have hpos := lucasRank_pos (P := P) hq hqQ
    have hdvd := dvd_lucasU_lucasRank (P := P) hq hqQ
    have hz : (lucasU P Q (lucasRank P Q q) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [hU] at hz
    have hq_dvd_r : q ∣ lucasRank P Q q :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hr0))
    exact Nat.le_of_dvd hpos hq_dvd_r

/-- Fundamental rank-of-apparition divisibility equivalence:
    for coprime `(P, Q)` and prime `q ∤ Q`, `q ∣ U_n(P, Q) ↔ lucasRank P Q q ∣ n`. -/
@[ualbf_core_theorem]
theorem dvd_lucasU_iff_lucasRank_dvd {P Q : ℤ} (hcop : IsCoprime P Q) {q : ℕ}
    (hq : q.Prime) (hqQ : ¬ ((q : ℤ) ∣ Q)) (n : ℕ) :
    (q : ℤ) ∣ lucasU P Q n ↔ lucasRank P Q q ∣ n := by
  constructor
  · intro hqUn
    set r := lucasRank P Q q
    have hr_pos : 0 < r := lucasRank_pos hq hqQ
    have hqUr : (q : ℤ) ∣ lucasU P Q r := dvd_lucasU_lucasRank hq hqQ
    have hgcd := lucasU_gcd hcop r n
    have hqUg_nat : q ∣ (lucasU P Q (Nat.gcd r n)).natAbs := by
      rw [← hgcd]
      exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hqUr) (Int.ofNat_dvd_left.mp hqUn)
    have hqUg : (q : ℤ) ∣ lucasU P Q (Nat.gcd r n) := Int.ofNat_dvd_left.mpr hqUg_nat
    have hg_pos : 0 < Nat.gcd r n := Nat.gcd_pos_of_pos_left n hr_pos
    have hr_le_g : r ≤ Nat.gcd r n := lucasRank_le hg_pos hqUg
    have hg_le_r : Nat.gcd r n ≤ r := Nat.le_of_dvd hr_pos (Nat.gcd_dvd_left r n)
    have hr_eq : r = Nat.gcd r n := le_antisymm hr_le_g hg_le_r
    rw [hr_eq]
    exact Nat.gcd_dvd_right r n
  · intro hrn
    exact dvd_trans (dvd_lucasU_lucasRank hq hqQ) (lucasU_dvd_of_dvd P Q hrn)

/-! ### BHV (2001) Lemma 2.1 and Corollary 2.2 -/

/-- **BHV (2001) Lemma 2.1**: if `IsCoprime P Q`, `D ≠ 0`, `n ≥ 2`, and prime `q` divides
    `lucasCyclotomic n P Q`, then `n = lucasRank P Q q * q ^ e` for some `e : ℕ`. -/
@[ualbf_core_theorem]
theorem lucasCyclotomic_dvd_index_eq_rank_mul_pow {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hq_phi : (q : ℤ) ∣ lucasCyclotomic n P Q) :
    ∃ e : ℕ, n = lucasRank P Q q * q ^ e := by
  have hqUn : (q : ℤ) ∣ lucasU P Q n := dvd_trans hq_phi (lucasCyclotomic_dvd_lucasU hD hn)
  have hqQ : ¬ ((q : ℤ) ∣ Q) := not_dvd_Q_of_dvd_lucasU hcop (by omega) hq hqUn
  set r := lucasRank P Q q
  have hr_pos : 0 < r := lucasRank_pos hq hqQ
  have hrn : r ∣ n := (dvd_lucasU_iff_lucasRank_dvd hcop hq hqQ n).mp hqUn
  set m := n / r
  have hrm : r * m = n := Nat.mul_div_cancel' hrn
  have hm_pos : 0 < m := by nlinarith
  set e := m.factorization q
  have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
  set t := m / q ^ e
  have hqet : q ^ e * t = m := Nat.mul_div_cancel' hqe_dvd
  have ht_pos : 0 < t := by nlinarith [Nat.pow_pos hq.pos (n := e)]
  have hq_ndvd_t : ¬ (q ∣ t) := fun hqt => by
    obtain ⟨c, hc⟩ := hqt
    have hqe1 : q ^ (e + 1) ∣ m := ⟨c, by rw [← hqet, hc, pow_succ]; ring⟩
    have hle : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe1
    omega
  set g := r * q ^ e
  have hgt : g * t = n := by dsimp only [g]; rw [mul_assoc, hqet, hrm]
  have hg_pos : 1 ≤ g := by nlinarith [Nat.pow_pos hq.pos (n := e)]
  have ht1 : t = 1 := by
    by_contra htne
    have ht2 : 2 ≤ t := by omega
    have hlt_gn : g < n := by nlinarith
    have hdiv := lucasCyclotomic_dvd_lucasU_quot P Q hg_pos ⟨t, hgt.symm⟩ hlt_gn
    rw [Nat.div_eq_of_eq_mul_right (by omega) hgt.symm] at hdiv
    have hq_Ut : (q : ℤ) ∣ lucasU (lucasV P Q g) (Q ^ g) t := dvd_trans hq_phi hdiv
    have hq_Ug : (q : ℤ) ∣ lucasU P Q g :=
      dvd_trans (dvd_lucasU_lucasRank hq hqQ) (lucasU_dvd_of_dvd P Q (dvd_mul_right r (q ^ e)))
    have hdisc_g : (q : ℤ) ∣ lucasDisc (lucasV P Q g) (Q ^ g) := by
      have hid := lucas_fundamental_identity P Q g
      unfold lucasDisc at hid ⊢
      have hrew : lucasV P Q g ^ 2 - 4 * Q ^ g = (P ^ 2 - 4 * Q) * lucasU P Q g ^ 2 := by linarith
      rw [hrew]; exact dvd_mul_of_dvd_right (dvd_pow hq_Ug (by decide)) _
    have hq_Qg : ¬ ((q : ℤ) ∣ Q ^ g) := fun h =>
      hqQ (Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h)))
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨s, hs0, _, _, hUt_eq⟩ := lucasU_zmod_of_dvd_disc hq hdisc_g hq_Qg
    have hz : (lucasU (lucasV P Q g) (Q ^ g) t : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_Ut
    rw [hUt_eq t] at hz
    have ht0 : (t : ZMod q) = 0 := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hs0)
    exact hq_ndvd_t ((ZMod.natCast_eq_zero_iff t q).mp ht0)
  exact ⟨e, by rw [← hgt, ht1, mul_one]⟩

/-- **BHV (2001) Corollary 2.2 (dichotomy)**: any prime `q` dividing both `n` and
    `lucasCyclotomic n P Q` is either `maxPrimeFac n`, or `q = 2` with `maxPrimeFac n = 3`
    and `n = 3 * 2 ^ e`. -/
theorem lucasCyclotomic_dvd_prime_dichotomy {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqn : q ∣ n) (hq_phi : (q : ℤ) ∣ lucasCyclotomic n P Q) :
    q = maxPrimeFac n ∨ (q = 2 ∧ maxPrimeFac n = 3 ∧ ∃ e : ℕ, n = 3 * 2 ^ e) := by
  have hqUn : (q : ℤ) ∣ lucasU P Q n := dvd_trans hq_phi (lucasCyclotomic_dvd_lucasU hD hn)
  have hqQ : ¬ ((q : ℤ) ∣ Q) := not_dvd_Q_of_dvd_lucasU hcop (by omega) hq hqUn
  obtain ⟨e, he⟩ := lucasCyclotomic_dvd_index_eq_rank_mul_pow hcop hD hn hq hq_phi
  have hr_pos : 0 < lucasRank P Q q := lucasRank_pos hq hqQ
  have hr_le : lucasRank P Q q ≤ q + 1 := lucasRank_le_add_one hq hqQ
  set p := maxPrimeFac n
  have hp : p.Prime := maxPrimeFac_prime hn
  have hpn : p ∣ n := maxPrimeFac_dvd hn
  have hqp : q ≤ p := le_maxPrimeFac_of_dvd (by omega) hq hqn
  rcases eq_or_lt_of_le hqp with h_eq | h_lt
  · exact Or.inl h_eq
  · right
    have hp_dvd_r : p ∣ lucasRank P Q q := by
      have hp_mul : p ∣ lucasRank P Q q * q ^ e := he ▸ hpn
      rcases hp.dvd_mul.mp hp_mul with hpr | hpqe
      · exact hpr
      · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpqe)
        omega
    have hp_le_r : p ≤ lucasRank P Q q := Nat.le_of_dvd hr_pos hp_dvd_r
    have hp_eq : p = q + 1 := by omega
    have hr_eq : lucasRank P Q q = q + 1 := by omega
    have hq2 : q = 2 := by
      by_contra hne2
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hne2
      have h2p : 2 ∣ p := ⟨k + 1, by omega⟩
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p |>.symm
      have := hq.two_le; omega
    have hp3 : p = 3 := by omega
    have hr3 : lucasRank P Q q = 3 := by omega
    exact ⟨hq2, hp3, e, by rw [he, hr3, hq2]⟩

/-- **BHV (2001) Corollary 2.2 (uniqueness for `n > 12`)**: for `n > 12`, at most one prime `q`
    divides both `n` and `lucasCyclotomic n P Q`. -/
@[ualbf_core_theorem]
theorem lucasCyclotomic_dvd_prime_unique_of_gt_twelve {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n q₁ q₂ : ℕ}
    (hn : 12 < n)
    (hq₁ : q₁.Prime) (hq₁n : q₁ ∣ n) (hq₁_phi : (q₁ : ℤ) ∣ lucasCyclotomic n P Q)
    (hq₂ : q₂.Prime) (hq₂n : q₂ ∣ n) (hq₂_phi : (q₂ : ℤ) ∣ lucasCyclotomic n P Q) :
    q₁ = q₂ := by
  have h1 := lucasCyclotomic_dvd_prime_dichotomy hcop hD (by omega) hq₁ hq₁n hq₁_phi
  have h2 := lucasCyclotomic_dvd_prime_dichotomy hcop hD (by omega) hq₂ hq₂n hq₂_phi
  have hcontra : ∀ (e : ℕ), n = 3 * 2 ^ e → (3 : ℤ) ∣ lucasCyclotomic n P Q → False := by
    intro e he h3_phi
    have h3Un : (3 : ℤ) ∣ lucasU P Q n := dvd_trans h3_phi (lucasCyclotomic_dvd_lucasU hD (by omega))
    have h3Q : ¬ ((3 : ℤ) ∣ Q) := not_dvd_Q_of_dvd_lucasU hcop (by omega) (by decide) h3Un
    obtain ⟨f, hf⟩ := lucasCyclotomic_dvd_index_eq_rank_mul_pow hcop hD (by omega) (by decide) h3_phi
    have hr3_pos : 0 < lucasRank P Q 3 := lucasRank_pos (by decide) h3Q
    have hr3_le : lucasRank P Q 3 ≤ 4 := lucasRank_le_add_one (by decide) h3Q
    have h2e_dvd : 2 ^ e ∣ lucasRank P Q 3 := by
      have hcop23 : Nat.Coprime (2 ^ e) (3 ^ f) := Nat.Coprime.pow e f (by decide)
      exact hcop23.dvd_of_dvd_mul_right ⟨3, by rw [← hf, he]; ring⟩
    have h2e_le : 2 ^ e ≤ 4 := le_trans (Nat.le_of_dvd hr3_pos h2e_dvd) hr3_le
    omega
  rcases h1 with rfl | ⟨rfl, hp3, e, he⟩
  · rcases h2 with rfl | ⟨rfl, hp3, e, he⟩
    · rfl
    · rw [hp3] at hq₁_phi; exact (hcontra e he hq₁_phi).elim
  · rcases h2 with rfl | ⟨rfl, _, _, _⟩
    · rw [hp3] at hq₂_phi; exact (hcontra e he hq₂_phi).elim
    · rfl

/-! ### Sharp `P(n)` Size Criterion for Primitive Prime Divisors -/

/-- **Sharp BHV `P(n)` Size Criterion**: for coprime `(P, Q)` with `D ≠ 0` and `n > 12`,
    if `(lucasCyclotomic n P Q).natAbs > maxPrimeFac n`, then `U_n(P, Q)` has a
    primitive prime divisor. -/
@[ualbf_core_theorem]
theorem exists_primitive_of_natAbs_lucasCyclotomic_gt_maxPrimeFac {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n : ℕ}
    (hn : 12 < n)
    (hgt : maxPrimeFac n < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  set Φ := (lucasCyclotomic n P Q).natAbs
  have hP_ge2 : 2 ≤ maxPrimeFac n := (maxPrimeFac_prime (by omega)).two_le
  have hΦ_gt1 : 1 < Φ := by omega
  have hex_q : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ lucasCyclotomic n P Q ∧ ¬ (q ∣ n) := by
    by_contra h_all
    have hall : ∀ q : ℕ, q.Prime → q ∣ Φ → q ∣ n := fun q hq hqd => by
      by_contra hq_ndvd
      exact h_all ⟨q, hq, Int.ofNat_dvd_left.mpr hqd, hq_ndvd⟩
    obtain ⟨q₀, hq₀, hq₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Φ ≠ 1)
    have hq₀n : q₀ ∣ n := hall q₀ hq₀ hq₀_dvd
    have hq₀_phi : (q₀ : ℤ) ∣ lucasCyclotomic n P Q := Int.ofNat_dvd_left.mpr hq₀_dvd
    obtain ⟨m, hm⟩ := hq₀_dvd
    have hm1 : m = 1 := by
      by_contra hm_ne1
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hrΦ : r ∣ Φ := dvd_trans hrm ⟨q₀, by linarith⟩
      have hr_eq : r = q₀ :=
        lucasCyclotomic_dvd_prime_unique_of_gt_twelve hcop hD hn
          hr (hall r hr hrΦ) (Int.ofNat_dvd_left.mpr hrΦ) hq₀ hq₀n hq₀_phi
      rw [hr_eq] at hrm
      have hq₀2 : (q₀ : ℤ) ^ 2 ∣ lucasCyclotomic n P Q := by
        obtain ⟨c, hc⟩ := hrm
        have hnat : q₀ ^ 2 ∣ Φ := ⟨c, by rw [hm, hc]; ring⟩
        simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mpr hnat
      exact not_sq_dvd_lucasCyclotomic_of_dvd_index hcop hD (by omega) (by omega) hq₀ hq₀n hq₀2
    have hΦ_eq : Φ = q₀ := by rw [hm, hm1, mul_one]
    have hq₀_le : q₀ ≤ maxPrimeFac n := le_maxPrimeFac_of_dvd (by omega) hq₀ hq₀n
    omega
  obtain ⟨q, hq, hq_dvd, hq_ndvd⟩ := hex_q
  exact ⟨q, isPrimitive_of_dvd_lucasCyclotomic_not_dvd hcop hD (by omega) hq hq_dvd hq_ndvd⟩

end NumberTheory.BHV
