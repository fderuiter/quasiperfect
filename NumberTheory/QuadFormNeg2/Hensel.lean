import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.QuadFormNeg2.Reciprocity

/-!
# Elementary Hensel Lifting and Exact Prime-Power Counts for `2r² + 1`

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `Quasiperfect.*`:

- `quadFormNeg2Residues`: the finite set `{r < D | D ∣ 2r² + 1}`.
- `coprime_four_mul_of_dvd_two_mul_sq_add_one`: for an odd prime `q ∣ 2r² + 1`,
  the derivative `f'(r) = 4r` satisfies `Nat.Coprime (4 * r) q`.
- `hensel_lift_unique`: every root `r₀ < q^e` of `2r² + 1 ≡ 0 (mod q^e)` lifts
  uniquely to a root `r < q^(e+1)` congruent to `r₀ (mod q^e)`.
- `card_quadFormNeg2Residues_prime_pow`: exact prime-power cardinality
  `(quadFormNeg2Residues (q ^ e)).card = if q % 8 = 1 ∨ q % 8 = 3 then 2 else 0`
  for odd prime `q` and `e ≥ 1`.
- `card_quadFormNeg2Residues_prime_pow_le_two`: upper bound `≤ 2` as a corollary.
-/

namespace NumberTheory.QuadFormNeg2

/-- The finite set of residues `r < D` satisfying `D ∣ 2r² + 1`. -/
def quadFormNeg2Residues (D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun r => D ∣ 2 * r ^ 2 + 1)

private lemma not_dvd_of_dvd_two_mul_sq_add_one {q r : ℕ} (hq : q.Prime)
    (hdvd : q ∣ 2 * r ^ 2 + 1) : ¬ (q ∣ r) := by
  intro hqr
  have h1 : q ∣ 2 * r ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqr (by decide : 2 ≠ 0)) 2
  have h2 : q ∣ (2 * r ^ 2 + 1) - 2 * r ^ 2 := Nat.dvd_sub hdvd h1
  rw [Nat.add_sub_cancel_left] at h2
  exact hq.not_dvd_one h2

/-- For an odd prime `q` dividing `2r² + 1`, the derivative `4r` is coprime to `q`. -/
lemma coprime_four_mul_of_dvd_two_mul_sq_add_one {q r : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hdvd : q ∣ 2 * r ^ 2 + 1) :
    Nat.Coprime (4 * r) q := by
  have hq_ndvd_r : ¬ (q ∣ r) := not_dvd_of_dvd_two_mul_sq_add_one hq hdvd
  have hq_ndvd_2 : ¬ (q ∣ 2) := fun h => by
    have _hle : q ≤ 2 := Nat.le_of_dvd (by decide) h
    have _hge : 2 ≤ q := hq.two_le
    exact hq_odd (by omega)
  have hq_ndvd_4 : ¬ (q ∣ 4) := fun h => by
    have h4 : (4 : ℕ) = 2 * 2 := by decide
    rw [h4] at h
    rcases hq.dvd_mul.mp h with h2 | h2 <;> exact hq_ndvd_2 h2
  have hq_ndvd_4r : ¬ (q ∣ 4 * r) := fun h => by
    rcases hq.dvd_mul.mp h with h4 | hr
    · exact hq_ndvd_4 h4
    · exact hq_ndvd_r hr
  exact (hq.coprime_iff_not_dvd.mpr hq_ndvd_4r).symm

/-- Elementary unique Hensel lifting for `2r² + 1 ≡ 0 (mod q^e)`:
    for any odd prime `q`, `e ≥ 1`, and root `r₀ < q^e` of `q^e ∣ 2r₀² + 1`,
    there exists a unique `r < q^(e+1)` with `r % q^e = r₀` and `q^(e+1) ∣ 2r² + 1`. -/
@[ualbf_core_theorem]
theorem hensel_lift_unique {q e r₀ : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e)
    (hr₀_lt : r₀ < q ^ e) (hr₀_dvd : q ^ e ∣ 2 * r₀ ^ 2 + 1) :
    ∃! r : ℕ, r < q ^ (e + 1) ∧ r % q ^ e = r₀ ∧ q ^ (e + 1) ∣ 2 * r ^ 2 + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hqe_pos : 0 < q ^ e := Nat.pow_pos hq.pos
  have hq_dvd_qe : q ∣ q ^ e := dvd_pow_self q (by omega)
  have hcop_4r : Nat.Coprime (4 * r₀) q :=
    coprime_four_mul_of_dvd_two_mul_sq_add_one hq hq_odd (dvd_trans hq_dvd_qe hr₀_dvd)
  have h4r_ne : ((4 * r₀ : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 4 * r₀ := (ZMod.natCast_eq_zero_iff (4 * r₀) q).mp h0
    have h1 : q ∣ Nat.gcd (4 * r₀) q := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop_4r.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  obtain ⟨k, hk⟩ := hr₀_dvd
  have hstep_iff : ∀ t : ℕ,
      q ^ (e + 1) ∣ 2 * (r₀ + t * q ^ e) ^ 2 + 1 ↔ q ∣ k + 4 * r₀ * t := by
    intro t
    have hexp : 2 * (r₀ + t * q ^ e) ^ 2 + 1 =
        q ^ e * (k + 4 * r₀ * t + 2 * t ^ 2 * q ^ e) := by
      have h1 : 2 * (r₀ + t * q ^ e) ^ 2 + 1 =
          (2 * r₀ ^ 2 + 1) + 4 * r₀ * t * q ^ e + 2 * t ^ 2 * (q ^ e) ^ 2 := by ring
      rw [h1, hk]
      ring
    rw [hexp, pow_succ, mul_dvd_mul_iff_left hqe_pos.ne']
    have hq_dvd_tail : q ∣ 2 * t ^ 2 * q ^ e := dvd_mul_of_dvd_right hq_dvd_qe (2 * t ^ 2)
    constructor
    · intro h
      have hsub := Nat.dvd_sub h hq_dvd_tail
      rwa [Nat.add_sub_cancel] at hsub
    · intro h
      exact dvd_add h hq_dvd_tail
  let tZ : ZMod q := -((k : ZMod q) * ((4 * r₀ : ℕ) : ZMod q)⁻¹)
  let t₀ : ℕ := tZ.val
  have ht₀_lt : t₀ < q := ZMod.val_lt tZ
  have ht₀_dvd : q ∣ k + 4 * r₀ * t₀ := by
    have hz : ((k + 4 * r₀ * t₀ : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [show (t₀ : ZMod q) = tZ from ZMod.natCast_zmod_val tZ]
      dsimp only [tZ]
      have hmul : ((4 * r₀ : ℕ) : ZMod q) * ((4 * r₀ : ℕ) : ZMod q)⁻¹ = 1 :=
        mul_inv_cancel₀ h4r_ne
      calc (k : ZMod q) + 4 * (r₀ : ZMod q) * -((k : ZMod q) * ((4 * r₀ : ℕ) : ZMod q)⁻¹)
          = (k : ZMod q) - (k : ZMod q) * (((4 * r₀ : ℕ) : ZMod q) *
              ((4 * r₀ : ℕ) : ZMod q)⁻¹) := by push_cast; ring
        _ = (k : ZMod q) - (k : ZMod q) * 1 := by rw [hmul]
        _ = 0 := by ring
    exact (ZMod.natCast_eq_zero_iff (k + 4 * r₀ * t₀) q).mp hz
  refine ⟨r₀ + t₀ * q ^ e, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hmul_le : (t₀ + 1) * q ^ e ≤ q * q ^ e := Nat.mul_le_mul_right (q ^ e) ht₀_lt
    have hpow : q ^ (e + 1) = q * q ^ e := by rw [pow_succ, mul_comm]
    rw [hpow]
    nlinarith
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
  · exact (hstep_iff t₀).mpr ht₀_dvd
  · rintro r ⟨hr_lt, hr_mod, hr_dvd⟩
    set t := r / q ^ e
    have hr_eq : r = r₀ + t * q ^ e := by
      have hdiv := Nat.div_add_mod r (q ^ e)
      rw [hr_mod] at hdiv
      calc r = q ^ e * t + r₀ := hdiv.symm
        _ = r₀ + t * q ^ e := by ring
    have ht_lt : t < q := by
      have hpow : q ^ (e + 1) = q * q ^ e := by rw [pow_succ, mul_comm]
      rw [hpow] at hr_lt
      exact (Nat.div_lt_iff_lt_mul hqe_pos).mpr hr_lt
    have ht_dvd : q ∣ k + 4 * r₀ * t := by
      rw [hr_eq] at hr_dvd
      exact (hstep_iff t).mp hr_dvd
    have ht_zmod : (t : ZMod q) = (t₀ : ZMod q) := by
      have h1 : ((k + 4 * r₀ * t : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr ht_dvd
      have h2 : ((k + 4 * r₀ * t₀ : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr ht₀_dvd
      have hdiff : ((4 * r₀ : ℕ) : ZMod q) * ((t : ZMod q) - (t₀ : ZMod q)) = 0 := by
        have h1' : (k : ZMod q) + ((4 * r₀ : ℕ) : ZMod q) * (t : ZMod q) = 0 := by
          simpa [Nat.cast_add, Nat.cast_mul] using h1
        have h2' : (k : ZMod q) + ((4 * r₀ : ℕ) : ZMod q) * (t₀ : ZMod q) = 0 := by
          simpa [Nat.cast_add, Nat.cast_mul] using h2
        calc ((4 * r₀ : ℕ) : ZMod q) * ((t : ZMod q) - (t₀ : ZMod q))
            = ((k : ZMod q) + ((4 * r₀ : ℕ) : ZMod q) * (t : ZMod q)) -
              ((k : ZMod q) + ((4 * r₀ : ℕ) : ZMod q) * (t₀ : ZMod q)) := by ring
          _ = 0 - 0 := by rw [h1', h2']
          _ = 0 := sub_self 0
      rcases mul_eq_zero.mp hdiff with h4z | htz
      · exact absurd h4z h4r_ne
      · exact sub_eq_zero.mp htz
    have ht_eq : t = t₀ := by
      have hval := congr_arg ZMod.val ht_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt,
        Nat.mod_eq_of_lt ht₀_lt] at hval
      exact hval
    rw [hr_eq, ht_eq]

private lemma exists_mem_quadFormNeg2Residues_prime_pow {q e : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) :
    (quadFormNeg2Residues (q ^ e)).Nonempty := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction d with
  | zero =>
    obtain ⟨r, hr⟩ := (exists_dvd_two_mul_sq_add_one_iff_mod_eight hq hq_odd).mpr hmod
    refine ⟨r % q, ?_⟩
    rw [pow_one, quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt r hq.pos, ?_⟩
    have hmod_eq : (2 * r ^ 2 + 1) % q = (2 * (r % q) ^ 2 + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      simp
    rw [Nat.dvd_iff_mod_eq_zero, ← hmod_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact hr
  | succ d ih =>
    obtain ⟨r₀, hr₀⟩ := ih (by omega)
    have hr₀_lt : r₀ < q ^ (d + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr₀).1
    have hr₀_dvd : q ^ (d + 1) ∣ 2 * r₀ ^ 2 + 1 := (Finset.mem_filter.mp hr₀).2
    obtain ⟨r₁, ⟨hr₁_lt, _, hr₁_dvd⟩, _⟩ :=
      hensel_lift_unique hq hq_odd (by omega : 1 ≤ d + 1) hr₀_lt hr₀_dvd
    refine ⟨r₁, ?_⟩
    rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr₁_lt, hr₁_dvd⟩

private lemma int_coprime_prime_pow_of_not_dvd {q e : ℕ} {x : ℤ}
    (hq : q.Prime) (hndvd : ¬ ((q : ℤ) ∣ x)) :
    IsCoprime ((q ^ e : ℕ) : ℤ) x := by
  have hq_nat : ¬ (q ∣ x.natAbs) := fun h => hndvd (Int.ofNat_dvd_left.mpr h)
  have hcop_nat : Nat.Coprime (q ^ e) x.natAbs :=
    (hq.coprime_iff_not_dvd.mpr hq_nat).pow_left e
  have hcop_int : IsCoprime ((q ^ e : ℕ) : ℤ) (x.natAbs : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_nat
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]
    exact hcop_int
  · rw [hx]
    exact hcop_int.neg_right

private lemma quadFormNeg2Residues_prime_pow_eq_pair {q e r₀ : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e)
    (hr₀ : r₀ ∈ quadFormNeg2Residues (q ^ e)) :
    quadFormNeg2Residues (q ^ e) = ({r₀, q ^ e - r₀} : Finset ℕ) ∧ r₀ ≠ q ^ e - r₀ := by
  have hr₀_lt : r₀ < q ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr₀).1
  have hr₀_dvd : q ^ e ∣ 2 * r₀ ^ 2 + 1 := (Finset.mem_filter.mp hr₀).2
  have hq_dvd_qe : q ∣ q ^ e := dvd_pow_self q (by omega)
  have hq_ndvd_r₀ : ¬ (q ∣ r₀) :=
    not_dvd_of_dvd_two_mul_sq_add_one hq (dvd_trans hq_dvd_qe hr₀_dvd)
  have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero (fun h0 => hq_ndvd_r₀ (h0 ▸ dvd_zero q))
  have hq_odd_nat : Odd q := hq.odd_of_ne_two hq_odd
  have hqe_odd : Odd (q ^ e) := hq_odd_nat.pow
  have hne_pair : r₀ ≠ q ^ e - r₀ := by
    intro heq
    rcases hqe_odd with ⟨m, hm⟩
    omega
  have hcomp_mem : q ^ e - r₀ ∈ quadFormNeg2Residues (q ^ e) := by
    rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hdvd_z : ((q ^ e : ℕ) : ℤ) ∣ 2 * ((q ^ e - r₀ : ℕ) : ℤ) ^ 2 + 1 := by
      have hcast : ((q ^ e - r₀ : ℕ) : ℤ) = ((q ^ e : ℕ) : ℤ) - (r₀ : ℤ) :=
        Nat.cast_sub hr₀_lt.le
      rw [hcast]
      have hring : 2 * (((q ^ e : ℕ) : ℤ) - (r₀ : ℤ)) ^ 2 + 1 =
          (2 * (r₀ : ℤ) ^ 2 + 1) +
            ((q ^ e : ℕ) : ℤ) * (2 * ((q ^ e : ℕ) : ℤ) - 4 * (r₀ : ℤ)) := by ring
      rw [hring]
      have hr₀_z : ((q ^ e : ℕ) : ℤ) ∣ 2 * (r₀ : ℤ) ^ 2 + 1 := by exact_mod_cast hr₀_dvd
      exact dvd_add hr₀_z (dvd_mul_right _ _)
    exact_mod_cast hdvd_z
  refine ⟨Finset.Subset.antisymm ?_ ?_, hne_pair⟩
  · intro r hr
    have hr_lt : r < q ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_dvd : q ^ e ∣ 2 * r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
    have hq_ndvd_r : ¬ (q ∣ r) :=
      not_dvd_of_dvd_two_mul_sq_add_one hq (dvd_trans hq_dvd_qe hr_dvd)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => hq_ndvd_r (h0 ▸ dvd_zero q))
    have hdiff_z : ((q ^ e : ℕ) : ℤ) ∣ 2 * (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by
      have h1 : ((q ^ e : ℕ) : ℤ) ∣ 2 * (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr_dvd
      have h2 : ((q ^ e : ℕ) : ℤ) ∣ 2 * (r₀ : ℤ) ^ 2 + 1 := by exact_mod_cast hr₀_dvd
      have h3 := dvd_sub h1 h2
      have hring : (2 * (r : ℤ) ^ 2 + 1) - (2 * (r₀ : ℤ) ^ 2 + 1) =
          2 * (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by ring
      rwa [hring] at h3
    have hq2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).mpr (fun h => by
      have _hle : q ≤ 2 := Nat.le_of_dvd (by decide) h
      have _hge := hq.two_le
      omega)
    have hcop2 : IsCoprime ((q ^ e : ℕ) : ℤ) (2 : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hq2.pow_left e)
    have hprod_z : ((q ^ e : ℕ) : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) :=
      hcop2.dvd_of_dvd_mul_left hdiff_z
    have hnot_both : ¬ ((q : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) ∧ (q : ℤ) ∣ (r : ℤ) + (r₀ : ℤ)) := by
      rintro ⟨hsub_q, hadd_q⟩
      have h2r : (q : ℤ) ∣ 2 * (r : ℤ) := by
        have h := dvd_add hsub_q hadd_q
        have hring : ((r : ℤ) - (r₀ : ℤ)) + ((r : ℤ) + (r₀ : ℤ)) = 2 * (r : ℤ) := by ring
        rwa [hring] at h
      have hcop_q2 : IsCoprime (q : ℤ) (2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hq2
      have hqr_z : (q : ℤ) ∣ (r : ℤ) := hcop_q2.dvd_of_dvd_mul_left h2r
      exact hq_ndvd_r (Int.ofNat_dvd.mp hqr_z)
    rw [Finset.mem_insert, Finset.mem_singleton]
    have _hr_lt_z : (r : ℤ) < ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hr_lt
    have _hr₀_lt_z : (r₀ : ℤ) < ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hr₀_lt
    have _hr_pos_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
    have _hr₀_pos_z : (0 : ℤ) < (r₀ : ℤ) := by exact_mod_cast hr₀_pos
    by_cases h1 : (q : ℤ) ∣ (r : ℤ) - (r₀ : ℤ)
    · have hnd2 : ¬ ((q : ℤ) ∣ (r : ℤ) + (r₀ : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
      have hdvd_sub : ((q ^ e : ℕ) : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) :=
        (int_coprime_prime_pow_of_not_dvd hq hnd2).dvd_of_dvd_mul_right hprod_z
      obtain ⟨k, hk⟩ := hdvd_sub
      left
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    · have hdvd_add : ((q ^ e : ℕ) : ℤ) ∣ (r : ℤ) + (r₀ : ℤ) :=
        (int_coprime_prime_pow_of_not_dvd hq h1).dvd_of_dvd_mul_left hprod_z
      obtain ⟨k, hk⟩ := hdvd_add
      right
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
  · intro r hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hr₀
    · exact hcomp_mem

/-- Exact prime-power residue count: for any odd prime `q` and `e ≥ 1`,
    the number of solutions `r < q^e` to `2r² + 1 ≡ 0 (mod q^e)` is `2` when
    `q ≡ 1` or `3 (mod 8)` and `0` otherwise. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_prime_pow {q e : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e) :
    (quadFormNeg2Residues (q ^ e)).card =
      if q % 8 = 1 ∨ q % 8 = 3 then 2 else 0 := by
  by_cases hmod : q % 8 = 1 ∨ q % 8 = 3
  · rw [if_pos hmod]
    obtain ⟨r₀, hr₀⟩ := exists_mem_quadFormNeg2Residues_prime_pow hq hq_odd he hmod
    obtain ⟨hpair, hne⟩ := quadFormNeg2Residues_prime_pow_eq_pair hq hq_odd he hr₀
    rw [hpair, Finset.card_pair hne]
  · rw [if_neg hmod]
    have hempty : quadFormNeg2Residues (q ^ e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have hr_dvd : q ^ e ∣ 2 * r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
      have hq_dvd : q ∣ 2 * r ^ 2 + 1 := dvd_trans (dvd_pow_self q (by omega)) hr_dvd
      exact hmod (mod_eight_of_dvd_two_mul_sq_add_one hq hq_odd hq_dvd)
    rw [hempty, Finset.card_empty]

/-- Prime-power pinning bound: for any odd prime `q` and `e ≥ 1`, there are at most `2`
    residues modulo `q^e` solving `2r² + 1 ≡ 0 (mod q^e)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_prime_pow_le_two {q e : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (he : 1 ≤ e) :
    (quadFormNeg2Residues (q ^ e)).card ≤ 2 := by
  rw [card_quadFormNeg2Residues_prime_pow hq hq_odd he]
  by_cases hmod : q % 8 = 1 ∨ q % 8 = 3
  · simp [hmod]
  · simp [hmod]

end NumberTheory.QuadFormNeg2
