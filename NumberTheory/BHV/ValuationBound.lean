import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.NormNum.Prime
import NumberTheory.BHV.Primitivity

/-!
# Valuation-1 Bounds and Size Criterion for Lucas Cyclotomic Factors

For any coprime Lucas pair `(P, Q) ∈ ℤ²` with `D = P² - 4Q ≠ 0`, we prove:
1. `not_sq_dvd_lucasU_prime_ge_five`: for every prime `q ≥ 5` with `q ∤ B`, `q² ∤ U_q(A, B)`.
2. `not_sq_dvd_lucasCyclotomic_of_dvd_index`: for `n ≥ 4, n ≠ 6` and prime `q ∣ n`,
   `q² ∤ lucasCyclotomic n P Q`.
3. `exists_primitive_of_natAbs_lucasCyclotomic_gt_rad`: for `n ≥ 4, n ≠ 6`, if
   `(lucasCyclotomic n P Q).natAbs > ∏ p ∈ n.primeFactors, p`, then `U_n(P, Q)` has a
   primitive prime divisor.
4. `exists_primitive_of_natAbs_lucasCyclotomic_gt`: corollary for `(lucasCyclotomic n P Q).natAbs > n`.
-/

namespace NumberTheory.BHV

/-- Binomial expansion of `2^(q-1) * U_q(A, B)` for odd `q`:
    `2^(q-1) * U_q(A, B) = ∑ j ∈ range ((q+1)/2), C(q, 2j+1) * A^(q-1-2j) * (A^2 - 4B)^j`. -/
private lemma two_pow_mul_lucasU_odd (A B : ℤ) {q : ℕ} (hq_odd : Odd q) :
    (2 : ℤ) ^ (q - 1) * lucasU A B q =
      ∑ j ∈ Finset.range ((q + 1) / 2),
        (Nat.choose q (2 * j + 1) : ℤ) * A ^ (q - 1 - 2 * j) * (lucasDisc A B) ^ j := by
  obtain ⟨α, β, hsum, hprod, hdiff⟩ := exists_lucas_roots A B
  set s : ℂ := α - β
  have hs2 : s ^ 2 = (lucasDisc A B : ℂ) := hdiff
  have h2α : 2 * α = (A : ℂ) + s := by dsimp only [s]; linear_combination hsum
  have h2β : 2 * β = (A : ℂ) - s := by dsimp only [s]; linear_combination hsum
  obtain ⟨t, rfl⟩ := hq_odd
  have h2t : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [h2t, show 2 * t + 1 - 1 = 2 * t by omega]
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hbin : ((A : ℂ) + s) ^ (2 * t + 1) - ((A : ℂ) - s) ^ (2 * t + 1) =
      2 * s * ∑ j ∈ Finset.range (t + 1),
        ((Nat.choose (2 * t + 1) (2 * j + 1) : ℕ) : ℂ) * (A : ℂ) ^ (2 * t - 2 * j) * (s ^ 2) ^ j := by
    rw [add_pow, show (A : ℂ) - s = (A : ℂ) + (-s) by ring, add_pow, ← Finset.sum_sub_distrib]
    have hpair : ∀ k ∈ Finset.range (2 * t + 2),
        ((A : ℂ) ^ k * s ^ (2 * t + 1 - k) * ↑((2 * t + 1).choose k) -
         (A : ℂ) ^ k * (-s) ^ (2 * t + 1 - k) * ↑((2 * t + 1).choose k)) =
        if Odd (2 * t + 1 - k) then
          2 * (A : ℂ) ^ k * s ^ (2 * t + 1 - k) * ↑((2 * t + 1).choose k)
        else 0 := fun k _ => by
      rcases Nat.even_or_odd (2 * t + 1 - k) with hev | hod
      · rw [if_neg (Nat.not_odd_iff_even.mpr hev), hev.neg_pow]; ring
      · rw [if_pos hod, hod.neg_pow]; ring
    rw [Finset.sum_congr rfl fun k hk => hpair k hk]
    classical
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (2 * t + 1 - k) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      dsimp only
      have hk1 := (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega)
    · intro a ha b hb h
      dsimp only at h
      have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha2 := (Finset.mem_filter.mp ha).2
      have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hb2 := (Finset.mem_filter.mp hb).2
      obtain ⟨ka, hka⟩ := ha2; obtain ⟨kb, hkb⟩ := hb2; omega
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      refine ⟨2 * t - 2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩, ?_⟩
      dsimp only; omega
    · intro k hk
      dsimp only
      have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
      have hdiv : (2 * t + 1 - k) / 2 = j := by omega
      have hk_eq : k = 2 * t - 2 * j := by omega
      rw [hdiv, ← hk_eq, hj, pow_succ, ← pow_mul, mul_comm 2 j,
          show (2 * t + 1).choose k = (2 * t + 1).choose (2 * j + 1) by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * t + 1), hj]]
      ring_nf
  by_cases hs0 : s = 0
  · have hD0 : lucasDisc A B = 0 := Int.cast_injective (α := ℂ) (by rw [← hs2, hs0]; simp)
    have hαβ : α = β := sub_eq_zero.mp hs0
    have hU : (lucasU A B (2 * t + 1) : ℂ) = ((2 * t + 1 : ℕ) : ℂ) * α ^ (2 * t) := by
      rw [lucasU_eq_geom_sum hsum hprod]
      have : ∀ j ∈ Finset.range (2 * t + 1), α ^ j * β ^ (2 * t + 1 - 1 - j) = α ^ (2 * t) := fun j hj => by
        have := Finset.mem_range.mp hj
        rw [← hαβ, ← pow_add, show j + (2 * t + 1 - 1 - j) = 2 * t by omega]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hU, hD0]
    rw [Finset.sum_eq_single 0]
    · simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one, Int.cast_zero]
      rw [show (A : ℂ) = 2 * α by rw [← hsum, ← hαβ]; ring, mul_pow]; ring
    · intro j _ hj0; simp [zero_pow hj0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · apply mul_left_cancel₀ (show 2 * s ≠ 0 from mul_ne_zero two_ne_zero hs0)
    have h1 : 2 * s * ((2 : ℂ) ^ (2 * t) * (lucasU A B (2 * t + 1) : ℂ)) =
        ((A : ℂ) + s) ^ (2 * t + 1) - ((A : ℂ) - s) ^ (2 * t + 1) := by
      rw [← h2α, ← h2β, mul_pow, mul_pow, ← mul_sub, ← lucasU_binet hsum hprod (2 * t + 1)]
      dsimp only [s]; rw [pow_succ]; ring
    rw [h1, hbin]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hs2]

/-- For every prime `q ≥ 5` and `A, B : ℤ` with `q ∤ B`, if `q ∣ U_q(A, B)` then `q^2 ∤ U_q(A, B)`. -/
lemma not_sq_dvd_lucasU_prime_ge_five {A B : ℤ} {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqB : ¬ ((q : ℤ) ∣ B)) (hqU : (q : ℤ) ∣ lucasU A B q) : ¬ ((q : ℤ) ^ 2 ∣ lucasU A B q) := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hform := two_pow_mul_lucasU_odd A B hq_odd
  set t := (q - 1) / 2
  have ht2 : 2 ≤ t := by omega
  have hrange : (q + 1) / 2 = t + 1 := by omega
  rw [hrange] at hform
  have hqD : (q : ℤ) ∣ lucasDisc A B := by
    have hmid : ∀ j ∈ Finset.range t, (q : ℤ) ∣ (Nat.choose q (2 * j + 1) : ℤ) * A ^ (q - 1 - 2 * j) * lucasDisc A B ^ j := by
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hdvd_c : q ∣ Nat.choose q (2 * j + 1) := Nat.Prime.dvd_choose_self hq (by omega) (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdvd_c) _) _
    have hsum_dvd : (q : ℤ) ∣ ∑ j ∈ Finset.range t,
        (Nat.choose q (2 * j + 1) : ℤ) * A ^ (q - 1 - 2 * j) * lucasDisc A B ^ j :=
      Finset.dvd_sum hmid
    have h2t1 : 2 * t + 1 = q := by obtain ⟨r, hr⟩ := hq_odd; omega
    have hform_split := hform
    rw [Finset.sum_range_succ, h2t1, Nat.choose_self, show q - 1 - 2 * t = 0 by omega,
        pow_zero, Nat.cast_one, one_mul, one_mul] at hform_split
    have hDt : (q : ℤ) ∣ lucasDisc A B ^ t := by
      have h1 : lucasDisc A B ^ t = (2 : ℤ) ^ (q - 1) * lucasU A B q -
          ∑ j ∈ Finset.range t, (Nat.choose q (2 * j + 1) : ℤ) * A ^ (q - 1 - 2 * j) * lucasDisc A B ^ j := by
        linarith
      rw [h1]; exact dvd_sub (dvd_mul_of_dvd_right hqU _) hsum_dvd
    exact Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hDt))
  intro hq2U
  rw [Finset.sum_range_succ', Nat.choose_one_right, mul_zero, Nat.sub_zero, pow_zero, mul_one] at hform
  have htail_dvd : (q : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range t,
      (Nat.choose q (2 * (j + 1) + 1) : ℤ) * A ^ (q - 1 - 2 * (j + 1)) * lucasDisc A B ^ (j + 1) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    by_cases hlast : j + 1 = t
    · rw [hlast]
      have hDt2 : (q : ℤ) ^ 2 ∣ lucasDisc A B ^ t :=
        dvd_trans (pow_dvd_pow (q : ℤ) ht2) (pow_dvd_pow_of_dvd hqD t)
      exact dvd_mul_of_dvd_right hDt2 _
    · have hdvd_c : (q : ℤ) ∣ (Nat.choose q (2 * (j + 1) + 1) : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.Prime.dvd_choose_self hq (by omega) (by omega))
      have hDj : (q : ℤ) ∣ lucasDisc A B ^ (j + 1) := dvd_pow hqD (by omega)
      obtain ⟨c1, hc1⟩ := hdvd_c
      obtain ⟨c2, hc2⟩ := hDj
      refine ⟨c1 * c2 * A ^ (q - 1 - 2 * (j + 1)), ?_⟩
      rw [hc1, hc2]; ring
  have hq2_first : (q : ℤ) ^ 2 ∣ (q : ℤ) * A ^ (q - 1) := by
    have h1 : (q : ℤ) * A ^ (q - 1) = (2 : ℤ) ^ (q - 1) * lucasU A B q -
        ∑ j ∈ Finset.range t, (Nat.choose q (2 * (j + 1) + 1) : ℤ) * A ^ (q - 1 - 2 * (j + 1)) * lucasDisc A B ^ (j + 1) := by
      linarith
    rw [h1]; exact dvd_sub (dvd_mul_of_dvd_right hq2U _) htail_dvd
  have hqA_pow : (q : ℤ) ∣ A ^ (q - 1) := by
    obtain ⟨c, hc⟩ := hq2_first
    exact ⟨c, mul_left_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0) (by linear_combination hc)⟩
  have hqA : (q : ℤ) ∣ A :=
    Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hqA_pow))
  have hq4B : (q : ℤ) ∣ 4 * B := by
    have hqA2 : (q : ℤ) ∣ A ^ 2 := dvd_pow hqA (by decide)
    have : 4 * B = A ^ 2 - lucasDisc A B := by unfold lucasDisc; ring
    rw [this]; exact dvd_sub hqA2 hqD
  have hq4 : ¬ ((q : ℤ) ∣ 4) := fun h => by
    have hnat : q ∣ 4 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide) hnat; omega
  exact hqB (((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq4B).resolve_left hq4)

/-- Valuation-1 bound for general Lucas sequences: for `IsCoprime P Q`, `D ≠ 0`, `n ≥ 4`, `n ≠ 6`,
    and any prime `q ∣ n`, we have `q^2 ∤ lucasCyclotomic n P Q`. -/
@[ualbf_core_theorem]
theorem not_sq_dvd_lucasCyclotomic_of_dvd_index {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n q : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≠ 6) (hq : q.Prime) (hqn : q ∣ n) :
    ¬ ((q : ℤ) ^ 2 ∣ lucasCyclotomic n P Q) := by
  intro hq2_phi
  have hq_phi : (q : ℤ) ∣ lucasCyclotomic n P Q := dvd_trans (dvd_pow_self _ (by decide)) hq2_phi
  have hq_Un : (q : ℤ) ∣ lucasU P Q n := dvd_trans hq_phi (lucasCyclotomic_dvd_lucasU hD (by omega))
  have hqQ : ¬ ((q : ℤ) ∣ Q) := not_dvd_Q_of_dvd_lucasU hcop (by omega) hq hq_Un
  by_cases hq2 : q = 2
  · subst hq2
    by_cases h4n : 4 ∣ n
    · set k := n / 2
      have hk_even : 2 ∣ k := by obtain ⟨c, hc⟩ := h4n; exact ⟨c, by omega⟩
      have hPhi_Vk : lucasCyclotomic n P Q ∣ lucasV P Q k := by
        have h := lucasCyclotomic_dvd_lucasU_quot P Q (g := k) (n := n) (by omega) ⟨2, by omega⟩ (by omega)
        rw [Nat.div_eq_of_eq_mul_left (by omega) (by omega : n = 2 * k)] at h; simpa [lucasU] using h
      have h4Vk : (4 : ℤ) ∣ lucasV P Q k := dvd_trans hq2_phi hPhi_Vk
      set m := k / 2
      have hk_eq : k = 2 * m := by omega
      have hVk_eq : lucasV P Q k = lucasV P Q m ^ 2 - 2 * Q ^ m := by
        rw [hk_eq]
        obtain ⟨α, β, hsum, hprod, _⟩ := exists_lucas_roots P Q
        apply Int.cast_injective (α := ℂ)
        push_cast
        rw [lucasV_binet hsum hprod (2 * m), lucasV_binet hsum hprod m, ← hprod, mul_pow, pow_mul, pow_mul]
        ring
      rw [hVk_eq] at h4Vk
      have h2Vm : (2 : ℤ) ∣ lucasV P Q m := by
        have h2sq : (2 : ℤ) ∣ lucasV P Q m ^ 2 := by
          obtain ⟨c, hc⟩ := h4Vk; exact ⟨2 * c + Q ^ m, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow h2sq
      have h4Vm2 : (4 : ℤ) ∣ lucasV P Q m ^ 2 := by obtain ⟨c, hc⟩ := h2Vm; exact ⟨c ^ 2, by rw [hc]; ring⟩
      have h4_2Q : (4 : ℤ) ∣ 2 * Q ^ m := by
        have : 2 * Q ^ m = lucasV P Q m ^ 2 - (lucasV P Q m ^ 2 - 2 * Q ^ m) := by ring
        rw [this]; exact dvd_sub h4Vm2 h4Vk
      have h2Qm : (2 : ℤ) ∣ Q ^ m := by obtain ⟨c, hc⟩ := h4_2Q; exact ⟨c, by linarith⟩
      exact hqQ (Int.ofNat_dvd_left.mpr
        (Nat.prime_two.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h2Qm)))
    · set m := n / 2
      have hm_odd : ¬ (2 ∣ m) := fun h => h4n (by obtain ⟨c, hc⟩ := h; exact ⟨c, by omega⟩)
      have hm5 : 5 ≤ m := by omega
      have h2Vm : (2 : ℤ) ∣ lucasV P Q m := by
        have h := lucasCyclotomic_dvd_lucasU_quot P Q (g := m) (n := n) (by omega) ⟨2, by omega⟩ (by omega)
        rw [Nat.div_eq_of_eq_mul_left (by omega) (by omega : n = 2 * m)] at h; exact dvd_trans hq_phi (by simpa [lucasU] using h)
      by_cases h2P : (2 : ℤ) ∣ P
      · have hdiv := lucasCyclotomic_dvd_lucasU_quot P Q (g := 2) (by omega) hqn (by omega)
        have h2Um : (2 : ℤ) ∣ lucasU (lucasV P Q 2) (Q ^ 2) m := dvd_trans hq_phi hdiv
        have h2disc : (2 : ℤ) ∣ lucasDisc (lucasV P Q 2) (Q ^ 2) := by
          have hid := lucas_fundamental_identity P Q 2
          unfold lucasDisc at hid ⊢
          have hrew : lucasV P Q 2 ^ 2 - 4 * Q ^ 2 = (P ^ 2 - 4 * Q) * lucasU P Q 2 ^ 2 := by linarith
          rw [hrew, show lucasU P Q 2 = P by simp [lucasU]]
          exact dvd_mul_of_dvd_right (dvd_pow h2P (by decide)) _
        have h2Q2 : ¬ ((2 : ℤ) ∣ Q ^ 2) := fun h => hqQ (Int.prime_two.dvd_of_dvd_pow h)
        obtain ⟨r, hr0, _, _, hUm_eq⟩ := lucasU_zmod_of_dvd_disc Nat.prime_two h2disc h2Q2
        have h0 : (lucasU (lucasV P Q 2) (Q ^ 2) m : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Um
        rw [hUm_eq m] at h0
        have hm0 : (m : ZMod 2) = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hr0)
        exact hm_odd ((ZMod.natCast_eq_zero_iff m 2).mp hm0)
      · have hP1 : (P : ZMod 2) = 1 := by
          have hne : (P : ZMod 2) ≠ 0 := fun h => h2P ((ZMod.intCast_zmod_eq_zero_iff_dvd P 2).mp h)
          have hv := (P : ZMod 2).val_lt
          have hv0 : (P : ZMod 2).val ≠ 0 := fun h0 => hne (by rw [← ZMod.natCast_zmod_val (P : ZMod 2), h0]; simp)
          rw [← ZMod.natCast_zmod_val (P : ZMod 2), show (P : ZMod 2).val = 1 by omega]; simp
        have hQ1 : (Q : ZMod 2) = 1 := by
          have hne : (Q : ZMod 2) ≠ 0 := fun h => hqQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q 2).mp h)
          have hv := (Q : ZMod 2).val_lt
          have hv0 : (Q : ZMod 2).val ≠ 0 := fun h0 => hne (by rw [← ZMod.natCast_zmod_val (Q : ZMod 2), h0]; simp)
          rw [← ZMod.natCast_zmod_val (Q : ZMod 2), show (Q : ZMod 2).val = 1 by omega]; simp
        have hV_per : ∀ j, (lucasV P Q j : ZMod 2) = if j % 3 = 0 then 0 else 1 := by
          intro j; induction j using Nat.strong_induction_on with
          | h j ih =>
            match j with
            | 0 => simp [lucasV]; rfl
            | 1 => simp [lucasV, hP1]
            | 2 => simp [lucasV, hP1, hQ1]; rfl
            | j + 3 =>
              have h1 := ih (j + 2) (by omega)
              have h2 := ih (j + 1) (by omega)
              have hstep : (lucasV P Q (j + 3) : ZMod 2) =
                  (lucasV P Q (j + 2) : ZMod 2) - (lucasV P Q (j + 1) : ZMod 2) := by
                simp [lucasV, hP1, hQ1]
              rw [hstep, h1, h2]
              rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h
              · rw [show (j + 3) % 3 = 0 by omega, show (j + 2) % 3 = 2 by omega,
                    show (j + 1) % 3 = 1 by omega]; simp
              · rw [show (j + 3) % 3 = 1 by omega, show (j + 2) % 3 = 0 by omega,
                    show (j + 1) % 3 = 2 by omega]; simp
              · rw [show (j + 3) % 3 = 2 by omega, show (j + 2) % 3 = 1 by omega,
                    show (j + 1) % 3 = 0 by omega]; simp
        have hVm0 : (lucasV P Q m : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Vm
        rw [hV_per m] at hVm0
        have h3m : 3 ∣ m := by
          by_contra h3
          have hne : m % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
          rw [if_neg hne] at hVm0; exact one_ne_zero hVm0
        have h6n : 6 ∣ n := by obtain ⟨c, hc⟩ := h3m; exact ⟨c, by omega⟩
        have hdiv6 := lucasCyclotomic_dvd_lucasU_quot P Q (g := 6) (by omega) h6n (by omega)
        have h2U6 : (2 : ℤ) ∣ lucasU (lucasV P Q 6) (Q ^ 6) (n / 6) := dvd_trans hq_phi hdiv6
        have h2U_6 : (2 : ℤ) ∣ lucasU P Q 6 := by
          have hU6 : (lucasU P Q 6 : ZMod 2) = 0 := by
            simp [lucasU, hP1, hQ1]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hU6
        have h2disc6 : (2 : ℤ) ∣ lucasDisc (lucasV P Q 6) (Q ^ 6) := by
          have hid := lucas_fundamental_identity P Q 6
          unfold lucasDisc at hid ⊢
          have hrew : lucasV P Q 6 ^ 2 - 4 * Q ^ 6 = (P ^ 2 - 4 * Q) * lucasU P Q 6 ^ 2 := by linarith
          rw [hrew]; exact dvd_mul_of_dvd_right (dvd_pow h2U_6 (by decide)) _
        have h2Q6 : ¬ ((2 : ℤ) ∣ Q ^ 6) := fun h => hqQ (Int.prime_two.dvd_of_dvd_pow h)
        obtain ⟨r, hr0, _, _, hU6_eq⟩ := lucasU_zmod_of_dvd_disc Nat.prime_two h2disc6 h2Q6
        have h0 : (lucasU (lucasV P Q 6) (Q ^ 6) (n / 6) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2U6
        rw [hU6_eq (n / 6)] at h0
        have h2_n6 : 2 ∣ n / 6 := (ZMod.natCast_eq_zero_iff (n / 6) 2).mp
          ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hr0))
        exact h4n (by obtain ⟨c, hc⟩ := h6n; obtain ⟨d, hd⟩ := h2_n6; exact ⟨3 * d, by omega⟩)
  · by_cases hq3 : q = 3
    · subst hq3
      set k := n / 3
      have hk2 : 2 ≤ k := by omega
      have hPhi_U3 : lucasCyclotomic n P Q ∣ lucasU (lucasV P Q k) (Q ^ k) 3 := by
        have h := lucasCyclotomic_dvd_lucasU_quot P Q (g := k) (n := n) (by omega) ⟨3, by omega⟩ (by omega)
        rw [Nat.div_eq_of_eq_mul_left (by omega) (by omega : n = 3 * k)] at h; exact h
      have h9U3 : (9 : ℤ) ∣ lucasV P Q k ^ 2 - Q ^ k := by
        have h := dvd_trans hq2_phi hPhi_U3
        simpa [lucasU, show (3 : ℤ) ^ 2 = 9 by norm_num, mul_sub, sq] using h
      have h3disc : (3 : ℤ) ∣ lucasDisc P Q * lucasU P Q k ^ 2 := by
        have hid := lucas_fundamental_identity P Q k
        unfold lucasDisc at hid ⊢
        have h3U3 : (3 : ℤ) ∣ lucasV P Q k ^ 2 - Q ^ k := dvd_trans ⟨3, by norm_num⟩ h9U3
        have hrew : (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 = (lucasV P Q k ^ 2 - Q ^ k) - 3 * Q ^ k := by linarith
        rw [hrew]; exact dvd_sub h3U3 ⟨Q ^ k, by ring⟩
      by_cases h3Uk : (3 : ℤ) ∣ lucasU P Q k
      · have h9disc : (9 : ℤ) ∣ lucasV P Q k ^ 2 - 4 * Q ^ k := by
          have hid := lucas_fundamental_identity P Q k
          unfold lucasDisc at hid
          have hrew : lucasV P Q k ^ 2 - 4 * Q ^ k = (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 := by linarith
          rw [hrew]
          exact dvd_mul_of_dvd_right (by obtain ⟨c, hc⟩ := h3Uk; exact ⟨c ^ 2, by rw [hc]; ring⟩) _
        have h9_3Q : (9 : ℤ) ∣ 3 * Q ^ k := by
          have : 3 * Q ^ k = (lucasV P Q k ^ 2 - Q ^ k) - (lucasV P Q k ^ 2 - 4 * Q ^ k) := by ring
          rw [this]; exact dvd_sub h9U3 h9disc
        have h3Qk : (3 : ℤ) ∣ Q ^ k := by obtain ⟨c, hc⟩ := h9_3Q; exact ⟨c, by linarith⟩
        exact hqQ (Int.ofNat_dvd_left.mpr
          (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h3Qk)))
      · have h3D : (3 : ℤ) ∣ lucasDisc P Q :=
          ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h3disc).resolve_right (fun h =>
            h3Uk (Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h))))
        obtain ⟨r, hr0, _, _, hU_eq⟩ := lucasU_zmod_of_dvd_disc hq h3D hqQ
        have h3_ndvd_k : ¬ (3 ∣ k) := fun h3k => h3Uk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
          rw [hU_eq k, (ZMod.natCast_eq_zero_iff k 3).mpr h3k, zero_mul]))
        have h3U3 : (3 : ℤ) ∣ lucasU P Q 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
          rw [hU_eq 3]; simp [show (3 : ZMod 3) = 0 by rfl])
        have hdiv3 := lucasCyclotomic_dvd_lucasU_quot P Q (g := 3) (by omega) hqn (by omega)
        have h3Uk3 : (3 : ℤ) ∣ lucasU (lucasV P Q 3) (Q ^ 3) k := dvd_trans hq_phi hdiv3
        have h3disc3 : (3 : ℤ) ∣ lucasDisc (lucasV P Q 3) (Q ^ 3) := by
          have hid := lucas_fundamental_identity P Q 3; unfold lucasDisc at hid ⊢
          have hrew : lucasV P Q 3 ^ 2 - 4 * Q ^ 3 = (P ^ 2 - 4 * Q) * lucasU P Q 3 ^ 2 := by linarith
          rw [hrew]; exact dvd_mul_of_dvd_right (dvd_pow h3U3 (by decide)) _
        have h3Q3 : ¬ ((3 : ℤ) ∣ Q ^ 3) := fun h => hqQ (Int.ofNat_dvd_left.mpr
          (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h)))
        obtain ⟨r3, hr30, _, _, hUk3_eq⟩ := lucasU_zmod_of_dvd_disc hq h3disc3 h3Q3
        have h0 : (lucasU (lucasV P Q 3) (Q ^ 3) k : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3Uk3
        rw [hUk3_eq k] at h0
        exact h3_ndvd_k ((ZMod.natCast_eq_zero_iff k 3).mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hr30)))
    · have hq5 : 5 ≤ q := by
        have h2 := hq.two_le
        have hne4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
        omega
      set k := n / q
      have hmul_qk : q * k = n := Nat.mul_div_cancel' hqn
      have hk_pos : 1 ≤ k := by nlinarith
      by_cases hk1 : k = 1
      · have hnq : n = q := by nlinarith
        have hPhi_eq : lucasCyclotomic q P Q = lucasU P Q q := by
          have h := prod_lucasCyclotomic_eq_lucasU hD (n := q) (by omega)
          have hdiv : q.divisors.erase 1 = {q} := by
            ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_singleton]
            constructor
            · rintro ⟨hd1, ⟨hdq, _⟩⟩; exact (hq.eq_one_or_self_of_dvd d hdq).resolve_left hd1
            · rintro rfl; exact ⟨hq.ne_one, dvd_refl _, hq.ne_zero⟩
          rw [hdiv, Finset.prod_singleton] at h; exact h
        rw [hnq, hPhi_eq] at hq2_phi
        rw [hnq] at hq_Un
        exact not_sq_dvd_lucasU_prime_ge_five hq hq5 hqQ hq_Un hq2_phi
      · have hk2 : 2 ≤ k := by omega
        have hlt_kn : k < n := by nlinarith
        have hPhi_Uq : lucasCyclotomic n P Q ∣ lucasU (lucasV P Q k) (Q ^ k) q := by
          have h := lucasCyclotomic_dvd_lucasU_quot P Q (g := k) hk_pos ⟨q, by linarith⟩ hlt_kn
          rw [show n / k = q by exact Nat.div_eq_of_eq_mul_left (by omega) (by linarith)] at h
          exact h
        have hqQk : ¬ ((q : ℤ) ∣ Q ^ k) := fun h => hqQ (Int.ofNat_dvd_left.mpr
          (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h)))
        exact not_sq_dvd_lucasU_prime_ge_five hq hq5 hqQk (dvd_trans hq_phi hPhi_Uq) (dvd_trans hq2_phi hPhi_Uq)

/-! ### General Size Criterion for Primitive Prime Divisors -/

/-- General size criterion: if `IsCoprime P Q`, `D ≠ 0`, `n ≥ 4`, `n ≠ 6`, and
    `(lucasCyclotomic n P Q).natAbs > ∏ p ∈ n.primeFactors, p`, then `U_n(P, Q)` has a
    primitive prime divisor. -/
@[ualbf_core_theorem]
theorem exists_primitive_of_natAbs_lucasCyclotomic_gt_rad {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≠ 6)
    (hgt : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  set Φ := (lucasCyclotomic n P Q).natAbs
  set rad := ∏ p ∈ n.primeFactors, p
  have hrad_pos : 0 < rad := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hΦ_pos : 0 < Φ := by omega
  have hex_q : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ lucasCyclotomic n P Q ∧ ¬ (q ∣ n) := by
    by_contra h_all
    have hall : ∀ q : ℕ, q.Prime → q ∣ Φ → q ∣ n := fun q hq hqd => by
      by_contra hq_ndvd
      exact h_all ⟨q, hq, Int.ofNat_dvd_left.mpr hqd, hq_ndvd⟩
    have hΦ_dvd_rad : Φ ∣ rad := by
      have hsqfree : ∀ q : ℕ, q.Prime → q ∣ Φ → ¬ (q ^ 2 ∣ Φ) := fun q hq hqd hq2 =>
        not_sq_dvd_lucasCyclotomic_of_dvd_index hcop hD hn4 hn6 hq (hall q hq hqd)
          (by simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mpr hq2)
      have haux : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q ∣ n) →
          (∀ q : ℕ, q.Prime → q ∣ m → ¬ (q ^ 2 ∣ m)) → m ∣ rad := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm hdiv hsq
          by_cases hm1 : m = 1
          · rw [hm1]; exact one_dvd _
          · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
            obtain ⟨m', hm'⟩ := hqm
            have hm'_pos : 0 < m' := by nlinarith [hq.two_le]
            have hq_ndvd_m' : ¬ (q ∣ m') := fun h => hsq q hq ⟨m', hm'⟩ (by
              obtain ⟨c, hc⟩ := h; exact ⟨c, by rw [hm', hc]; ring⟩)
            have hm'_dvd_rad : m' ∣ rad := ih m' (by nlinarith [hq.two_le]) hm'_pos
              (fun r hr hrd => hdiv r hr (dvd_trans hrd ⟨q, by linarith⟩))
              (fun r hr hrd hr2 => hsq r hr (dvd_trans hrd ⟨q, by linarith⟩) (dvd_trans hr2 ⟨q, by linarith⟩))
            have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdiv q hq ⟨m', hm'⟩, by omega⟩
            have hq_dvd_rad : q ∣ rad := Finset.dvd_prod_of_mem _ hq_mem
            have hcop_qm : Nat.Coprime q m' := hq.coprime_iff_not_dvd.mpr hq_ndvd_m'
            rw [hm']
            exact hcop_qm.mul_dvd_of_dvd_of_dvd hq_dvd_rad hm'_dvd_rad
      exact haux Φ hΦ_pos hall hsqfree
    have hle := Nat.le_of_dvd hrad_pos hΦ_dvd_rad
    omega
  obtain ⟨q, hq, hq_dvd, hq_ndvd⟩ := hex_q
  exact ⟨q, isPrimitive_of_dvd_lucasCyclotomic_not_dvd hcop hD (by omega) hq hq_dvd hq_ndvd⟩

/-- Corollary: for `n ≥ 4, n ≠ 6`, `(lucasCyclotomic n P Q).natAbs > n` implies `U_n(P, Q)`
    has a primitive prime divisor. -/
@[ualbf_core_theorem]
theorem exists_primitive_of_natAbs_lucasCyclotomic_gt {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) {n : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≠ 6)
    (hgt : n < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  have hrad_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop hD hn4 hn6 (by omega)

end NumberTheory.BHV
