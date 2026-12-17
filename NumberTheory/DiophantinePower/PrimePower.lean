import NumberTheory.DiophantinePower.SmallPowers
import Mathlib.Data.Nat.Choose.Dvd

/-!
# General Odd-Prime Power Equation `2m² + 1 = yᵖ` via `q`-adic Descent
-/

namespace NumberTheory.DiophantinePower

/-! ### Part 2b: General Odd-Prime Power Equation `2m² + 1 = yᵖ` via `q`-adic Descent -/

/-- Powers of the imaginary unit `ω = √(-2) = ⟨0, 1⟩` in `Zsqrtd (-2)` at even exponents. -/
private lemma sqrtd_unit_pow_two_mul (j : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd (-2)) ^ (2 * j)) = (((-2 : ℤ) ^ j : ℤ) : Zsqrtd (-2)) := by
  induction j with
  | zero =>
    ext <;> simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, ih, pow_two]
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, pow_succ]
      ring
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      ring

/-- Powers of `ω = √(-2)` at odd exponents have zero real part. -/
private lemma sqrtd_unit_pow_two_mul_add_one_re (j : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd (-2)) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, sqrtd_unit_pow_two_mul, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

/-- Split a sum over `range (2 * n)` into even and odd index pairs. -/
private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
    ring

/-- Real part of a `Finset.sum` in `Zsqrtd (-2)` is the sum of the real parts. -/
private lemma zsqrtd_sum_re {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd (-2)) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Real part of `(a + b√(-2)) ^ (2k + 1)` expanded via the binomial theorem. -/
private lemma zsqrtd_pow_odd_re (a b : ℤ) (k : ℕ) :
    ((⟨a, b⟩ : Zsqrtd (-2)) ^ (2 * k + 1)).re =
      a * ∑ j ∈ Finset.range (k + 1),
        (((2 * k + 1).choose (2 * j) : ℤ) * a ^ (2 * (k - j)) * (-2) ^ j * b ^ (2 * j)) := by
  have hsplit : (⟨a, b⟩ : Zsqrtd (-2)) = (b : Zsqrtd (-2)) * ⟨0, 1⟩ + (a : Zsqrtd (-2)) := by
    ext <;> simp
  rw [hsplit, add_pow, zsqrtd_sum_re]
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sum_range_two_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hodd :
      (((b : Zsqrtd (-2)) * ⟨0, 1⟩) ^ (2 * j + 1) *
          (a : Zsqrtd (-2)) ^ (2 * k + 1 - (2 * j + 1)) *
          ((2 * k + 1).choose (2 * j + 1) : Zsqrtd (-2))).re = 0 := by
    rw [mul_pow, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_natCast]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      sqrtd_unit_pow_two_mul_add_one_re]
    ring
  have heven :
      (((b : Zsqrtd (-2)) * ⟨0, 1⟩) ^ (2 * j) *
          (a : Zsqrtd (-2)) ^ (2 * k + 1 - 2 * j) *
          ((2 * k + 1).choose (2 * j) : Zsqrtd (-2))).re =
        a * (((2 * k + 1).choose (2 * j) : ℤ) * a ^ (2 * (k - j)) * (-2) ^ j * b ^ (2 * j)) := by
    rw [mul_pow, sqrtd_unit_pow_two_mul, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_natCast,
        ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, Zsqrtd.re_intCast]
    have hexp : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hodd, add_zero, heven]

/-- Combinatorial absorption identity:
    `2j * (2j - 1) * C(p, 2j) = p * (p - 1) * C(p - 2, 2j - 2)` for `1 ≤ j` and `2j ≤ p`. -/
private lemma choose_two_mul_absorption {p j : ℕ} (hj : 1 ≤ j) (hjp : 2 * j ≤ p) :
    2 * j * (2 * j - 1) * p.choose (2 * j) = p * (p - 1) * (p - 2).choose (2 * j - 2) := by
  have h1 : p.choose (2 * j) * (2 * j) = p * (p - 1).choose (2 * j - 1) := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (2 * j - 1)
    rw [show p - 1 + 1 = p by omega, show 2 * j - 1 + 1 = 2 * j by omega] at h
    linarith
  have h2 : (p - 1).choose (2 * j - 1) * (2 * j - 1) = (p - 1) * (p - 2).choose (2 * j - 2) := by
    have h := Nat.add_one_mul_choose_eq (p - 2) (2 * j - 2)
    rw [show p - 2 + 1 = p - 1 by omega, show 2 * j - 2 + 1 = 2 * j - 1 by omega] at h
    linarith
  calc 2 * j * (2 * j - 1) * p.choose (2 * j)
      = (p.choose (2 * j) * (2 * j)) * (2 * j - 1) := by ring
    _ = p * ((p - 1).choose (2 * j - 1) * (2 * j - 1)) := by rw [h1]; ring
    _ = p * (p - 1) * (p - 2).choose (2 * j - 2) := by rw [h2]; ring

/-- Exponential growth bound `2 * j < 3 ^ (2 * j - 2)` for every `j ≥ 2`. -/
private lemma two_mul_lt_three_pow_sub_two {j : ℕ} (hj : 2 ≤ j) :
    2 * j < 3 ^ (2 * j - 2) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow : 3 ^ (2 * (j + 1) - 2) = 9 * 3 ^ (2 * j - 2) := by
      rw [show 2 * (j + 1) - 2 = (2 * j - 2) + 2 by omega, pow_add]
      ring
    omega

/-- Strict `q`-adic valuation gap for the binomial terms in the real part of `(1 + b√(-2))ᵖ`:
    if `q` is prime and `q ∣ B`, then for every `j ≥ 2` with `2 * j < p`,
    `v_q(p * (p - 1) * B ^ 2) < v_q(C(p, 2 * j) * 2 ^ j * B ^ (2 * j))`. -/
private lemma valuation_gap_term {p B q j : ℕ} (hp : 3 ≤ p) (hq : q.Prime)
    (hB : B ≠ 0) (hqB : q ∣ B) (hj : 2 ≤ j) (hjp : 2 * j < p) :
    (p * (p - 1) * B ^ 2).factorization q <
      (p.choose (2 * j) * 2 ^ j * B ^ (2 * j)).factorization q := by
  set A1 := p * (p - 1) * B ^ 2
  set Aj := p.choose (2 * j) * 2 ^ j * B ^ (2 * j)
  have hchoose_pos : 0 < p.choose (2 * j) := Nat.choose_pos (by omega)
  have hchoose2_pos : 0 < (p - 2).choose (2 * j - 2) := Nat.choose_pos (by omega)
  have hp_ne : p ≠ 0 := by omega
  have hp1_ne : p - 1 ≠ 0 := by omega
  have hA1_ne : A1 ≠ 0 := mul_ne_zero (mul_ne_zero hp_ne hp1_ne) (pow_ne_zero 2 hB)
  have hAj_ne : Aj ≠ 0 :=
    mul_ne_zero (mul_ne_zero hchoose_pos.ne' (pow_ne_zero j (by omega))) (pow_ne_zero (2 * j) hB)
  have h2j_ne : 2 * j ≠ 0 := by omega
  have h2j1_ne : 2 * j - 1 ≠ 0 := by omega
  have hBpow_ne : B ^ (2 * j - 2) ≠ 0 := pow_ne_zero _ hB
  have h2pow_ne : 2 ^ j ≠ 0 := pow_ne_zero _ (by omega)
  have habs := choose_two_mul_absorption (by omega : 1 ≤ j) (by omega : 2 * j ≤ p)
  have hmul_eq : 2 * j * (2 * j - 1) * Aj =
      A1 * (p - 2).choose (2 * j - 2) * 2 ^ j * B ^ (2 * j - 2) := by
    dsimp only [A1, Aj]
    have hBsplit : B ^ (2 * j) = B ^ 2 * B ^ (2 * j - 2) := by
      rw [← pow_add, show 2 + (2 * j - 2) = 2 * j by omega]
    calc 2 * j * (2 * j - 1) * (p.choose (2 * j) * 2 ^ j * B ^ (2 * j))
        = (2 * j * (2 * j - 1) * p.choose (2 * j)) * 2 ^ j * B ^ (2 * j) := by ring
      _ = (p * (p - 1) * (p - 2).choose (2 * j - 2)) * 2 ^ j * (B ^ 2 * B ^ (2 * j - 2)) := by
          rw [habs, hBsplit]
      _ = p * (p - 1) * B ^ 2 * (p - 2).choose (2 * j - 2) * 2 ^ j * B ^ (2 * j - 2) := by ring
  have hfac_eq :
      (2 * j).factorization q + (2 * j - 1).factorization q + Aj.factorization q =
        A1.factorization q + ((p - 2).choose (2 * j - 2)).factorization q +
          j * (2 : ℕ).factorization q + (2 * j - 2) * B.factorization q := by
    have h := congr_arg (fun n => n.factorization q) hmul_eq
    simp only [Nat.factorization_mul (by positivity : 2 * j * (2 * j - 1) ≠ 0) hAj_ne,
      Nat.factorization_mul h2j_ne h2j1_ne,
      Nat.factorization_mul (by positivity : A1 * (p - 2).choose (2 * j - 2) * 2 ^ j ≠ 0) hBpow_ne,
      Nat.factorization_mul (by positivity : A1 * (p - 2).choose (2 * j - 2) ≠ 0) h2pow_ne,
      Nat.factorization_mul hA1_ne hchoose2_pos.ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
    exact h
  have he_ge1 : 1 ≤ B.factorization q :=
    Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hq, hqB, hB⟩))
  have hmul_ge : 2 * j - 2 ≤ (2 * j - 2) * B.factorization q :=
    Nat.le_mul_of_pos_right _ (by omega)
  by_cases hq2 : q = 2
  · subst hq2
    have h2_val : (2 : ℕ).factorization 2 = 1 := by
      rw [Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
    have hodd_val : (2 * j - 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      omega
    have h2j_val : (2 * j).factorization 2 = 1 + j.factorization 2 := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, h2_val]
    have hj_val_lt : j.factorization 2 < j := by
      calc j.factorization 2 < 2 ^ (j.factorization 2) := Nat.lt_two_pow_self
        _ ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
    rw [h2_val, hodd_val, h2j_val] at hfac_eq
    omega
  · have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
    have hnot_both : ¬ (q ∣ 2 * j ∧ q ∣ 2 * j - 1) := by
      rintro ⟨h1, h2⟩
      have hsub : q ∣ 2 * j - (2 * j - 1) := Nat.dvd_sub h1 h2
      rw [show 2 * j - (2 * j - 1) = 1 by omega] at hsub
      exact hq.not_dvd_one hsub
    have hsum_le_pow :
        q ^ ((2 * j).factorization q + (2 * j - 1).factorization q) ≤ 2 * j := by
      by_cases hd1 : q ∣ 2 * j
      · have hnd2 : ¬ (q ∣ 2 * j - 1) := fun hd2 => hnot_both ⟨hd1, hd2⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
        exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (2 * j) q)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd1, zero_add]
        calc q ^ ((2 * j - 1).factorization q) ≤ 2 * j - 1 :=
              Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (2 * j - 1) q)
          _ ≤ 2 * j := by omega
    have hlt_pow :
        q ^ ((2 * j).factorization q + (2 * j - 1).factorization q) < q ^ (2 * j - 2) := by
      calc q ^ ((2 * j).factorization q + (2 * j - 1).factorization q)
          ≤ 2 * j := hsum_le_pow
        _ < 3 ^ (2 * j - 2) := two_mul_lt_three_pow_sub_two hj
        _ ≤ q ^ (2 * j - 2) := Nat.pow_le_pow_left hq_ge3 _
    have hval_lt : (2 * j).factorization q + (2 * j - 1).factorization q < 2 * j - 2 :=
      (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt_pow
    omega

/-- Norm of a power in `Zsqrtd (-2)` equals the power of the norm. -/
private lemma norm_pow_z2 (z : Zsqrtd (-2)) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

/-- Universal odd-prime Diophantine power theorem over `ℕ`:
    if `2 * m ^ 2 + 1 = y ^ p` with `p` an odd prime and `m ≠ 0`, then `y = 3` and `p % 4 = 1`.
    Proved unconditionally via `q`-adic valuation descent on the real part of
    `1 + m√(-2) = (a + b√(-2))ᵖ` in the UFD `ℤ[√(-2)]`. -/
@[ualbf_core_theorem]
theorem two_mul_sq_add_one_eq_pow_prime {m y p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm : m ≠ 0) (heq : 2 * m ^ 2 + 1 = y ^ p) :
    y = 3 ∧ p % 4 = 1 := by
  have hp_ge3 : 3 ≤ p := by
    have hp2 := hp.two_le
    obtain ⟨k, hk⟩ := hp_odd
    omega
  obtain ⟨k, hk_eq⟩ := hp_odd
  have hk_ge1 : 1 ≤ k := by omega
  obtain ⟨a, b, hab⟩ := exists_pow_eq_one_add_sqrtd ⟨k, hk_eq⟩ heq
  -- Norm comparison gives y = a^2 + 2 * b^2
  have hy_norm : (y : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    have hnorm := congr_arg Zsqrtd.norm hab
    rw [norm_pow_z2, norm_zsqrtd_neg_two, norm_zsqrtd_neg_two] at hnorm
    have hcast : ((2 * m ^ 2 + 1 : ℕ) : ℤ) = ((y ^ p : ℕ) : ℤ) := by exact_mod_cast heq
    have hpow_eq : (y : ℤ) ^ p = (a ^ 2 + 2 * b ^ 2) ^ p := by
      push_cast at hcast
      linarith
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have hab0 : (0 : ℤ) ≤ a ^ 2 + 2 * b ^ 2 := by positivity
    have hnat_eq : y ^ p = (a ^ 2 + 2 * b ^ 2).toNat ^ p := by
      have h1 : ((y ^ p : ℕ) : ℤ) = (((a ^ 2 + 2 * b ^ 2).toNat ^ p : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hab0]
        exact hpow_eq
      exact_mod_cast h1
    have hynat : y = (a ^ 2 + 2 * b ^ 2).toNat :=
      Nat.pow_left_injective hp.ne_zero hnat_eq
    rw [hynat, Int.toNat_of_nonneg hab0]
  -- Real part expansion
  have hre : a * ∑ j ∈ Finset.range (k + 1),
      ((p.choose (2 * j) : ℤ) * a ^ (2 * (k - j)) * (-2) ^ j * b ^ (2 * j)) = 1 := by
    have h := (congr_arg Zsqrtd.re hab).symm
    rw [hk_eq, zsqrtd_pow_odd_re] at h
    simpa only [← hk_eq] using h
  have ha_cases : a = 1 ∨ a = -1 := by
    have hdvd : a ∣ 1 := ⟨_, hre.symm⟩
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdvd)
  have ha_sq : a ^ 2 = 1 := by
    rcases ha_cases with rfl | rfl <;> norm_num
  -- Define the real-part binomial terms T j = C(p, 2j) * (-2)^j * b^(2j)
  let T : ℕ → ℤ := fun j => (p.choose (2 * j) : ℤ) * (-2) ^ j * b ^ (2 * j)
  have hre_T : a * ∑ j ∈ Finset.range (k + 1), T j = 1 := by
    have hsum_eq :
        ∑ j ∈ Finset.range (k + 1),
            ((p.choose (2 * j) : ℤ) * a ^ (2 * (k - j)) * (-2) ^ j * b ^ (2 * j)) =
          ∑ j ∈ Finset.range (k + 1), T j := by
      apply Finset.sum_congr rfl
      intro j _
      have hapow : a ^ (2 * (k - j)) = 1 := by
        rw [pow_mul, ha_sq, one_pow]
      dsimp only [T]
      rw [hapow, mul_one]
    rwa [hsum_eq] at hre
  have hsplit0 : ∑ j ∈ Finset.range (k + 1), T j = 1 + ∑ j ∈ Finset.Ico 1 (k + 1), T j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
    have hT0 : T 0 = 1 := by dsimp only [T]; simp
    rw [hT0]
  -- Rule out a = -1 modulo p
  have ha_eq1 : a = 1 := by
    rcases ha_cases with rfl | rfl
    · rfl
    · exfalso
      have hsum_neg2 : ∑ j ∈ Finset.Ico 1 (k + 1), T j = -2 := by linarith
      have hp_dvd_sum : (p : ℤ) ∣ ∑ j ∈ Finset.Ico 1 (k + 1), T j := by
        apply Finset.dvd_sum
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hchoose_dvd : p ∣ p.choose (2 * j) :=
          Nat.Prime.dvd_choose_self hp (by omega) (by omega)
        have hcast_dvd : (p : ℤ) ∣ (p.choose (2 * j) : ℤ) := Int.ofNat_dvd.mpr hchoose_dvd
        dsimp only [T]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcast_dvd _) _
      rw [hsum_neg2] at hp_dvd_sum
      have hp_dvd_2 : p ∣ 2 := by
        have h : (p : ℤ) ∣ (2 : ℤ) := dvd_neg.mp hp_dvd_sum
        exact Int.ofNat_dvd.mp h
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
      omega
  -- With a = 1, we have b ≠ 0 and -T 1 = ∑_{j=2}^k T j
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    rw [ha_eq1, hb0] at hab
    have h1 : (⟨1, 0⟩ : Zsqrtd (-2)) = 1 := by ext <;> simp
    rw [h1, one_pow] at hab
    have him := congr_arg Zsqrtd.im hab
    simp at him
    exact hm him
  have hsum_zero : ∑ j ∈ Finset.Ico 1 (k + 1), T j = 0 := by
    rw [ha_eq1, one_mul, hsplit0] at hre_T
    linarith
  have hT1_eq : -T 1 = ∑ j ∈ Finset.Ico 2 (k + 1), T j := by
    have hsplit1 :
        ∑ j ∈ Finset.Ico 1 (k + 1), T j = T 1 + ∑ j ∈ Finset.Ico 2 (k + 1), T j := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]
    linarith
  have hT1_val : -T 1 = (p : ℤ) * ((p - 1 : ℕ) : ℤ) * b ^ 2 := by
    dsimp only [T]
    have hch2 : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
    have hch2_z : (2 : ℤ) * (p.choose 2 : ℤ) = (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      exact_mod_cast hch2
    calc -((p.choose (2 * 1) : ℤ) * (-2) ^ 1 * b ^ (2 * 1))
        = ((2 : ℤ) * (p.choose 2 : ℤ)) * b ^ 2 := by ring
      _ = (p : ℤ) * ((p - 1 : ℕ) : ℤ) * b ^ 2 := by rw [hch2_z]
  -- Show b.natAbs = 1 via q-adic valuation descent
  have hb_natAbs_eq1 : b.natAbs = 1 := by
    by_contra hb_ne1
    have hB_ne0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb_ne0
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hb_ne1
    set A1 := p * (p - 1) * b.natAbs ^ 2
    have hA1_ne0 : A1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) (by omega)) (pow_ne_zero 2 hB_ne0)
    set v1 := A1.factorization q
    have hT1_natAbs : (-T 1).natAbs = A1 := by
      rw [hT1_val]
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, A1]
    have hdvd_rhs : (q : ℤ) ^ (v1 + 1) ∣ ∑ j ∈ Finset.Ico 2 (k + 1), T j := by
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hgap : v1 < (p.choose (2 * j) * 2 ^ j * b.natAbs ^ (2 * j)).factorization q :=
        valuation_gap_term hp_ge3 hq_prime hB_ne0 hq_dvd hj.1 (by omega)
      have hq_pow_dvd_nat : q ^ (v1 + 1) ∣ p.choose (2 * j) * 2 ^ j * b.natAbs ^ (2 * j) :=
        dvd_trans (Nat.pow_dvd_pow q (by omega))
          (Nat.ordProj_dvd (p.choose (2 * j) * 2 ^ j * b.natAbs ^ (2 * j)) q)
      have hTj_natAbs : (T j).natAbs = p.choose (2 * j) * 2 ^ j * b.natAbs ^ (2 * j) := by
        dsimp only [T]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
        norm_num
      rw [← hTj_natAbs] at hq_pow_dvd_nat
      exact Int.natAbs_dvd.mp (by simpa [Int.natAbs_pow] using Int.ofNat_dvd.mpr hq_pow_dvd_nat)
    rw [← hT1_eq] at hdvd_rhs
    have hdvd_A1 : q ^ (v1 + 1) ∣ A1 := by
      rw [← hT1_natAbs]
      exact Int.ofNat_dvd.mp (by simpa [Int.natAbs_pow] using Int.dvd_natAbs.mpr hdvd_rhs)
    have hle : v1 + 1 ≤ v1 := (hq_prime.pow_dvd_iff_le_factorization hA1_ne0).mp hdvd_A1
    omega
  have hb_sq : b ^ 2 = 1 := by
    have h1 : (b.natAbs : ℤ) ^ 2 = 1 := by rw [hb_natAbs_eq1]; norm_num
    simpa only [Int.natAbs_sq] using h1
  have hy3 : y = 3 := by
    rw [ha_eq1, hb_sq] at hy_norm
    omega
  -- Exclude p % 4 = 3 via 2-adic valuation (4 divides every j >= 2 term, but not T 1)
  have hp_mod4 : p % 4 = 1 := by
    have h4_dvd_rhs : (4 : ℤ) ∣ ∑ j ∈ Finset.Ico 2 (k + 1), T j := by
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h4_pow : (4 : ℤ) ∣ (-2 : ℤ) ^ j := by
        refine ⟨(-2 : ℤ) ^ (j - 2), ?_⟩
        calc (-2 : ℤ) ^ j = (-2 : ℤ) ^ (2 + (j - 2)) := by rw [Nat.add_sub_cancel' hj.1]
          _ = (-2 : ℤ) ^ 2 * (-2 : ℤ) ^ (j - 2) := by rw [pow_add]
          _ = 4 * (-2 : ℤ) ^ (j - 2) := by norm_num
      dsimp only [T]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4_pow _) _
    rw [← hT1_eq, hT1_val, hb_sq, mul_one] at h4_dvd_rhs
    have h4_nat : 4 ∣ p * (p - 1) := by exact_mod_cast h4_dvd_rhs
    obtain ⟨c, hc⟩ := h4_nat
    have hp_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp_cases with h1 | h3
    · exact h1
    · exfalso
      have hmod : (p * (p - 1)) % 4 = 2 := by
        rw [Nat.mul_mod, h3, show (p - 1) % 4 = 2 by omega]
      rw [hc] at hmod
      omega
  exact ⟨hy3, hp_mod4⟩


end NumberTheory.DiophantinePower
