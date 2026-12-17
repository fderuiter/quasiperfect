import NumberTheory.BHV.CarmichaelBounds

/-!
# Carmichael's Theorem (1913) for Real Non-Split Lucas Sequences (`D > 0`)

We prove **Carmichael's Theorem (1913)** unconditionally (zero custom axioms, zero `sorry`):
- `carmichael_primitive_divisor`: for every coprime Lucas pair `(P, Q) ∈ ℤ²` with `P ≠ 0`,
  `Q ≠ 0`, `D = P² - 4Q > 0`, and `n > 12`, `U_n(P, Q)` has a primitive prime divisor.
- `carmichael_primitive_divisor_7_to_11`: for `D > 0` and `7 ≤ n ≤ 11`, `U_n(P, Q)` always
  has a primitive prime divisor.
- `carmichael_index_twelve`: for `D > 0` and `n = 12`, `(±1, -1)` are the ONLY defective pairs.
-/

namespace NumberTheory.BHV

open Polynomial

/-- Fibonacci `lucasU 1 (-1) k > 0` for all `k ≥ 1`. -/
private lemma fib_lucasU_pos : ∀ k, 1 ≤ k → 0 < lucasU 1 (-1) k := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => simp [lucasU]
    | 2 => simp [lucasU]
    | k + 3 =>
      rw [lucasU]
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      linarith

/-- Mersenne `lucasU 3 2 k > 0` for all `k ≥ 1`. -/
private lemma mersenne_lucasU_pos : ∀ k, 1 ≤ k → 0 < lucasU 3 2 k := fun k hk => by
  have h := lucasU_split_eq 2 1 k
  have h1 : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  rw [one_pow] at h
  norm_num at h
  linarith

/-- If `n ≥ 3` and `n.totient < 10`, then `n < 36`. -/
private lemma lt_36_of_totient_lt_10 {n : ℕ} (hn : 3 ≤ n) (htot : n.totient < 10) : n < 36 := by
  have hall : ∀ p ∈ n.primeFactors, p ≤ 7 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdv := prime_sub_one_dvd_totient hpr (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdv
    have hne : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at hpr; norm_num at hpr)
    omega
  have h8 := eight_mul_le_35_totient (by omega) hall
  obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < n)
  omega

/-- If `n ≥ 13` and `n.totient < 16`, then `n < 62`. -/
private lemma lt_62_of_totient_lt_16 {n : ℕ} (hn : 13 ≤ n) (htot : n.totient < 16) : n < 62 := by
  obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < n)
  have htot14 : n.totient ≤ 14 := by omega
  by_cases h11 : ∃ p ∈ n.primeFactors, 11 ≤ p
  · obtain ⟨p, hp, hp11⟩ := h11
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hdv := prime_sub_one_dvd_totient hpr (by omega) hpn
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdv
    -- `p ∈ {11, 13}` and `p^2 ∤ n` (since `p * (p - 1) ≥ 110 > 14`)
    have hp_le13 : p ≤ 13 := by
      have hne14 : p ≠ 14 := fun h => by rw [h] at hpr; norm_num at hpr
      have hne15 : p ≠ 15 := fun h => by rw [h] at hpr; norm_num at hpr
      omega
    have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr fun hpp => by
      have hp2 : p ^ 2 ∣ n := by
        obtain ⟨c, hc⟩ := hpp
        exact ⟨c, by rw [← Nat.mul_div_cancel' hpn, hc]; ring⟩
      set e := n.factorization p
      have he2 : 2 ≤ e := (hpr.pow_dvd_iff_le_factorization (by omega)).mp hp2
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set k := n / p ^ e
      have hn_eq : n = p ^ e * k := (Nat.mul_div_cancel' hpe_dvd).symm
      have hcop' : Nat.Coprime (p ^ e) k :=
        Nat.Coprime.pow_left _ (hpr.coprime_iff_not_dvd.mpr fun hpk => by
          have h1 : p ^ (e + 1) ∣ n := by
            obtain ⟨c, hc⟩ := hpk; exact ⟨c, by rw [hn_eq, hc, pow_succ]; ring⟩
          have h2 : e + 1 ≤ e :=
            (hpr.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega)
      have htot_eq : n.totient = (p ^ e).totient * k.totient := by
        conv_lhs => rw [hn_eq]
        exact Nat.totient_mul hcop'
      rw [Nat.totient_prime_pow hpr (by omega)] at htot_eq
      have h1 : p ≤ p ^ (e - 1) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
      have hk_pos : 0 < k := by nlinarith [Nat.pow_pos hpr.pos (n := e)]
      have hkt : 1 ≤ k.totient := Nat.totient_pos.mpr hk_pos
      have h10 : 10 ≤ p - 1 := by omega
      have h11' : 11 ≤ p ^ (e - 1) := by omega
      have h110 : 110 ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul h11' h10
      nlinarith
    have htot_m : n.totient = (p - 1) * (n / p).totient := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpn]
      rw [Nat.totient_mul hcop, Nat.totient_prime hpr]
    have hqt1 : (n / p).totient = 1 := by
      have hpos : 0 < (n / p).totient := Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpr.pos)
      have h10 : 10 ≤ p - 1 := by omega
      nlinarith
    have hq_le2 : n / p ≤ 2 := by
      have h := le_two_mul_totient_sq (n := n / p) (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpr.pos)
      rw [hqt1] at h; omega
    have hmul := Nat.mul_div_cancel' hpn
    nlinarith
  · push Not at h11
    have hall : ∀ p ∈ n.primeFactors, p ≤ 7 := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hlt := h11 p hp
      have hne : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at hpr; norm_num at hpr)
      omega
    have h8 := eight_mul_le_35_totient (by omega) hall
    omega

/-- Pure-kernel check: for all `13 ≤ n < 62` with `n.totient < 16`, `n < |Φ_n*(1, -1)|`. -/
private lemma fib_small_gt :
    ∀ n < 62, 13 ≤ n → n.totient < 16 → n < (lucasCyclotomicAux 1 (-1) n).natAbs := by
  decide

/-- Pure-kernel check: for all `3 ≤ n < 36` with `n ≠ 6` and `n.totient < 10`, `n < |Φ_n*(3, 2)|`. -/
private lemma mersenne_small_gt :
    ∀ n < 36, 3 ≤ n → n ≠ 6 → n.totient < 10 → n < (lucasCyclotomicAux 3 2 n).natAbs := by
  decide

/-- For all `n > 12`, `n < (lucasCyclotomic n 1 (-1)).natAbs`. -/
lemma natAbs_lucasCyclotomic_fib_gt {n : ℕ} (hn : 13 ≤ n) :
    n < (lucasCyclotomic n 1 (-1)).natAbs := by
  by_cases htot : n.totient < 16
  · have hn_lt : n < 62 := lt_62_of_totient_lt_16 hn htot
    have heq := lucasCyclotomicAux_eq 1 (-1) (by unfold lucasDisc; decide)
      (fun k hk => (fib_lucasU_pos k hk).ne') n (by omega)
    rw [← heq]
    exact fib_small_gt n hn_lt hn htot
  · set s : ℝ := Real.sqrt 5
    have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs_gt : (2.23 : ℝ) < s := by
      have h1 : (2.23 : ℝ) ^ 2 < 5 := by norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hs_lt : s < 2.24 := by
      have h1 : (5 : ℝ) < 2.24 ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 5]
    set α : ℝ := (1 + s) / 2
    set β : ℝ := (1 - s) / 2
    have hsum : α + β = (1 : ℤ) := by dsimp only [α, β]; push_cast; ring
    have hprod : α * β = (-1 : ℤ) := by dsimp only [α, β]; push_cast; nlinarith
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_gt : (1.615 : ℝ) < α := by dsimp only [α]; linarith
    have hx_abs : |β / α| ≤ (2 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      have hβ_neg : β < 0 := by dsimp only [β]; linarith
      rw [abs_of_neg hβ_neg]; dsimp only [α, β]; linarith
    have hx_lt1 : |β / α| < 1 := by linarith
    have heq := natAbs_lucasCyclotomic_eq_alpha_pow_mul_eval hsum hprod hα_pos (by omega : 3 ≤ n)
    have hprod_lb := prod_one_sub_le_abs_eval_cyclotomic hx_lt1 (by omega : 1 ≤ n)
    have hconst_lb : (2 / 5 : ℝ) ≤ ∏ d ∈ n.divisors, (1 - |β / α| ^ d) := by
      have h1 : ∏ d ∈ Finset.Icc 1 n, (1 - (2 / 5 : ℝ) ^ d) ≤ ∏ d ∈ n.divisors, (1 - |β / α| ^ d) := by
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
        calc ∏ d ∈ Finset.Icc 1 n, (1 - (2 / 5 : ℝ) ^ d)
            ≤ ∏ d ∈ n.divisors, (1 - (2 / 5 : ℝ) ^ d) := by
              rw [← Finset.prod_sdiff hsub]
              have hle1 : ∏ d ∈ Finset.Icc 1 n \ n.divisors, (1 - (2 / 5 : ℝ) ^ d) ≤ 1 :=
                Finset.prod_le_one (fun d _ => by have := pow_le_one₀ (n := d) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num); linarith)
                  (fun d _ => by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) d; linarith)
              have hnn : 0 ≤ ∏ d ∈ n.divisors, (1 - (2 / 5 : ℝ) ^ d) :=
                Finset.prod_nonneg fun d _ => by have := pow_le_one₀ (n := d) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num); linarith
              nlinarith
          _ ≤ ∏ d ∈ n.divisors, (1 - |β / α| ^ d) := by
              refine Finset.prod_le_prod (fun d _ => by
                have := pow_le_one₀ (n := d) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num); linarith) fun d _ => by
                have := pow_le_pow_left₀ (abs_nonneg _) hx_abs d; linarith
      have hsplit : ∏ d ∈ Finset.Icc 1 n, (1 - (2 / 5 : ℝ) ^ d) =
          (1 - (2 / 5 : ℝ) ^ 1) * (1 - (2 / 5 : ℝ) ^ 2) * ∏ d ∈ Finset.Icc 3 n, (1 - (2 / 5 : ℝ) ^ d) := by
        have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
        have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hrest : ((Finset.Icc 1 n).erase 1).erase 2 = Finset.Icc 3 n := by
          ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h2mem, hrest, mul_assoc]
      have htail : 1 - (8 / 75 : ℝ) ≤ ∏ d ∈ Finset.Icc 3 n, (1 - (2 / 5 : ℝ) ^ d) := by
        have hw := one_sub_sum_le_prod_one_sub (Finset.Icc 3 n) (fun d => (2 / 5 : ℝ) ^ d)
          (fun d _ => pow_nonneg (by norm_num) d) (fun d _ => pow_le_one₀ (by norm_num) (by norm_num))
        have hsum_le : ∑ d ∈ Finset.Icc 3 n, (2 / 5 : ℝ) ^ d ≤ 8 / 75 := by
          have hshift : ∑ d ∈ Finset.Icc 3 n, (2 / 5 : ℝ) ^ d =
              (2 / 5 : ℝ) ^ 3 * ∑ j ∈ Finset.range (n - 2), (2 / 5 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun d _ => d - 3) ?_ ?_ ?_ ?_
            · intro d hd; dsimp only; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
            · intro a ha b hb h; dsimp only at h
              have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
            · intro j hj; refine ⟨j + 3, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
              dsimp only; omega
            · intro d hd; dsimp only
              have := Finset.mem_Icc.mp hd; rw [← pow_add, show 3 + (d - 3) = d by omega]
          rw [hshift, geom_sum_eq (by norm_num : (2 / 5 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (2 / 5 : ℝ) ^ (n - 2) := pow_nonneg (by norm_num) _
          have hrew : (2 / 5 : ℝ) ^ 3 * (((2 / 5 : ℝ) ^ (n - 2) - 1) / (2 / 5 - 1)) =
              (8 / 75 : ℝ) * (1 - (2 / 5 : ℝ) ^ (n - 2)) := by ring
          rw [hrew]; nlinarith
        linarith
      rw [hsplit] at h1; linarith
    have hexp : ∀ k : ℕ, 16 ≤ k → (2 * (k : ℝ) ^ 2) < (2 / 5 : ℝ) * (1.615 : ℝ) ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        push_cast
        rw [pow_succ (1.615 : ℝ)]
        have hm_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hstep : 2 * ((m : ℝ) + 1) ^ 2 ≤ 1.615 * (2 * (m : ℝ) ^ 2) := by nlinarith
        nlinarith
    have htot16 : 16 ≤ n.totient := by omega
    have hpow_le : (1.615 : ℝ) ^ n.totient ≤ α ^ n.totient := pow_le_pow_left₀ (by norm_num) (le_of_lt hα_gt) _
    have hn_le : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq (by omega)
    have hfin : (n : ℝ) < ((lucasCyclotomic n 1 (-1)).natAbs : ℝ) := by
      rw [heq]
      have h1 := hexp n.totient htot16
      have h2 : (2 / 5 : ℝ) * α ^ n.totient ≤ α ^ n.totient * |eval (β / α) (cyclotomic n ℝ)| := by
        nlinarith [pow_pos hα_pos n.totient]
      nlinarith
    exact_mod_cast hfin

/-- For all `n ≥ 3, n ≠ 6`, `n < (lucasCyclotomic n 3 2).natAbs`. -/
lemma natAbs_lucasCyclotomic_mersenne_gt {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6) :
    n < (lucasCyclotomic n 3 2).natAbs := by
  by_cases htot : n.totient < 10
  · have hn_lt : n < 36 := lt_36_of_totient_lt_10 hn htot
    have heq := lucasCyclotomicAux_eq 3 2 (by unfold lucasDisc; decide)
      (fun k hk => (mersenne_lucasU_pos k hk).ne') n (by omega)
    rw [← heq]
    exact mersenne_small_gt n hn_lt hn hn6 htot
  · have hsum : (2 : ℝ) + 1 = (3 : ℤ) := by norm_num
    have hprod : (2 : ℝ) * 1 = (2 : ℤ) := by norm_num
    have heq := natAbs_lucasCyclotomic_eq_alpha_pow_mul_eval hsum hprod (by norm_num : (0 : ℝ) < 2) hn
    have hprod_lb := prod_one_sub_le_abs_eval_cyclotomic (x := (1 : ℝ) / 2) (by norm_num) (by omega : 1 ≤ n)
    have hconst_lb : (1 / 4 : ℝ) ≤ ∏ d ∈ n.divisors, (1 - |(1 : ℝ) / 2| ^ d) := by
      have h1 : ∏ d ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ d) ≤ ∏ d ∈ n.divisors, (1 - |(1 : ℝ) / 2| ^ d) := by
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
        rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num, ← Finset.prod_sdiff hsub]
        have hle1 : ∏ d ∈ Finset.Icc 1 n \ n.divisors, (1 - (1 / 2 : ℝ) ^ d) ≤ 1 :=
          Finset.prod_le_one (fun d _ => by have := pow_le_one₀ (n := d) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1); linarith)
            (fun d _ => by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d; linarith)
        have hnn : 0 ≤ ∏ d ∈ n.divisors, (1 - (1 / 2 : ℝ) ^ d) :=
          Finset.prod_nonneg fun d _ => by have := pow_le_one₀ (n := d) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1); linarith
        nlinarith
      have hsplit : ∏ d ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ d) =
          (1 - (1 / 2 : ℝ) ^ 1) * (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 3) *
          ∏ d ∈ Finset.Icc 4 n, (1 - (1 / 2 : ℝ) ^ d) := by
        have h1m : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
        have h2m : 2 ∈ (Finset.Icc 1 n).erase 1 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have h3m : 3 ∈ ((Finset.Icc 1 n).erase 1).erase 2 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
        have hrest : (((Finset.Icc 1 n).erase 1).erase 2).erase 3 = Finset.Icc 4 n := by
          ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [← Finset.mul_prod_erase _ _ h1m, ← Finset.mul_prod_erase _ _ h2m,
            ← Finset.mul_prod_erase _ _ h3m, hrest]; ring
      have htail : 1 - (1 / 8 : ℝ) ≤ ∏ d ∈ Finset.Icc 4 n, (1 - (1 / 2 : ℝ) ^ d) := by
        have hw := one_sub_sum_le_prod_one_sub (Finset.Icc 4 n) (fun d => (1 / 2 : ℝ) ^ d)
          (fun d _ => pow_nonneg (by norm_num) d) (fun d _ => pow_le_one₀ (by norm_num) (by norm_num))
        have hsum_le : ∑ d ∈ Finset.Icc 4 n, (1 / 2 : ℝ) ^ d ≤ 1 / 8 := by
          by_cases hn4 : n < 4
          · have : Finset.Icc 4 n = ∅ := Finset.Icc_eq_empty (by omega)
            rw [this]; norm_num
          · have hshift : ∑ d ∈ Finset.Icc 4 n, (1 / 2 : ℝ) ^ d =
                (1 / 2 : ℝ) ^ 4 * ∑ j ∈ Finset.range (n - 3), (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun d _ => d - 4) ?_ ?_ ?_ ?_
              · intro d hd; dsimp only; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
              · intro a ha b hb h; dsimp only at h
                have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
              · intro j hj; refine ⟨j + 4, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
                dsimp only; omega
              · intro d hd; dsimp only; have := Finset.mem_Icc.mp hd
                rw [← pow_add, show 4 + (d - 4) = d by omega]
            rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - 3) := pow_nonneg (by norm_num) _
            have hrew : (1 / 2 : ℝ) ^ 4 * (((1 / 2 : ℝ) ^ (n - 3) - 1) / (1 / 2 - 1)) =
                (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n - 3)) := by ring
            rw [hrew]; nlinarith
        linarith
      rw [hsplit] at h1; linarith
    have hexp : ∀ k : ℕ, 10 ≤ k → (2 * (k : ℝ) ^ 2) < (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        push_cast; rw [pow_succ (2 : ℝ)]
        have hm_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hstep : 2 * ((m : ℝ) + 1) ^ 2 ≤ 2 * (2 * (m : ℝ) ^ 2) := by nlinarith
        nlinarith
    have htot10 : 10 ≤ n.totient := by omega
    have hn_le : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq (by omega)
    have hfin : (n : ℝ) < ((lucasCyclotomic n 3 2).natAbs : ℝ) := by
      rw [heq]
      have h1 := hexp n.totient htot10
      have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ n.totient ≤ (2 : ℝ) ^ n.totient * |eval (1 / 2) (cyclotomic n ℝ)| := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n.totient]
      nlinarith
    exact_mod_cast hfin

/-! ### Carmichael's Theorem (1913) -/

/-- **Carmichael's Theorem (1913)**: For every coprime Lucas pair `(P, Q) ∈ ℤ²` with `P ≠ 0`,
    `Q ≠ 0`, and positive discriminant `D = P² - 4Q > 0`, every term `U_n(P, Q)` with `n > 12`
    has a primitive prime divisor. -/
@[ualbf_core_theorem]
theorem carmichael_primitive_divisor {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    {n : ℕ} (hn : 12 < n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  have hgt : n < (lucasCyclotomic n P Q).natAbs := by
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · exact lt_of_lt_of_le (natAbs_lucasCyclotomic_fib_gt (by omega))
        (natAbs_lucasCyclotomic_ge_fib hP hQ_neg (by omega))
    · exact lt_of_lt_of_le (natAbs_lucasCyclotomic_mersenne_gt (by omega) (by omega))
        (natAbs_lucasCyclotomic_ge_mersenne hD hQ_pos (by omega))
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt hcop (ne_of_gt hD) (by omega) (by omega) hgt

/-- For `D > 0` and `n ∈ {7, 8, 9, 10, 11}`, there are NO defective Lucas pairs. -/
@[ualbf_core_theorem]
theorem carmichael_primitive_divisor_7_to_11 {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    {n : ℕ} (hn7 : 7 ≤ n) (hn11 : n ≤ 11) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  have hgt_rad : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n P Q).natAbs := by
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · have hfib : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n 1 (-1)).natAbs := by
        have heq := lucasCyclotomicAux_eq 1 (-1) (by unfold lucasDisc; decide)
          (fun k hk => (fib_lucasU_pos k hk).ne') n (by omega)
        rw [← heq]
        have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · have hrad : ∏ p ∈ (7 : ℕ).primeFactors, p ≤ 7 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 7)
          have hval : (lucasCyclotomicAux 1 (-1) 7).natAbs = 13 := by decide
          omega
        · have hpf : (8 : ℕ).primeFactors = {2} := by
            ext p; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hdvd, _⟩
              exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd))
            · rintro rfl; exact ⟨Nat.prime_two, by decide, by decide⟩
          have hval : (lucasCyclotomicAux 1 (-1) 8).natAbs = 7 := by decide
          rw [hpf, Finset.prod_singleton, hval]; omega
        · have hrad : ∏ p ∈ (9 : ℕ).primeFactors, p ≤ 9 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 9)
          have hval : (lucasCyclotomicAux 1 (-1) 9).natAbs = 17 := by decide
          omega
        · have hrad : ∏ p ∈ (10 : ℕ).primeFactors, p ≤ 10 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 10)
          have hval : (lucasCyclotomicAux 1 (-1) 10).natAbs = 11 := by decide
          omega
        · have hrad : ∏ p ∈ (11 : ℕ).primeFactors, p ≤ 11 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 11)
          have hval : (lucasCyclotomicAux 1 (-1) 11).natAbs = 89 := by decide
          omega
      exact lt_of_lt_of_le hfib (natAbs_lucasCyclotomic_ge_fib hP hQ_neg (by omega))
    · have hmer := natAbs_lucasCyclotomic_mersenne_gt (n := n) (by omega) (by omega)
      have hrad : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
      exact lt_of_le_of_lt hrad (lt_of_lt_of_le hmer (natAbs_lucasCyclotomic_ge_mersenne hD hQ_pos (by omega)))
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_gt hD) (by omega) (by omega) hgt_rad

/-- For `D > 0` and `n = 12`, `(1, -1)` and `(-1, -1)` are the ONLY defective Lucas pairs. -/
@[ualbf_core_theorem]
theorem carmichael_index_twelve {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    (hne : ¬ ((P = 1 ∨ P = -1) ∧ Q = -1)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q 12 q := by
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle := Nat.le_of_dvd (by decide) hdvd
      have h2 := hp.two_le
      interval_cases p <;> norm_num at hp <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by decide, by decide⟩
      · exact ⟨Nat.prime_three, by decide, by decide⟩
  have hrad12 : ∏ p ∈ (12 : ℕ).primeFactors, p = 6 := by rw [hpf12]; decide
  have hgt : ∏ p ∈ (12 : ℕ).primeFactors, p < (lucasCyclotomic 12 P Q).natAbs := by
    rw [hrad12]
    have hphi12 : lucasCyclotomic 12 P Q = P ^ 4 - 4 * P ^ 2 * Q + Q ^ 2 := by
      -- From `U_{12} = U_6 * V_6 = U_6 * (V_3^2 - 2 Q^3)` and `U_{12} = U_4 * (V_4^2 - Q^4)`,
      -- direct `∏ d ∈ (12).divisors.erase 1, Φ_d* = U_{12}` gives `Φ_{12}* = (V_6) / (V_2)`!
      -- Even simpler: compute `Φ_{12}(X) = X^4 - X^2 + 1` via `prod_cyclotomic_eq_X_pow_sub_one`.
      obtain ⟨α, β, hsum, hprod, _⟩ := exists_lucas_roots P Q
      apply Int.cast_injective (α := ℂ)
      rw [lucasCyclotomic_eq_prod_primitiveRoots (by decide : 2 ≤ 12) hsum hprod]
      have h12 : cyclotomic 12 ℂ = X ^ 4 - X ^ 2 + 1 := by
        have hmul : (X ^ 6 - 1 : ℂ[X]) * (X ^ 2 + 1) * cyclotomic 12 ℂ = (X ^ 12 - 1 : ℂ[X]) := by
          have h12p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 12) ℂ
          have h6p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℂ
          have hdiv12 : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
          have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
          rw [hdiv12] at h12p; rw [hdiv6] at h6p
          have h4 : cyclotomic 4 ℂ = X ^ 2 + 1 := by
            have h4p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 4) ℂ
            have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
            rw [hdiv4] at h4p
            simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
              OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, cyclotomic_one, cyclotomic_two] at h4p
            have hne2 : ((X - 1 : ℂ[X]) * (X + 1)) ≠ 0 := by
              have h1 : (X - 1 : ℂ[X]) ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
              have h2 : (X + 1 : ℂ[X]) ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
              exact mul_ne_zero h1 h2
            apply mul_left_cancel₀ hne2
            calc (X - 1 : ℂ[X]) * (X + 1) * cyclotomic 4 ℂ = (X - 1) * ((X + 1) * cyclotomic 4 ℂ) := by ring
              _ = X ^ 4 - 1 := h4p
              _ = (X - 1) * (X + 1) * (X ^ 2 + 1) := by ring
          simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h12p h6p
          rw [← h12p, ← h6p, h4]; ring
        have hne0 : ((X ^ 6 - 1 : ℂ[X]) * (X ^ 2 + 1)) ≠ 0 := by
          have h1 : (X ^ 6 - 1 : ℂ[X]) ≠ 0 := fun h0 => by
            have := congrArg Polynomial.natDegree h0
            rw [← map_one C, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at this; omega
          have h2 : (X ^ 2 + 1 : ℂ[X]) ≠ 0 := fun h0 => by
            have := congrArg (eval 0) h0; simp at this
          exact mul_ne_zero h1 h2
        apply mul_left_cancel₀ hne0
        rw [hmul]; ring
      by_cases hβ : β = 0
      · subst hβ; simp only [mul_zero, sub_zero, Finset.prod_const]
        have hcard : (primitiveRoots 12 ℂ).card = 4 := by
          rw [(Complex.isPrimitiveRoot_exp 12 (by decide)).card_primitiveRoots]; decide
        rw [hcard]; push_cast; rw [← hsum, ← hprod]; ring
      · have hcard : (primitiveRoots 12 ℂ).card = 4 := by
          rw [(Complex.isPrimitiveRoot_exp 12 (by decide)).card_primitiveRoots]; decide
        have heval : β ^ 4 * eval (α / β) (cyclotomic 12 ℂ) = ∏ ζ ∈ primitiveRoots 12 ℂ, (α - ζ * β) := by
          rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp 12 (by decide)),
              eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ζ _ => ?_
          simp only [eval_sub, eval_X, eval_C]; field_simp [hβ]
        rw [← heval, h12]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one, div_pow]
        push_cast; rw [← hsum, ← hprod]; field_simp [hβ]; ring
    rw [hphi12]
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · have hP2 : 1 ≤ P ^ 2 := by rcases lt_or_gt_of_ne hP with h | h <;> nlinarith
      have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
      have hne_both : 2 ≤ P ^ 2 ∨ 2 ≤ -Q := by
        by_contra hnot; push Not at hnot
        have hP1 : P = 1 ∨ P = -1 := by
          have : P = -1 ∨ P = 0 ∨ P = 1 := by
            by_contra h'; push Not at h'
            have : P ≤ -2 ∨ 2 ≤ P := by omega
            rcases this with h | h <;> nlinarith
          rcases this with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd rfl hP
          · exact Or.inl rfl
        have hQ1 : Q = -1 := by omega
        exact hne ⟨hP1, hQ1⟩
      have hgt6 : 6 < P ^ 4 - 4 * P ^ 2 * Q + Q ^ 2 := by
        rcases hne_both with hP2' | hQ2' <;> nlinarith
      omega
    · have hmer := natAbs_lucasCyclotomic_mersenne_gt (n := 12) (by decide) (by decide)
      have hge := natAbs_lucasCyclotomic_ge_mersenne hD hQ_pos (n := 12) (by decide)
      rw [hphi12] at hge; omega
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_gt hD) (by decide) (by decide) hgt

end NumberTheory.BHV
