import NumberTheory.EulerProduct
import Quasiperfect.PrasadSunitha
import Quasiperfect.CoprimePartitionOmega
/-!
# Smallest Prime Factor Bounds and Forced Prime Prefixes for Quasiperfect Numbers

Proves unconditional general and active-frontier upper bounds on the smallest prime
factors `p₁(N)`, `p₂(N)`, `p₃(N)` and forced prime prefixes of quasiperfect numbers `N`,
with zero `sorry`, zero custom axioms, and zero `native_decide`:

1. `qpn_minPrime_ge_3`, `qpn_minPrime_general_bound`, `qpn_minPrime_mod6_general_bound`,
   and `qpn_minPrime_mod6_res1_bound`:
   Every quasiperfect number has `3 ≤ p₁(N)`, `3 * p₁(N) < 2 * ω(N) + 6`,
   `7 * p₁(N) < 3 * ω(N) + 28`, and `7 * p₁(N) < 3 * ω(N) + 21` when `p₁(N) ≡ 1 (mod 6)`.
2. `qpn_omega_eq_7_minPrime_eq_3`, `qpn_omega_eq_7_secondPrime_le_13`,
   `qpn_omega_eq_7_bounds`, and `qpn_omega_eq_7_thirdPrime_le_67`:
   If `ω(N) = 7`, then `p₁(N) = 3`, `p₂(N) ≤ 13`, and `p₃(N) ≤ 67`.
3. Smallest-prime ceiling ladder:
   - `qpn_omega_eq_9_minPrime_eq_3`: If `ω(N) = 9`, then `p₁(N) = 3`.
   - `qpn_omega_le_15_minPrime_le_5` (and corollary `qpn_omega_le_14_minPrime_le_5`):
     If `ω(N) ≤ 15`, then `p₁(N) ≤ 5`.
   - `qpn_omega_le_27_minPrime_le_7` (and corollary `qpn_omega_le_26_minPrime_le_7`):
     If `ω(N) ≤ 27`, then `p₁(N) ≤ 7`.
   - `qpn_omega_le_41_minPrime_le_11`: If `ω(N) ≤ 41`, then `p₁(N) ≤ 11`.
   - `qpn_omega_le_61_minPrime_le_13`: If `ω(N) ≤ 61`, then `p₁(N) ≤ 13`.
4. `qpn_omega_eq_8_minPrime_eq_3`, `qpn_omega_eq_8_secondPrime_le_13`, and
   `qpn_omega_eq_8_bounds`: If `ω(N) = 8`, then `p₁(N) = 3` and `p₂(N) ≤ 13`.
5. `qpn_coprime_3_omega_le_11_dvd_35`:
   If `gcd(N, 3) = 1` and `ω(N) ≤ 11`, then `35 ∣ N`.
-/

namespace UALBF.QPN.SmallestPrimeBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha

/-- Every prime factor of a quasiperfect number is at least 3, since `N` is odd. -/
lemma qpn_prime_ge_3 {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have h_ne_2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1
    omega
  have h_ge_2 := hprime.two_le
  omega

/-- Every quasiperfect number has at least 3 distinct prime factors (since the largest
    product of `p / (p - 1)` over at most two odd primes is `(3/2) * (5/4) = 15/8 < 2`). -/
private lemma qpn_omega_ge_three {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 ≤ N.primeFactors.card := by
  by_contra hlt
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  have h_le_15_8 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 15 / 8 := by
    have h_ratio_le : ∀ {p m : ℕ}, 2 ≤ m → m ≤ p →
        (p : ℚ) / ((p : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) :=
      fun hm hle => NumberTheory.EulerProduct.euler_factor_le_of_le hm hle
    have h_nonneg : ∀ p ∈ N.primeFactors, (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast qpn_prime_ge_3 h_qpn hp
      exact div_nonneg (by linarith) (by linarith)
    by_cases h3 : 3 ∈ N.primeFactors
    · rw [← Finset.mul_prod_erase N.primeFactors _ h3]
      have hcard_er : (N.primeFactors.erase 3).card ≤ 1 := by
        have := Finset.card_erase_of_mem h3
        omega
      have h_er_le : ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 5 / 4 := by
        rcases Finset.card_le_one.mp hcard_er |> fun h =>
            (N.primeFactors.erase 3).eq_empty_or_nonempty with hemp | ⟨q, hq⟩
        · rw [hemp, Finset.prod_empty]; norm_num
        · have hsing : N.primeFactors.erase 3 = {q} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => Finset.card_le_one.mp hcard_er x hx q hq⟩
          rw [hsing, Finset.prod_singleton]
          have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
          have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
          have hq_ge3 : 3 ≤ q := qpn_prime_ge_3 h_qpn hq_mem
          have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_ne4 : q ≠ 4 := by rintro rfl; revert hq_prime; decide
          have hq_ge5 : 5 ≤ q := by omega
          have hr := h_ratio_le (by decide : 2 ≤ 5) hq_ge5
          norm_num at hr
          exact hr
      have h3_val : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = 3 / 2 := by norm_num
      rw [h3_val]
      linarith
    · have h_all_5 : ∀ p ∈ N.primeFactors, 5 ≤ p := by
        intro p hp
        have hp_ge3 := qpn_prime_ge_3 h_qpn hp
        have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp)
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_ne4 : p ≠ 4 := by rintro rfl; revert hp_pr; decide
        omega
      have h_le_pow : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
          ((5 : ℚ) / 4) ^ N.primeFactors.card := by
        calc ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))
            ≤ ∏ _p ∈ N.primeFactors, ((5 : ℚ) / 4) := by
              apply Finset.prod_le_prod h_nonneg
              intro p hp
              have hr := h_ratio_le (by decide : 2 ≤ 5) (h_all_5 p hp)
              norm_num at hr
              exact hr
          _ = ((5 : ℚ) / 4) ^ N.primeFactors.card := Finset.prod_const _
      have h_pow_le : ((5 : ℚ) / 4) ^ N.primeFactors.card ≤ ((5 : ℚ) / 4) ^ 2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [h_le_pow, h_pow_le]
  linarith

/-- Every quasiperfect number has at least one prime factor (in fact at least 3). -/
lemma qpn_primeFactors_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N.primeFactors.Nonempty :=
  Finset.card_pos.mp (by have := qpn_omega_ge_three h_qpn; omega)

/-- The smallest prime factor `p₁(N)` of a quasiperfect number `N`, defined via `Finset.min'`. -/
noncomputable def minPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  N.primeFactors.min' (qpn_primeFactors_nonempty h_qpn)

/-- Erasing `p₁(N)` from `N.primeFactors` leaves a nonempty set (since `ω(N) ≥ 3`). -/
lemma qpn_erase_minPrime_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N.primeFactors.erase (minPrime h_qpn)).Nonempty := by
  have h3 := qpn_omega_ge_three h_qpn
  have hmem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have hcard : (N.primeFactors.erase (minPrime h_qpn)).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hmem
  exact Finset.card_pos.mp (by omega)

/-- The second smallest prime factor `p₂(N)` of a quasiperfect number `N`. -/
noncomputable def secondPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  (N.primeFactors.erase (minPrime h_qpn)).min' (qpn_erase_minPrime_nonempty h_qpn)

/-- Erasing `p₁(N)` and `p₂(N)` from `N.primeFactors` leaves a nonempty set (since `ω(N) ≥ 3`). -/
lemma qpn_erase_two_primes_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).Nonempty := by
  have h3 := qpn_omega_ge_three h_qpn
  have hmem1 : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have hmem2 : secondPrime h_qpn ∈ N.primeFactors.erase (minPrime h_qpn) := Finset.min'_mem _ _
  have hcard1 : (N.primeFactors.erase (minPrime h_qpn)).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hmem1
  have hcard2 : ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).card =
      (N.primeFactors.erase (minPrime h_qpn)).card - 1 :=
    Finset.card_erase_of_mem hmem2
  exact Finset.card_pos.mp (by omega)

/-- The third smallest prime factor `p₃(N)` of a quasiperfect number `N`. -/
noncomputable def thirdPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).min'
    (qpn_erase_two_primes_nonempty h_qpn)

/-- The smallest prime factor of any quasiperfect number is at least 3 (`2 ∉ N.primeFactors`). -/
@[ualbf_core_theorem]
theorem qpn_minPrime_ge_3 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 ≤ minPrime h_qpn :=
  qpn_prime_ge_3 h_qpn (Finset.min'_mem _ _)

/-- General unconditional upper bound on the smallest prime factor of any quasiperfect
    number `N`: `3 * p₁(N) < 2 * ω(N) + 6`. Follows from `qpn_prod_ratio_gt_two` (`2 < ∏ p/(p-1)`)
    and the Layer 1 odd-integer telescoping bound `odd_euler_prod_sq_lt`. -/
@[ualbf_core_theorem]
theorem qpn_minPrime_general_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 * minPrime h_qpn < 2 * N.primeFactors.card + 6 := by
  have h_ne : N.primeFactors.Nonempty := qpn_primeFactors_nonempty h_qpn
  have h_m_ge3 : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  have h_odd : ∀ p ∈ N.primeFactors, p % 2 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hge3 := qpn_prime_ge_3 h_qpn hp
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h_ge : ∀ p ∈ N.primeFactors, minPrime h_qpn ≤ p :=
    fun p hp => Finset.min'_le N.primeFactors p hp
  have h_sq_lt := NumberTheory.EulerProduct.odd_euler_prod_sq_lt
    N.primeFactors (minPrime h_qpn) h_m_ge3 h_ne h_odd h_ge
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  have h_four_lt : (4 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 := by
    nlinarith
  have h_lt : (4 : ℚ) < ((minPrime h_qpn : ℚ) + 2 * (N.primeFactors.card : ℚ) - 2) /
      ((minPrime h_qpn : ℚ) - 2) :=
    lt_trans h_four_lt h_sq_lt
  have hm_q : (3 : ℚ) ≤ (minPrime h_qpn : ℚ) := by exact_mod_cast h_m_ge3
  have hm2_pos : (0 : ℚ) < (minPrime h_qpn : ℚ) - 2 := by linarith
  rw [lt_div_iff₀ hm2_pos] at h_lt
  have h_q : (3 * (minPrime h_qpn : ℚ)) < 2 * (N.primeFactors.card : ℚ) + 6 := by linarith
  exact_mod_cast h_q

/-- Helper: every prime `p ≥ 5` satisfies `p % 6 = 1 ∨ p % 6 = 5`. -/
private lemma prime_ge_5_mod_6 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  omega

/-- Sharper mod-6 general upper bound on the smallest prime factor when `p₁(N) ≡ 1 (mod 6)`:
    `7 * p₁(N) < 3 * ω(N) + 21`. Follows from `qpn_prod_ratio_gt_two` (`8 < (∏ p/(p-1))^3`)
    and `NumberTheory.EulerProduct.mod6_euler_prod_cube_lt_mod1`. -/
@[ualbf_core_theorem]
theorem qpn_minPrime_mod6_res1_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_mod1 : minPrime h_qpn % 6 = 1) :
    7 * minPrime h_qpn < 3 * N.primeFactors.card + 21 := by
  have h_ne : N.primeFactors.Nonempty := qpn_primeFactors_nonempty h_qpn
  have h_m_ge3 : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  have h_m_ge7 : 7 ≤ minPrime h_qpn := by omega
  have h_ge : ∀ p ∈ N.primeFactors, minPrime h_qpn ≤ p :=
    fun p hp => Finset.min'_le N.primeFactors p hp
  have h_cop : ∀ p ∈ N.primeFactors, p % 6 = 1 ∨ p % 6 = 5 := by
    intro p hp
    exact prime_ge_5_mod_6 (Nat.prime_of_mem_primeFactors hp) (by have := h_ge p hp; omega)
  have h_cube_lt := NumberTheory.EulerProduct.mod6_euler_prod_cube_lt_mod1
    N.primeFactors (minPrime h_qpn) h_m_ge7 h_mod1 h_ne h_cop h_ge
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  have h_eight_lt : (8 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 := by
    have h4 : (4 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 := by nlinarith
    nlinarith
  have h_lt : (8 : ℚ) < ((minPrime h_qpn : ℚ) + 3 * (N.primeFactors.card : ℚ) - 3) /
      ((minPrime h_qpn : ℚ) - 3) :=
    lt_trans h_eight_lt h_cube_lt
  have hm_q : (7 : ℚ) ≤ (minPrime h_qpn : ℚ) := by exact_mod_cast h_m_ge7
  have hm3_pos : (0 : ℚ) < (minPrime h_qpn : ℚ) - 3 := by linarith
  rw [lt_div_iff₀ hm3_pos] at h_lt
  have h_q : (7 * (minPrime h_qpn : ℚ)) < 3 * (N.primeFactors.card : ℚ) + 21 := by linarith
  exact_mod_cast h_q

/-- Unconditional mod-6 general upper bound on the smallest prime factor of any quasiperfect
    number `N`: `7 * p₁(N) < 3 * ω(N) + 28`. Tightens `qpn_minPrime_general_bound` from
    asymptotic slope `2/3` to `3/7` for all `ω(N) ≥ 13`. -/
@[ualbf_core_theorem]
theorem qpn_minPrime_mod6_general_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    7 * minPrime h_qpn < 3 * N.primeFactors.card + 28 := by
  by_cases hm3 : minPrime h_qpn = 3
  · rw [hm3]; omega
  · have h_ne : N.primeFactors.Nonempty := qpn_primeFactors_nonempty h_qpn
    have h_m_mem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
    have h_m_prime : (minPrime h_qpn).Prime := Nat.prime_of_mem_primeFactors h_m_mem
    have h_m_ge3 : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
    have h_m_ne4 : minPrime h_qpn ≠ 4 := by
      intro h4; rw [h4] at h_m_prime; revert h_m_prime; decide
    have h_m_ge5 : 5 ≤ minPrime h_qpn := by omega
    have h_m_mod6 : minPrime h_qpn % 6 = 1 ∨ minPrime h_qpn % 6 = 5 :=
      prime_ge_5_mod_6 h_m_prime h_m_ge5
    rcases h_m_mod6 with h_mod1 | h_mod5
    · have h := qpn_minPrime_mod6_res1_bound h_qpn h_mod1
      omega
    · have h_ge : ∀ p ∈ N.primeFactors, minPrime h_qpn ≤ p :=
        fun p hp => Finset.min'_le N.primeFactors p hp
      have h_cop : ∀ p ∈ N.primeFactors, p % 6 = 1 ∨ p % 6 = 5 := by
        intro p hp
        exact prime_ge_5_mod_6 (Nat.prime_of_mem_primeFactors hp) (by have := h_ge p hp; omega)
      have h_cube_lt := NumberTheory.EulerProduct.mod6_euler_prod_cube_lt_mod5
        N.primeFactors (minPrime h_qpn) h_m_ge5 h_mod5 h_ne h_cop h_ge
      have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
      have h_eight_lt : (8 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 := by
        have h4 : (4 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 := by nlinarith
        nlinarith
      have h_lt : (8 : ℚ) < ((minPrime h_qpn : ℚ) + 3 * (N.primeFactors.card : ℚ) - 4) /
          ((minPrime h_qpn : ℚ) - 4) :=
        lt_trans h_eight_lt h_cube_lt
      have hm_q : (5 : ℚ) ≤ (minPrime h_qpn : ℚ) := by exact_mod_cast h_m_ge5
      have hm4_pos : (0 : ℚ) < (minPrime h_qpn : ℚ) - 4 := by linarith
      rw [lt_div_iff₀ hm4_pos] at h_lt
      have h_q : (7 * (minPrime h_qpn : ℚ)) < 3 * (N.primeFactors.card : ℚ) + 28 := by linarith
      exact_mod_cast h_q

/-- If `N` is quasiperfect with `ω(N) = 7`, then its smallest prime factor is `p₁(N) = 3`.
    Parameterized on `OmegaBoundsHyp`; instantiated unconditionally in Layer 3. -/
theorem qpn_omega_eq_7_minPrime_eq_3_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h10 := h_bounds.cop3_ge10 h_qpn h_coprime
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- If `N` is quasiperfect with `ω(N) = 9`, then its smallest prime factor is `p₁(N) = 3`.
    Parameterized on `OmegaBoundsHyp`; instantiated unconditionally in Layer 3. -/
theorem qpn_omega_eq_9_minPrime_eq_3_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 9) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h10 := h_bounds.cop3_ge10 h_qpn h_coprime
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- If `N` is quasiperfect with `ω(N) ≤ 15`, then `p₁(N) ≤ 5`.
    Parameterized on `OmegaBoundsHyp`; instantiated unconditionally in Layer 3. -/
theorem qpn_omega_le_15_minPrime_le_5_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ 15) :
    minPrime h_qpn ≤ 5 := by
  have h35 : 3 ∣ N ∨ 5 ∣ N := by
    by_contra h_neither
    push Not at h_neither
    have h_cop3 : N.Coprime 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_neither.1).symm
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h_neither.2).symm
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h16 := h_bounds.cop15_ge16 h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
    omega
  rcases h35 with h3 | h5
  · have h3_mem : 3 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
    have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
    omega
  · have h5_mem : 5 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
    exact Finset.min'_le N.primeFactors 5 h5_mem

/-- If `N` is quasiperfect with `ω(N) ≤ 14`, then `p₁(N) ≤ 5`.
    Parameterized on `OmegaBoundsHyp`; instantiated unconditionally in Layer 3. -/
theorem qpn_omega_le_14_minPrime_le_5_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ 14) :
    minPrime h_qpn ≤ 5 :=
  qpn_omega_le_15_minPrime_le_5_of_cert h_bounds h_qpn (by omega)

/-- If `N` is quasiperfect with `ω(N) ≤ 27`, then `p₁(N) ≤ 7`.
    Parameterized on the `gcd(N, 105) = 1 → ω(N) ≥ 28` certificate bound. -/
theorem qpn_omega_le_27_minPrime_le_7_of_cert
    (h_cop105_bound : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 105 = 1 → 28 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ 27) :
    minPrime h_qpn ≤ 7 := by
  by_contra h_gt
  have h_not3 : ¬(3 ∣ N) := fun h => by
    have hmem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 hmem
    omega
  have h_not5 : ¬(5 ∣ N) := fun h => by
    have hmem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 5 := Finset.min'_le N.primeFactors 5 hmem
    omega
  have h_not7 : ¬(7 ∣ N) := fun h => by
    have hmem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 7 := Finset.min'_le N.primeFactors 7 hmem
    omega
  have h_cop3 : N.Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not3).symm
  have h_cop5 : N.Coprime 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h_not5).symm
  have h_cop7 : N.Coprime 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h_not7).symm
  have h_cop105 : N.gcd 105 = 1 := ((h_cop3.mul_right h_cop5).mul_right h_cop7).gcd_eq_one
  have h28 := h_cop105_bound h_qpn h_cop105
  omega

/-- If `N` is quasiperfect with `ω(N) ≤ 26`, then `p₁(N) ≤ 7`. -/
theorem qpn_omega_le_26_minPrime_le_7_of_cert
    (h_cop105_bound : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 105 = 1 → 28 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ 26) :
    minPrime h_qpn ≤ 7 :=
  qpn_omega_le_27_minPrime_le_7_of_cert h_cop105_bound h_qpn (by omega)

/-- If `N` is quasiperfect with `ω(N) ≤ 41`, then `p₁(N) ≤ 11`.
    Parameterized on the `gcd(N, 1155) = 1 → ω(N) ≥ 42` certificate bound. -/
theorem qpn_omega_le_41_minPrime_le_11_of_cert
    (h_cop1155_bound : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 1155 = 1 → 42 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ 41) :
    minPrime h_qpn ≤ 11 := by
  by_contra h_gt
  have h_not3 : ¬(3 ∣ N) := fun h => by
    have hmem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 hmem
    omega
  have h_not5 : ¬(5 ∣ N) := fun h => by
    have hmem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 5 := Finset.min'_le N.primeFactors 5 hmem
    omega
  have h_not7 : ¬(7 ∣ N) := fun h => by
    have hmem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 7 := Finset.min'_le N.primeFactors 7 hmem
    omega
  have h_not11 : ¬(11 ∣ N) := fun h => by
    have hmem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 11 := Finset.min'_le N.primeFactors 11 hmem
    omega
  have h_cop3 : N.Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not3).symm
  have h_cop5 : N.Coprime 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h_not5).symm
  have h_cop7 : N.Coprime 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h_not7).symm
  have h_cop11 : N.Coprime 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr h_not11).symm
  have h_cop1155 : N.gcd 1155 = 1 :=
    (((h_cop3.mul_right h_cop5).mul_right h_cop7).mul_right h_cop11).gcd_eq_one
  have h42 := h_cop1155_bound h_qpn h_cop1155
  omega

/-- If `N` is quasiperfect with `ω(N) ≤ 61`, then `p₁(N) ≤ 13`.
    Follows by contraposition of `qpn_coprime_15015_omega_bound` (`ω(N) ≥ 62`). -/
@[ualbf_core_theorem]
theorem qpn_omega_le_61_minPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 61) :
    minPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_not3 : ¬(3 ∣ N) := fun h => by
    have hmem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 hmem
    omega
  have h_not5 : ¬(5 ∣ N) := fun h => by
    have hmem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 5 := Finset.min'_le N.primeFactors 5 hmem
    omega
  have h_not7 : ¬(7 ∣ N) := fun h => by
    have hmem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 7 := Finset.min'_le N.primeFactors 7 hmem
    omega
  have h_not11 : ¬(11 ∣ N) := fun h => by
    have hmem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 11 := Finset.min'_le N.primeFactors 11 hmem
    omega
  have h_not13 : ¬(13 ∣ N) := fun h => by
    have hmem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h, h_qpn.1.ne'⟩
    have hle : minPrime h_qpn ≤ 13 := Finset.min'_le N.primeFactors 13 hmem
    omega
  have h_cop3 : N.Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not3).symm
  have h_cop5 : N.Coprime 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h_not5).symm
  have h_cop7 : N.Coprime 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h_not7).symm
  have h_cop11 : N.Coprime 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr h_not11).symm
  have h_cop13 : N.Coprime 13 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr h_not13).symm
  have h_cop15015 : N.gcd 15015 = 1 :=
    ((((h_cop3.mul_right h_cop5).mul_right h_cop7).mul_right h_cop11).mul_right h_cop13).gcd_eq_one
  have h62 := qpn_coprime_15015_omega_bound h_qpn h_cop15015
  omega

/-- Extremal 7-prime set for `ω(N) = 7` with `p₁(N) = 3` and `p₂(N) ≥ 17`. -/
private noncomputable def P7_p2_ge_17 : Finset ℕ := {3, 17, 19, 23, 29, 31, 37}

private lemma P7_p2_ge_17_card : P7_p2_ge_17.card = 7 := by decide

private lemma P7_p2_ge_17_bounds : ∀ p ∈ P7_p2_ge_17, 2 ≤ p ∧ p ≤ 41 - 2 := by decide

private lemma primes_Icc_14_40_sub_P7 :
    ∀ p ∈ Finset.Icc 14 40, p.Prime → p ∈ P7_p2_ge_17 := by decide

/-- `∏_{p ∈ {3, 17, 19, 23, 29, 31, 37}} p/(p-1) ≈ 1.934577 < 2`. -/
private lemma P7_p2_ge_17_prod_lt_2 :
    ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) =
      (3 : ℚ) / 2 * (17 / 16) * (19 / 18) * (23 / 22) * (29 / 28) * (31 / 30) * (37 / 36) := by
    unfold P7_p2_ge_17
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 7`, then its second smallest prime factor
    satisfies `p₂(N) ≤ 13`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_7_secondPrime_le_13_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset N.primeFactors P7_p2_ge_17 41 (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    · intro p hp hp_le
      by_cases hp3 : p = 3
      · subst hp3; decide
      · have hp_erase : p ∈ N.primeFactors.erase (minPrime h_qpn) :=
          Finset.mem_erase.mpr ⟨by omega, hp⟩
        have hp_ge_p2 : secondPrime h_qpn ≤ p :=
          Finset.min'_le (N.primeFactors.erase (minPrime h_qpn)) p hp_erase
        have hp_icc : p ∈ Finset.Icc 14 40 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact primes_Icc_14_40_sub_P7 p hp_icc (Nat.prime_of_mem_primeFactors hp)
    · exact P7_p2_ge_17_bounds
    · rw [P7_p2_ge_17_card, h_omega]
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P7_p2_ge_17_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- Combined smallest-prime bounds for `ω(N) = 7`: `p₁(N) = 3 ∧ p₂(N) ≤ 13`. -/
theorem qpn_omega_eq_7_bounds_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega,
    qpn_omega_eq_7_secondPrime_le_13_of_cert h_bounds h_qpn h_omega⟩

/-- Extremal 5-prime tail `{71, 73, 79, 83, 89}` for `ω(N) = 7` with `p₃(N) ≥ 71`. -/
private noncomputable def P5_ge_71 : Finset ℕ := {71, 73, 79, 83, 89}

private lemma P5_ge_71_card : P5_ge_71.card = 5 := by decide

private lemma P5_ge_71_bounds : ∀ p ∈ P5_ge_71, 2 ≤ p ∧ p ≤ 91 - 2 := by decide

private lemma primes_Icc_68_90_sub_P5_ge_71 :
    ∀ p ∈ Finset.Icc 68 90, p.Prime → p ∈ P5_ge_71 := by decide

/-- `(3/2) * (5/4) * ∏_{p ∈ {71, 73, 79, 83, 89}} p/(p-1) = 3024658859/1512935424 < 2`. -/
private lemma P7_p3_ge_71_prod_lt_2 :
    (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1))) < 2 := by
  have h_eq : ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) =
      (71 : ℚ) / 70 * (73 / 72) * (79 / 78) * (83 / 82) * (89 / 88) := by
    unfold P5_ge_71
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 7`, then its third smallest prime factor
    satisfies `p₃(N) ≤ 67`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_7_thirdPrime_le_67_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    thirdPrime h_qpn ≤ 67 := by
  by_contra h_gt
  have h_ge_68 : 68 ≤ thirdPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  set S1 := N.primeFactors.erase (minPrime h_qpn)
  set S2 := S1.erase (secondPrime h_qpn)
  have h_p1_mem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have h_p2_mem : secondPrime h_qpn ∈ S1 := Finset.min'_mem _ _
  have h_p2_ne3 : secondPrime h_qpn ≠ 3 := by
    have := (Finset.mem_erase.mp h_p2_mem).1
    omega
  have h_p2_memN : secondPrime h_qpn ∈ N.primeFactors := (Finset.mem_erase.mp h_p2_mem).2
  have h_p2_prime : (secondPrime h_qpn).Prime := Nat.prime_of_mem_primeFactors h_p2_memN
  have h_p2_ge3 : 3 ≤ secondPrime h_qpn := qpn_prime_ge_3 h_qpn h_p2_memN
  have h_p2_ne4 : secondPrime h_qpn ≠ 4 := by
    intro h4; rw [h4] at h_p2_prime; revert h_p2_prime; decide
  have h_p2_ge5 : 5 ≤ secondPrime h_qpn := by omega
  have h_S2_card : S2.card = 5 := by
    have h1 : S1.card = N.primeFactors.card - 1 := Finset.card_erase_of_mem h_p1_mem
    have h2 : S2.card = S1.card - 1 := Finset.card_erase_of_mem h_p2_mem
    omega
  have h_S2_le : ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset S2 P5_ge_71 91 (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hp))).two_le
    · intro p hp hp_le
      have hp_ge_p3 : thirdPrime h_qpn ≤ p := Finset.min'_le S2 p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have hp_icc : p ∈ Finset.Icc 68 90 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact primes_Icc_68_90_sub_P5_ge_71 p hp_icc hp_prime
    · exact P5_ge_71_bounds
    · rw [P5_ge_71_card, h_S2_card]
  have h_p2_ratio_le : (secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1) ≤ (5 : ℚ) / 4 := by
    have h := NumberTheory.EulerProduct.euler_factor_le_of_le (by decide : 2 ≤ 5) h_p2_ge5
    norm_num at h
    exact h
  have h_p2_ratio_nonneg : (0 : ℚ) ≤ (secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1) := by
    have : (5 : ℚ) ≤ (secondPrime h_qpn : ℚ) := by exact_mod_cast h_p2_ge5
    apply div_nonneg <;> linarith
  have h_S2_nonneg : (0 : ℚ) ≤ ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).two_le
    apply div_nonneg <;> linarith
  have h_prod_decomp : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((minPrime h_qpn : ℚ) / ((minPrime h_qpn : ℚ) - 1)) *
      (((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
        ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))) := by
    rw [Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h_p2_mem]
    exact (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h_p1_mem).symm
  have h_p1_val : (minPrime h_qpn : ℚ) / ((minPrime h_qpn : ℚ) - 1) = (3 : ℚ) / 2 := by
    rw [h_p1]; norm_num
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1))) := by
    rw [h_prod_decomp, h_p1_val]
    have h_inner : ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
        ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        (5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) := by
      calc ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
            ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))
          ≤ ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
            ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_S2_le h_p2_ratio_nonneg
        _ ≤ (5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_p2_ratio_le (le_trans h_S2_nonneg h_S2_le)
    linarith
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P7_p3_ge_71_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- If `N` is quasiperfect with `ω(N) = 8`, then its smallest prime factor is `p₁(N) = 3`.
    Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_8_minPrime_eq_3_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h10 := h_bounds.cop3_ge10 h_qpn h_coprime
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- Extremal 8-prime set for `ω(N) = 8` with `p₁(N) = 3` and `p₂(N) ≥ 17`. -/
private noncomputable def P8_p2_ge_17 : Finset ℕ := {3, 17, 19, 23, 29, 31, 37, 41}

private lemma P8_p2_ge_17_card : P8_p2_ge_17.card = 8 := by decide

private lemma P8_p2_ge_17_bounds : ∀ p ∈ P8_p2_ge_17, 2 ≤ p ∧ p ≤ (42 + 1) - 2 := by decide

private lemma primes_Icc_14_42_sub_P8_p2_ge_17 :
    ∀ p ∈ Finset.Icc 14 42, p.Prime → p ∈ P8_p2_ge_17 := by decide

/-- `∏_{p ∈ {3, 17, 19, 23, 29, 31, 37, 41}} p/(p-1) = 10131543907/5109350400 < 2`. -/
private lemma P8_p2_ge_17_prod_lt_2 :
    ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) =
      (3 : ℚ) / 2 * (17 / 16) * (19 / 18) * (23 / 22) * (29 / 28) * (31 / 30) *
      (37 / 36) * (41 / 40) := by
    unfold P8_p2_ge_17
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 8`, then its second smallest prime factor
    satisfies `p₂(N) ≤ 13`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_8_secondPrime_le_13_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_8_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset N.primeFactors P8_p2_ge_17 (42 + 1) (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    · intro p hp hp_le
      by_cases hp3 : p = 3
      · subst hp3; decide
      · have hp_erase : p ∈ N.primeFactors.erase (minPrime h_qpn) :=
          Finset.mem_erase.mpr ⟨by omega, hp⟩
        have hp_ge_p2 : secondPrime h_qpn ≤ p :=
          Finset.min'_le (N.primeFactors.erase (minPrime h_qpn)) p hp_erase
        have hp_icc : p ∈ Finset.Icc 14 42 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact primes_Icc_14_42_sub_P8_p2_ge_17 p hp_icc (Nat.prime_of_mem_primeFactors hp)
    · exact P8_p2_ge_17_bounds
    · rw [P8_p2_ge_17_card, h_omega]
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P8_p2_ge_17_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- Combined smallest-prime bounds for `ω(N) = 8`: `p₁(N) = 3 ∧ p₂(N) ≤ 13`. -/
theorem qpn_omega_eq_8_bounds_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_8_minPrime_eq_3_of_cert h_bounds h_qpn h_omega,
    qpn_omega_eq_8_secondPrime_le_13_of_cert h_bounds h_qpn h_omega⟩

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) ≤ 11`, then `35 ∣ N`.
    Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_coprime_3_omega_le_11_dvd_35_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card ≤ 11) :
    35 ∣ N := by
  have h5_dvd : 5 ∣ N := by
    by_contra h5_not
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h16 := h_bounds.cop15_ge16 h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
    omega
  have h7_dvd : 7 ∣ N := by
    by_contra h7_not
    have h_cop7 : N.Coprime 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop21 : N.gcd 21 = 1 := h_cop3.mul_right h_cop7
    have h12 := h_bounds.cop21_ge12 h_qpn h_cop21
    omega
  exact (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd

end UALBF.QPN.SmallestPrimeBound
