import Quasiperfect.LargestPrimeFactor.Basic

/-!
# Valuation Classification under `P^+(2N + 1) < 43`
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open NumberTheory.Arithmetic
open NumberTheory.DiophantinePower
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation

/-! ### Part 6: Unconditional `P^+(2N + 1) ≥ 43` via Cyclotomic & Geometric Tail Bounds -/

/-- Every odd prime `q ≤ 41` satisfying `q ≡ 1 or 3 (mod 8)` lies in `{3, 11, 17, 19, 41}`. -/
lemma allowed_prime_le_41 {q : ℕ} (hq : q.Prime) (hq_ne2 : q ≠ 2)
    (hmod8 : q % 8 = 1 ∨ q % 8 = 3) (hle : q ≤ 41) :
    q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 41 := by
  interval_cases q <;> simp_all (config := { decide := true })

/-- Explicit `σ(p^2) = p^2 + p + 1` for prime `p`. -/
lemma sigma_prime_sq_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p ^ 2 + p + 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Explicit `σ(p^4) = p^4 + p^3 + p^2 + p + 1` for prime `p`. -/
lemma sigma_prime_pow_four_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Explicit factorization `σ(p^8) = (p^2 + p + 1) * (p^6 + p^3 + 1)` for prime `p`. -/
lemma sigma_prime_pow_eight_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 8) = (p ^ 2 + p + 1) * (p ^ 6 + p ^ 3 + 1) := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Helper: `(x ^ 2 + x + 1) % m = ((x % m) ^ 2 + (x % m) + 1) % m`. -/
lemma sq_add_self_add_one_mod (x m : ℕ) :
    (x ^ 2 + x + 1) % m = ((x % m) ^ 2 + (x % m) + 1) % m := by
  have hdiv : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  conv_lhs => rw [hdiv]
  have hexp :
      (m * (x / m) + x % m) ^ 2 + (m * (x / m) + x % m) + 1 =
        ((x % m) ^ 2 + (x % m) + 1) +
          m * (m * (x / m) ^ 2 + 2 * (x / m) * (x % m) + (x / m)) := by
    ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Helper: `(x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % m` depends only on `x % m`. -/
lemma pow_four_sum_mod (x m : ℕ) :
    (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % m =
      ((x % m) ^ 4 + (x % m) ^ 3 + (x % m) ^ 2 + (x % m) + 1) % m := by
  have hdiv : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  conv_lhs => rw [hdiv]
  set q := x / m
  set r := x % m
  have hexp :
      (m * q + r) ^ 4 + (m * q + r) ^ 3 + (m * q + r) ^ 2 + (m * q + r) + 1 =
        (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) +
          m * (q * (m ^ 3 * q ^ 3 + 4 * m ^ 2 * q ^ 2 * r + 6 * m * q * r ^ 2 + 4 * r ^ 3 +
            m ^ 2 * q ^ 2 + 3 * m * q * r + 3 * r ^ 2 + m * q + 2 * r + 1)) := by
    ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- None of `11`, `17`, `41` ever divides `x ^ 2 + x + 1`. -/
lemma not_dvd_sq_add_self_add_one_11_17_41 (x : ℕ) :
    ¬ (11 ∣ x ^ 2 + x + 1) ∧ ¬ (17 ∣ x ^ 2 + x + 1) ∧ ¬ (41 ∣ x ^ 2 + x + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (x ^ 2 + x + 1) % 11 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 11 ∈ Finset.range 11 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 11, (r ^ 2 + r + 1) % 11 ≠ 0 := by decide
    exact hall (x % 11) hmem h0
  · intro h
    have h0 : (x ^ 2 + x + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 17 ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 17, (r ^ 2 + r + 1) % 17 ≠ 0 := by decide
    exact hall (x % 17) hmem h0
  · intro h
    have h0 : (x ^ 2 + x + 1) % 41 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 41 ∈ Finset.range 41 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 41, (r ^ 2 + r + 1) % 41 ≠ 0 := by decide
    exact hall (x % 41) hmem h0

/-- None of `3`, `17`, `19` ever divides `x ^ 4 + x ^ 3 + x ^ 2 + x + 1`. -/
lemma not_dvd_pow_four_sum_3_17_19 (x : ℕ) :
    ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ∧
    ¬ (17 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ∧
    ¬ (19 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 3 ∈ Finset.range 3 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 3, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 3 ≠ 0 := by decide
    exact hall (x % 3) hmem h0
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 17 ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 17, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 17 ≠ 0 := by decide
    exact hall (x % 17) hmem h0
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 19 ∈ Finset.range 19 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 19, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 19 ≠ 0 := by decide
    exact hall (x % 19) hmem h0

/-- No natural number `x` satisfies both `19 ∣ x ^ 2 + x + 1` and `19 ∣ x ^ 6 + x ^ 3 + 1`. -/
lemma not_19_dvd_sq_and_pow6 (x : ℕ) :
    ¬ (19 ∣ x ^ 2 + x + 1 ∧ 19 ∣ x ^ 6 + x ^ 3 + 1) := by
  rintro ⟨h1, h2⟩
  have h1_mod : (x ^ 2 + x + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h1
  have h2_mod : (x ^ 6 + x ^ 3 + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h2
  rw [sq_add_self_add_one_mod] at h1_mod
  have hcube_mod : (x ^ 3) % 19 = ((x % 19) ^ 3) % 19 := by
    rw [pow_succ, pow_two, Nat.mul_mod, Nat.mul_mod x x]
    simp [pow_succ, Nat.mul_mod]
  have h2_red : (x ^ 6 + x ^ 3 + 1) % 19 = (((x % 19) ^ 3) ^ 2 + (x % 19) ^ 3 + 1) % 19 := by
    have h6 : x ^ 6 + x ^ 3 + 1 = (x ^ 3) ^ 2 + x ^ 3 + 1 := by ring
    rw [h6, sq_add_self_add_one_mod (x ^ 3) 19, hcube_mod]
    symm
    exact sq_add_self_add_one_mod ((x % 19) ^ 3) 19
  rw [h2_red] at h2_mod
  have hmem : x % 19 ∈ Finset.range 19 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
  have hall : ∀ r ∈ Finset.range 19,
      ¬ ((r ^ 2 + r + 1) % 19 = 0 ∧ ((r ^ 3) ^ 2 + r ^ 3 + 1) % 19 = 0) := by decide
  exact hall (x % 19) hmem ⟨h1_mod, h2_mod⟩

/-- If `m ≠ 0` and `m.primeFactors ⊆ {q₁, q₂}` with `q₁ ≠ q₂`, then
    `m = q₁ ^ (m.factorization q₁) * q₂ ^ (m.factorization q₂)`. -/
lemma eq_mul_pow_of_primeFactors_subset_two {m q₁ q₂ : ℕ} (hm : m ≠ 0) (hne : q₁ ≠ q₂)
    (hsub : m.primeFactors ⊆ {q₁, q₂}) :
    m = q₁ ^ (m.factorization q₁) * q₂ ^ (m.factorization q₂) := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  have heq : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) =
      ∏ q ∈ ({q₁, q₂} : Finset ℕ), q ^ (m.factorization q) := by
    apply Finset.prod_subset hsub
    intro q _ hq_not
    have h0 : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq_not
    rw [h0, pow_zero]
  rw [heq, Finset.prod_pair hne] at hprod
  exact hprod.symm

/-- If `largestPrimeFactor (2 * N + 1) < 43`, every prime factor `q ∣ sigma N` lies in
    `{3, 11, 17, 19, 41}`. -/
lemma prime_dvd_sigma_allowed {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hq : q.Prime) (hdvd : q ∣ sigma N) :
    q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 41 := by
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hmod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq hq_ne2 hdvd
  have hq_dvd_2N1 : q ∣ 2 * N + 1 := by rwa [h_qpn.2] at hdvd
  have hq_le : q ≤ largestPrimeFactor (2 * N + 1) :=
    largestPrimeFactor_ge_of_dvd (by omega) hq hq_dvd_2N1
  have hq_le41 : q ≤ 41 := by
    have hlt43 : q < 43 := lt_of_le_of_lt hq_le h_lt
    have hne42 : q ≠ 42 := by rintro rfl; norm_num at hq
    omega
  exact allowed_prime_le_41 hq hq_ne2 hmod8 hq_le41

/-- If `largestPrimeFactor (2 * N + 1) < 43`, then every `p ∈ N.primeFactors` has
    `v_p(N) ∈ {2, 4, 8}`. -/
lemma val_cases_of_lpf_lt_43 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors) :
    N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 8 := by
  obtain ⟨q, hq_prime, hq_dvd, hq_mod, _, hq_ge⟩ :=
    exists_prime_dvd_sigma_of_valuation h_qpn hp
  have hq_dvd_sig : q ∣ sigma N := by rwa [h_qpn.2]
  have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime hq_dvd_sig
  have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  obtain ⟨e, he⟩ := qpn_factorization_even h_qpn p
  set v := N.factorization p
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl
  · omega
  · have hv_lt : v ≤ 4 := by omega
    have hcases : v = 2 ∨ v = 4 := by omega
    rcases hcases with h2 | h4
    · rw [h2] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inl h4)
  · have hv_lt : v ≤ 7 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 := by omega
    rcases hcases with h | h | h <;> rw [h] at hq_mod <;> norm_num at hq_mod
  · have hv_lt : v ≤ 8 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 := by omega
    rcases hcases with h2 | h4 | h6 | h8
    · exact Or.inl h2
    · rw [h4] at hq_mod; norm_num at hq_mod
    · rw [h6] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inr h8)
  · have hv_lt : v ≤ 19 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12 ∨ v = 14 ∨ v = 16 ∨ v = 18 := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · rw [h] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inl h)
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod

/-- If `x ≥ 2` and `x ^ 2 + x + 1 ∣ sigma N` under `largestPrimeFactor (2 * N + 1) < 43`,
    then `19 ∣ x ^ 2 + x + 1`. -/
lemma nineteen_dvd_sq_add_self_add_one {N x : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hx : 2 ≤ x)
    (hdvd : x ^ 2 + x + 1 ∣ sigma N) :
    19 ∣ x ^ 2 + x + 1 := by
  set m := x ^ 2 + x + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {3, 19} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hdvd)
    have hnot := not_dvd_sq_add_self_add_one_11_17_41 x
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hnot.1 hq_dvd_m)
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.2 hq_dvd_m)
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (3 : ℕ) ≠ 19) hsub
  have ha_le1 : m.factorization 3 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization 3 := by omega
    have h9 : 3 ^ 2 ∣ m := (Nat.prime_three.pow_dvd_iff_le_factorization hm_ne0).mpr h2
    exact not_nine_dvd_sq_add_self_add_one x (by simpa using h9)
  have hb_ge1 : 1 ≤ m.factorization 19 := by
    by_contra hlt
    have hb0 : m.factorization 19 = 0 := by omega
    rw [hb0, pow_zero, mul_one] at hm_eq
    have hle3 : m ≤ 3 := by
      rw [hm_eq]
      calc 3 ^ m.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) ha_le1
        _ = 3 := by norm_num
    dsimp only [m] at hle3
    nlinarith
  have h19 : 19 ^ 1 ∣ m :=
    ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hm_ne0).mpr hb_ge1
  simpa using h19

/-- Under `largestPrimeFactor (2 * N + 1) < 43`, no `p ∈ N.primeFactors` has `v_p(N) = 8`. -/
lemma val_ne_8_of_lpf_lt_43 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors) :
    N.factorization p ≠ 8 := by
  intro hv8
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hsig_dvd : sigma (p ^ 8) ∣ sigma N := by
    have hexact : ExactValuation p (2 * 4) N := by
      have hv8' : N.factorization p = 2 * 4 := by omega
      rw [← hv8']
      exact qpn_exact_val h_qpn hp
    exact exact_val_sigma_dvd hp_prime hexact
  rw [sigma_prime_pow_eight_eq hp_prime] at hsig_dvd
  have h1_dvd : p ^ 2 + p + 1 ∣ sigma N :=
    dvd_trans (dvd_mul_right _ _) hsig_dvd
  have h2_dvd : (p ^ 3) ^ 2 + p ^ 3 + 1 ∣ sigma N := by
    have hpow : (p ^ 3) ^ 2 + p ^ 3 + 1 = p ^ 6 + p ^ 3 + 1 := by ring
    rw [hpow]
    exact dvd_trans (dvd_mul_left _ _) hsig_dvd
  have h19_1 : 19 ∣ p ^ 2 + p + 1 :=
    nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp_ge2 h1_dvd
  have hp3_ge2 : 2 ≤ p ^ 3 :=
    calc 2 ≤ p := hp_ge2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h19_2 : 19 ∣ p ^ 6 + p ^ 3 + 1 := by
    have h := nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp3_ge2 h2_dvd
    have hpow : (p ^ 3) ^ 2 + p ^ 3 + 1 = p ^ 6 + p ^ 3 + 1 := by ring
    rwa [hpow] at h
  exact not_19_dvd_sq_and_pow6 p ⟨h19_1, h19_2⟩

/-- Classification of `v_p(N) = 2` under `largestPrimeFactor (2 * N + 1) < 43`:
    `p ^ 2 + p + 1 = 3 ^ a * 19 ^ b` with `a ∈ {0, 1}`, `b ≥ 1`, `p ≠ 3`, and if `p ≠ 7`
    then `b ≥ 3`. -/
lemma v2_classification {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors)
    (hv2 : N.factorization p = 2) :
    let m := p ^ 2 + p + 1
    let a := m.factorization 3
    let b := m.factorization 19
    a ≤ 1 ∧ 1 ≤ b ∧ m = 3 ^ a * 19 ^ b ∧ p ≠ 3 ∧ (p ≠ 7 → 3 ≤ b) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hsig_dvd : p ^ 2 + p + 1 ∣ sigma N := by
    have hexact : ExactValuation p (2 * 1) N := by
      have hv2' : N.factorization p = 2 * 1 := by omega
      rw [← hv2']
      exact qpn_exact_val h_qpn hp
    have h := exact_val_sigma_dvd hp_prime hexact
    rwa [show 2 * 1 = 2 by rfl, sigma_prime_sq_eq hp_prime] at h
  set m := p ^ 2 + p + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {3, 19} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hsig_dvd)
    have hnot := not_dvd_sq_add_self_add_one_11_17_41 p
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hnot.1 hq_dvd_m)
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.2 hq_dvd_m)
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (3 : ℕ) ≠ 19) hsub
  have ha_le1 : m.factorization 3 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization 3 := by omega
    have h9 : 3 ^ 2 ∣ m := (Nat.prime_three.pow_dvd_iff_le_factorization hm_ne0).mpr h2
    exact not_nine_dvd_sq_add_self_add_one p (by simpa using h9)
  have hb_ge1 : 1 ≤ m.factorization 19 := by
    have h19 := nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp_ge2 hsig_dvd
    exact ((by decide : Nat.Prime 19).dvd_iff_one_le_factorization hm_ne0).mp h19
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    have h13 : 13 ∣ sigma N := by simpa [m] using hsig_dvd
    have hcases := prime_dvd_sigma_allowed h_qpn h_lt (by decide : Nat.Prime 13) h13
    omega
  refine ⟨ha_le1, hb_ge1, hm_eq, hp_ne3, ?_⟩
  intro hp_ne7
  by_contra hlt3
  have ha_cases : m.factorization 3 = 0 ∨ m.factorization 3 = 1 := by omega
  have hb_cases : m.factorization 19 = 1 ∨ m.factorization 19 = 2 := by omega
  rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
  · rw [ha, hb] at hm_eq
    have h19 : p ^ 2 + p + 1 = 19 := by simpa [m] using hm_eq
    have hp_le3 : p ≤ 3 := by nlinarith
    have hp_ge4 : 4 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h361 : p ^ 2 + p + 1 = 361 := by simpa [m] using hm_eq
    have hp_le18 : p ≤ 18 := by nlinarith
    have hp_ge19 : 19 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h57 : p ^ 2 + p + 1 = 57 := by simpa [m] using hm_eq
    have hp_le7 : p ≤ 7 := by nlinarith
    have hp_ge7 : 7 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h1083 : p ^ 2 + p + 1 = 1083 := by simpa [m] using hm_eq
    have hp_le32 : p ≤ 32 := by nlinarith
    have hp_ge33 : 33 ≤ p := by nlinarith
    omega

/-- For any `c : ℕ`, `(11 ^ c * 41 ^ b) % 8` is `1` if `Even c` and `3` if `Odd c`. -/
lemma eleven_pow_mul_fortyone_pow_mod_8 (c b : ℕ) :
    (11 ^ c * 41 ^ b) % 8 = if Even c then 1 else 3 := by
  have h41 : 41 ^ b % 8 = 1 := by
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ, Nat.mul_mod, ih]
  have h11 : 11 ^ c % 8 = if Even c then 1 else 3 := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hc : Even c
      · have hnot : ¬ Even (c + 1) := by rcases hc with ⟨k, rfl⟩; rintro ⟨l, hl⟩; omega
        simp [hc, hnot]
      · have hev : Even (c + 1) := by
          rcases Nat.even_or_odd c with h | ⟨k, rfl⟩
          · exact False.elim (hc h)
          · exact ⟨k + 1, by omega⟩
        simp [hc, hev]
  rw [Nat.mul_mod, h11, h41]
  split_ifs <;> decide

/-- Monotonicity of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` on `ℕ`. -/
lemma pow_four_sum_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 4 + a ^ 3 + a ^ 2 + a + 1 ≤ b ^ 4 + b ^ 3 + b ^ 2 + b + 1 := by
  have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
  have h4 : a ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left h 4
  omega

/-- No `p : ℕ` satisfies `p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R` when `a ^ 4 + ... + 1 < R`
    and `R < (a + 1) ^ 4 + ... + 1`. -/
lemma pow_four_sum_ne_between {p a R : ℕ}
    (hlo : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 < R)
    (hhi : R < (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1) :
    p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ≠ R := by
  intro heq
  rcases le_or_gt p a with hle | hgt
  · have := pow_four_sum_mono hle
    omega
  · have := pow_four_sum_mono (by omega : a + 1 ≤ p)
    omega

end UALBF.QPN.LargestPrimeFactor
