import Quasiperfect.SigmaDiophantine.NonPower

/-!
# Prime-Power Obstructions and Per-Component Ljunggren/BHV Corollaries
-/

namespace UALBF.QPN.SigmaDiophantine

open UALBF
open NumberTheory.DiophantinePower
open NumberTheory.Zsigmondy
open UALBF.Pure.DivisorSum
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.TouchardQPN

/-! ### Prime-Power Obstructions for `σ(N) = q ^ k` -/

/-- Pure modular arithmetic helper: if `q` is coprime to `6` and `q ^ k % 48 ∈ {3, 19}`,
    then either `q % 48 = 19 ∧ k % 4 = 1` or `q % 48 = 43 ∧ k % 4 = 3`. -/
private lemma prime_pow_mod_48_cases {q k : ℕ}
    (hq2 : q % 2 = 1) (hq3 : q % 3 ≠ 0)
    (hmod48 : q ^ k % 48 = 3 ∨ q ^ k % 48 = 19) :
    (q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3) := by
  set u := q % 48
  have hu_lt : u < 48 := Nat.mod_lt q (by decide)
  have hu_odd : u % 2 = 1 := by omega
  have hu_mod3_cases : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hu4_mod16 : u ^ 4 % 16 = 1 := by
    have hu_eq : u = 2 * (u / 2) + 1 := by omega
    have hsq_mod8 : u ^ 2 % 8 = 1 := by
      set a := u / 2
      have h1 : u ^ 2 = 4 * (a * (a + 1)) + 1 := by rw [hu_eq]; ring
      have heven : 2 ∣ a * (a + 1) := by
        rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (a + 1), by rw [ht]; ring⟩
        · exact ⟨a * (t + 1), by rw [ht]; ring⟩
      obtain ⟨c, hc⟩ := heven
      rw [h1, hc]
      omega
    set s := u ^ 2 / 8
    have hsq_eq : u ^ 2 = 8 * s + 1 := by omega
    have h4 : u ^ 4 = 16 * (4 * s ^ 2 + s) + 1 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (8 * s + 1) ^ 2 := by rw [hsq_eq]
        _ = 16 * (4 * s ^ 2 + s) + 1 := by ring
    rw [h4]
    omega
  have hu2_mod3 : u ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hu_mod3_cases with h | h <;> simp [h]
  have hu4_mod3 : u ^ 4 % 3 = 1 := by
    rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring, Nat.mul_mod, hu2_mod3]
  have hq4 : u ^ 4 % 48 = 1 := by omega
  have hpow_mod48 : q ^ k % 48 = u ^ (k % 4) % 48 := by
    rw [Nat.pow_mod]
    change u ^ k % 48 = u ^ (k % 4) % 48
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod (u ^ 4), hq4, one_pow]
    simp
  rw [hpow_mod48] at hmod48
  have hk4_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4_cases with h0 | h1 | h2 | h3
  · rw [h0] at hmod48
    norm_num at hmod48
  · rw [h1, pow_one, Nat.mod_eq_of_lt hu_lt] at hmod48
    rcases hmod48 with h3' | h19'
    · exfalso; omega
    · exact Or.inl ⟨h19', h1⟩
  · exfalso
    rw [h2] at hmod48
    have hu2_mod4 : u ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have : u % 4 = 1 ∨ u % 4 = 3 := by omega
      rcases this with h | h <;> simp [h]
    omega
  · rw [h3] at hmod48
    have hu3_mod3 : u ^ 3 % 3 = u % 3 := by
      rw [show u ^ 3 = u ^ 2 * u by ring, Nat.mul_mod, hu2_mod3, one_mul, Nat.mod_mod]
    have hu3_eq19 : u ^ 3 % 48 = 19 := by
      rcases hmod48 with h3' | h19'
      · exfalso; omega
      · exact h19'
    have hu_mod3 : u % 3 = 1 := by omega
    have hu3_mod16 : u ^ 3 % 16 = 3 := by omega
    have hu_mod16 : u % 16 = 11 := by
      have h11 : (11 * u ^ 4) % 16 = 11 := by
        rw [Nat.mul_mod, hu4_mod16]
      have h33 : (11 * u ^ 4) % 16 = (33 * u) % 16 := by
        rw [show 11 * u ^ 4 = 11 * u ^ 3 * u by ring, Nat.mul_mod (11 * u ^ 3) u,
            Nat.mul_mod 11 (u ^ 3), hu3_mod16, Nat.mul_mod 33 u]
      have h33_eq : (33 * u) % 16 = u % 16 := by
        rw [Nat.mul_mod, show 33 % 16 = 1 by decide, one_mul, Nat.mod_mod]
      omega
    have hu43 : u = 43 := by omega
    exact Or.inr ⟨hu43, h3⟩

/-- Parameterized mod-48 prime-power obstruction, instantiated unconditionally in
    `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem qpn_sigma_prime_power_mod_48_of_omega (h_omega_hyp : OmegaBoundsHyp)
    {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_eq : sigma N = q ^ k) :
    ((q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3)) ∧ 7 ≤ k := by
  have hk_ge7 : 7 ≤ k := by
    have hcard : 7 ≤ N.primeFactors.card := by
      have h := qpn_hagis1982_omega_bound_of_cert h_omega_hyp h_qpn
      simpa only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] using h
    have hprod : ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) = q ^ k := by
      rw [← sigma_eq_prod_primeFactors h_qpn.1.ne', h_eq]
    have hne0 : ∀ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) ≠ 0 := fun p hp =>
      by have := one_lt_sigma_prime_pow_of_mem h_qpn hp; omega
    have hfac_prod : (∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p))).factorization q =
        ∑ p ∈ N.primeFactors, (sigma (p ^ (N.factorization p))).factorization q := by
      rw [Nat.factorization_prod hne0]
      simp [Finsupp.finsetSum_apply]
    have hfac_qk : (q ^ k).factorization q = k := by
      rw [Nat.factorization_pow, hq.factorization]
      simp
    have hterm_ge1 : ∀ p ∈ N.primeFactors, 1 ≤ (sigma (p ^ (N.factorization p))).factorization q := by
      intro p hp
      have hgt1 := one_lt_sigma_prime_pow_of_mem h_qpn hp
      have hdvd : sigma (p ^ (N.factorization p)) ∣ q ^ k := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem (fun r => sigma (r ^ (N.factorization r))) hp
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : sigma (p ^ (N.factorization p)) ≠ 1)
      have hr_eq_q : r = q :=
        (Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd hdvd))
      rw [hr_eq_q] at hr_dvd
      exact Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hq, hr_dvd, by omega⟩))
    have hsum_ge : N.primeFactors.card ≤
        ∑ p ∈ N.primeFactors, (sigma (p ^ (N.factorization p))).factorization q := by
      calc N.primeFactors.card = ∑ _p ∈ N.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ N.primeFactors, (sigma (p ^ (N.factorization p))).factorization q :=
            Finset.sum_le_sum hterm_ge1
    rw [hprod, hfac_qk] at hfac_prod
    omega
  have hq_ge19 : 19 ≤ q := by
    obtain ⟨r, hr_mem, hr_ge19⟩ := qpn_sigma_largest_prime_factor_ge_19 h_qpn
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd : r ∣ q ^ k := by
      rw [← h_eq]
      exact Nat.dvd_of_mem_primeFactors hr_mem
    have hr_eq_q : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow hr_dvd)
    omega
  have hq2 : q % 2 = 1 := by
    have h2 : ¬ (2 ∣ q) := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq).mp h
      omega
    omega
  have hq3 : q % 3 ≠ 0 := by
    have h3 : ¬ (3 ∣ q) := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp h
      omega
    omega
  have ⟨h16, h81⟩ := qpn_sigma_mod_1296_survival h_qpn
  have hmod48_sigma : q ^ k % 48 = 3 ∨ q ^ k % 48 = 19 := by
    rw [← h_eq]
    omega
  exact ⟨prime_pow_mod_48_cases hq2 hq3 hmod48_sigma, hk_ge7⟩

/-- Parameterized lifted Touchard CRT prime-power congruence modulo `1296`,
    instantiated unconditionally in `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem qpn_sigma_prime_power_mod_1296_of_omega (h_omega_hyp : OmegaBoundsHyp)
    {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_eq : sigma N = q ^ k) :
    q ^ k % 1296 = 163 ∧
      (((q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3)) ∧ 7 ≤ k) := by
  have h48 := qpn_sigma_prime_power_mod_48_of_omega h_omega_hyp h_qpn hq h_eq
  have ⟨h16, h81⟩ := qpn_sigma_mod_1296_survival h_qpn
  rw [h_eq] at h16 h81
  have hq3_ndvd : ¬ (3 ∣ q) := by
    intro h3
    have hq_eq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3).symm
    rcases h48.1 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  have hqk3_ndvd : ¬ (3 ∣ q ^ k) := fun h => hq3_ndvd (Nat.prime_three.dvd_of_dvd_pow h)
  have h81_1 : q ^ k % 81 = 1 := by
    rcases h81 with h1 | h0
    · exact h1
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hqk3_ndvd
  exact ⟨by omega, h48⟩

/-- If `σ(N) = q ^ k` with `q` prime for a quasiperfect number `N`, then for every
    prime factor `p ∈ N.primeFactors` and every prime `r ∣ N.factorization p + 1`,
    we have `r ∣ q - 1`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_power_exp_dvd {N q k p r : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_eq : sigma N = q ^ k)
    (hp : p ∈ N.primeFactors) (hr : r.Prime) (hr_dvd : r ∣ N.factorization p + 1) :
    r ∣ q - 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2_dvd : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨m, hm⟩ := h_odd_N
      obtain ⟨c, hc⟩ := h2_dvd
      omega
    have := hp_prime.two_le
    omega
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn p
    obtain ⟨c, hc⟩ := hr_dvd
    omega
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | hodd
    · exfalso
      have h2_dvd : 2 ∣ r := ⟨t, by omega⟩
      exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hr).mp h2_dvd).symm
    · exact hodd
  obtain ⟨t, ht⟩ := hr_odd
  have hr_ge3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨q', hq'_prime, hq'_dvd_sigma, _, hq'_mod⟩ :=
    zsigmondy_theorem p t hp_prime hp_ge3 (by omega)
  have h2t_eq : 2 * t = r - 1 := by omega
  have h2t1_eq : 2 * t + 1 = r := by omega
  rw [h2t_eq] at hq'_dvd_sigma
  rw [h2t1_eq] at hq'_mod
  have hsigma_pp_dvd : sigma (p ^ (r - 1)) ∣ sigma (p ^ (N.factorization p)) := by
    have h := sigma_pp_dvd_sigma_pp_of_dvd hp_prime (by omega) (by omega) hr_dvd
    simpa only [Nat.add_sub_cancel] using h
  have hsigma_dvd_N : sigma (p ^ (N.factorization p)) ∣ sigma N := by
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne']
    exact Finset.dvd_prod_of_mem (fun x => sigma (x ^ (N.factorization x))) hp
  have hq'_dvd_qk : q' ∣ q ^ k := by
    rw [← h_eq]
    exact dvd_trans hq'_dvd_sigma (dvd_trans hsigma_pp_dvd hsigma_dvd_N)
  have hq'_eq_q : q' = q :=
    (Nat.prime_dvd_prime_iff_eq hq'_prime hq).mp (hq'_prime.dvd_of_dvd_pow hq'_dvd_qk)
  rw [hq'_eq_q] at hq'_mod
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hdiv := Nat.div_add_mod q r
  rw [hq'_mod] at hdiv
  exact ⟨q / r, by omega⟩

/-! ### Per-Component Ljunggren and Composite-Index BHV Corollaries -/

/-- Per-component non-squareness via `Quasiperfect.LjunggrenBridge`: for every prime factor
    `p ∈ N.primeFactors` with `(p, v_p(N)) ≠ (3, 4)`, `σ(p ^ v_p(N))` is not a perfect square. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_component_sigma_not_square {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hne : ¬ (p = 3 ∧ N.factorization p = 4)) :
    ¬ IsSquare (sigma (p ^ (N.factorization p))) :=
  fun hsq => hne ((qpn_sigma_prime_pow_isSquare_iff h_qpn hp).mp hsq)

/-- Composite-index `ω(2 * N + 1) ≥ 3` corollary via `Quasiperfect.BHVBridge`:
    if some prime factor `p ∈ N.primeFactors` has `τ(v_p(N) + 1) ≥ 4`, then
    `2 * N + 1` has at least `3` distinct prime factors. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_two_mul_add_one_omega_ge_three_of_tau_ge_four {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (htau : 4 ≤ (N.factorization p + 1).divisors.card) :
    3 ≤ (2 * N + 1).primeFactors.card := by
  have h := qpn_two_mul_add_one_omega_ge_tau_sub_one h_qpn hp
  omega

/-- Composite-index `ω(2 * N + 1) ≥ 3` corollary when `v_p(N) + 1` has at least two
    distinct prime factors: `2 * N + 1` has at least `3` distinct prime factors. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_omega_ge_three_of_two_prime_factors_val_succ {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hpf : 2 ≤ (N.factorization p + 1).primeFactors.card) :
    3 ≤ (2 * N + 1).primeFactors.card := by
  set n := N.factorization p + 1
  obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂
  have hr₁_dvd : r₁ ∣ n := Nat.dvd_of_mem_primeFactors hr₁
  have hr₂_dvd : r₂ ∣ n := Nat.dvd_of_mem_primeFactors hr₂
  have hcop : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr hr_ne
  have hmul_dvd : r₁ * r₂ ∣ n := hcop.mul_dvd_of_dvd_of_dvd hr₁_dvd hr₂_dvd
  have hn_ne0 : n ≠ 0 := by omega
  have hsub : ({1, r₁, r₂, r₁ * r₂} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn_ne0
    · exact Nat.mem_divisors.mpr ⟨hr₁_dvd, hn_ne0⟩
    · exact Nat.mem_divisors.mpr ⟨hr₂_dvd, hn_ne0⟩
    · exact Nat.mem_divisors.mpr ⟨hmul_dvd, hn_ne0⟩
  have hcard4 : ({1, r₁, r₂, r₁ * r₂} : Finset ℕ).card = 4 := by
    have h1 : 1 < r₁ := hr₁_prime.one_lt
    have h2 : 1 < r₂ := hr₂_prime.one_lt
    have h12 : r₁ < r₁ * r₂ := lt_mul_of_one_lt_right hr₁_prime.pos h2
    have h21 : r₂ < r₁ * r₂ := lt_mul_of_one_lt_left hr₂_prime.pos h1
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  have htau : 4 ≤ n.divisors.card := by
    rw [← hcard4]
    exact Finset.card_le_card hsub
  exact qpn_two_mul_add_one_omega_ge_three_of_tau_ge_four h_qpn hp htau

end UALBF.QPN.SigmaDiophantine
