import Quasiperfect.UpperBoundByOmega.UVInduction
import Quasiperfect.EllipticClosure.TwoPrime

/-!
# Gap-Preserving Prefix-Aware Upper Bounds

Proves `qpn_prefix_upper_bound` and `qpn_prefix_upper_bound_le`, preserving the exact
`2 * A - sigma A` abundancy gap, the halved `m = 1` base case
`2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A))`, the direct `m = 2` two-prime
ceiling `2 * M ^ 2 + M * qMax` (`O(A^8 / g^2)`), and `C = 1` scale for `m ≥ 3`
(whenever `m ≤ sigma A + 1`).
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity UALBF.QPN.EllipticClosure
open Finset

/-- Rational ceiling division bound: `(n : ℚ) / (d : ℚ) ≤ (((n + (d - 1)) / d : ℕ) : ℚ)`
    for any `1 ≤ d`. -/
private lemma div_le_ceilDiv_cast {n d : ℕ} (hd : 1 ≤ d) :
    (n : ℚ) / (d : ℚ) ≤ (((n + (d - 1)) / d : ℕ) : ℚ) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_q]
  have hnat : n ≤ ((n + (d - 1)) / d) * d := by
    have hdiv := Nat.div_add_mod (n + (d - 1)) d
    rw [Nat.mul_comm] at hdiv
    have hmod : (n + (d - 1)) % d < d := Nat.mod_lt _ (by omega)
    omega
  exact_mod_cast hnat

/-- Elementary two-prime balance bound: for `N = A * p^(2a) * q^(2b)` quasiperfect with
    `3 ≤ p`, `p + 2 ≤ q`, `p < 4 * sigma A`, `Nat.Coprime A (p^(2a) * q^(2b))`, and
    `2 * A * (p - 1) * (q - 1) < sigma A * p * q`, at least one prime power satisfies `< 2 * sigma A * q`. -/
private lemma two_prime_min_pow_lt_two_mul_D_q {N A p q a b : ℕ}
    (h_qpn : IsQuasiperfect N) (hp_prime : p.Prime) (hq_prime : q.Prime) (hpq : p ≠ q)
    (hp_ge3 : 3 ≤ p) (hp_add2_le_q : p + 2 ≤ q) (hD_pos : 1 ≤ sigma A)
    (hp_lt_4D : p < 4 * sigma A)
    (hN_assoc : N = A * (p ^ (2 * a) * q ^ (2 * b)))
    (hcop_A_pq : Nat.Coprime A (p ^ (2 * a) * q ^ (2 * b)))
    (h_euler : 2 * A * (p - 1) * (q - 1) < sigma A * p * q) :
    p ^ (2 * a) < 2 * sigma A * q ∨ q ^ (2 * b) < 2 * sigma A * q := by
  set D := sigma A
  set P := p ^ (2 * a)
  set Q := q ^ (2 * b)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hcop_PQ : Nat.Coprime P Q := (hcop_pq.pow_left (2 * a)).pow_right (2 * b)
  have hsigma_N : sigma N = D * (sigma P * sigma Q) := by
    rw [hN_assoc]
    change sigma (A * (P * Q)) = sigma A * (sigma P * sigma Q)
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_A_pq, Nat.Coprime.sum_divisors_mul hcop_PQ]
  have hgp_eq : (p - 1) * sigma P + 1 = p * P := by
    have h := pred_mul_sigma_prime_pow_add_one hp_prime (2 * a)
    rw [pow_succ, mul_comm P p] at h; exact h
  have hgq_eq : (q - 1) * sigma Q + 1 = q * Q := by
    have h := pred_mul_sigma_prime_pow_add_one hq_prime (2 * b)
    rw [pow_succ, mul_comm Q q] at h; exact h
  have hΔ_ge1 : (1 : ℤ) ≤
      (D : ℤ) * (p : ℤ) * (q : ℤ) - 2 * (A : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    zify [hp_prime.one_le, hq_prime.one_le] at h_euler
    linarith only [h_euler]
  have h_id_z :
      ((D : ℤ) * (p : ℤ) * (q : ℤ) - 2 * (A : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1)) *
          (P : ℤ) * (Q : ℤ) + (D : ℤ) =
        (D : ℤ) * (p : ℤ) * (P : ℤ) + (D : ℤ) * (q : ℤ) * (Q : ℤ) +
          ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have hqpn_z : (2 : ℤ) * (A : ℤ) * (P : ℤ) * (Q : ℤ) + 1 =
        (D : ℤ) * (sigma P : ℤ) * (sigma Q : ℤ) := by
      have h2 := h_qpn.2
      rw [hsigma_N, hN_assoc] at h2
      have hcast : ((2 * (A * (P * Q)) + 1 : ℕ) : ℤ) =
          ((D * (sigma P * sigma Q) : ℕ) : ℤ) := by exact_mod_cast h2.symm
      push_cast at hcast
      linarith only [hcast]
    have hgp_z : ((p : ℤ) - 1) * (sigma P : ℤ) = (p : ℤ) * (P : ℤ) - 1 := by
      have hcast : (((p - 1) * sigma P + 1 : ℕ) : ℤ) = ((p * P : ℕ) : ℤ) := by
        exact_mod_cast hgp_eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hp_prime.one_le] at hcast
      linarith only [hcast]
    have hgq_z : ((q : ℤ) - 1) * (sigma Q : ℤ) = (q : ℤ) * (Q : ℤ) - 1 := by
      have hcast : (((q - 1) * sigma Q + 1 : ℕ) : ℤ) = ((q * Q : ℕ) : ℤ) := by
        exact_mod_cast hgq_eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hq_prime.one_le] at hcast
      linarith only [hcast]
    have hmul_z : ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (A : ℤ) * (P : ℤ) * (Q : ℤ) + 1) =
        (D : ℤ) * (((p : ℤ) - 1) * (sigma P : ℤ)) * (((q : ℤ) - 1) * (sigma Q : ℤ)) := by
      calc ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (A : ℤ) * (P : ℤ) * (Q : ℤ) + 1)
          = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((D : ℤ) * (sigma P : ℤ) * (sigma Q : ℤ)) := by
            rw [hqpn_z]
        _ = (D : ℤ) * (((p : ℤ) - 1) * (sigma P : ℤ)) * (((q : ℤ) - 1) * (sigma Q : ℤ)) := by
            ring
    rw [hgp_z, hgq_z] at hmul_z
    linarith only [hmul_z]
  by_contra hboth
  push Not at hboth
  obtain ⟨hP_ge, hQ_ge⟩ := hboth
  have hQ_ge' : 2 * D * p + 4 ≤ Q := by
    have h1 : 2 * D * p + 4 * D ≤ 2 * D * q := by
      calc 2 * D * p + 4 * D = 2 * D * (p + 2) := by ring
        _ ≤ 2 * D * q := Nat.mul_le_mul_left (2 * D) hp_add2_le_q
    omega
  have hP_z : (2 : ℤ) * (D : ℤ) * (q : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP_ge
  have hQ_z : (2 : ℤ) * (D : ℤ) * (p : ℤ) + 4 ≤ (Q : ℤ) := by exact_mod_cast hQ_ge'
  have hD_z : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
  have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge3
  have hq_z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (by omega : 3 ≤ q)
  have hp4D_z : (p : ℤ) < 4 * (D : ℤ) := by exact_mod_cast hp_lt_4D
  have hPQ_pos : (0 : ℤ) ≤ (P : ℤ) * (Q : ℤ) := by positivity
  have hge1 : (P : ℤ) * (Q : ℤ) ≤
      ((D : ℤ) * (p : ℤ) * (q : ℤ) - 2 * (A : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1)) *
        (P : ℤ) * (Q : ℤ) := by
    have := mul_le_mul_of_nonneg_right hΔ_ge1 hPQ_pos
    linarith only [this]
  have hfac : ((P : ℤ) - (D : ℤ) * (q : ℤ)) * ((Q : ℤ) - (D : ℤ) * (p : ℤ)) ≤
      (D : ℤ) ^ 2 * (p : ℤ) * (q : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) - (D : ℤ) := by
    have hid : ((P : ℤ) - (D : ℤ) * (q : ℤ)) * ((Q : ℤ) - (D : ℤ) * (p : ℤ)) =
        (P : ℤ) * (Q : ℤ) - (D : ℤ) * (p : ℤ) * (P : ℤ) - (D : ℤ) * (q : ℤ) * (Q : ℤ) +
          (D : ℤ) ^ 2 * (p : ℤ) * (q : ℤ) := by ring
    linarith only [hid, hge1, h_id_z]
  have hfac_lb : ((D : ℤ) * (q : ℤ)) * ((D : ℤ) * (p : ℤ) + 4) ≤
      ((P : ℤ) - (D : ℤ) * (q : ℤ)) * ((Q : ℤ) - (D : ℤ) * (p : ℤ)) :=
    mul_le_mul (by linarith only [hP_z]) (by linarith only [hQ_z]) (by positivity)
      (by linarith only [hP_z, hD_z, hq_z])
  have hpq_lt : ((p : ℤ) - 1) * ((q : ℤ) - 1) < 4 * (D : ℤ) * (q : ℤ) := by
    have h1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) ≤ ((p : ℤ) - 1) * (q : ℤ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq_z]) (by linarith only [hp_z])
    have h2 : ((p : ℤ) - 1) * (q : ℤ) < (4 * (D : ℤ)) * (q : ℤ) :=
      mul_lt_mul_of_pos_right (by linarith only [hp4D_z]) (by linarith only [hq_z])
    linarith only [h1, h2]
  have hexp : ((D : ℤ) * (q : ℤ)) * ((D : ℤ) * (p : ℤ) + 4) =
      (D : ℤ) ^ 2 * (p : ℤ) * (q : ℤ) + 4 * (D : ℤ) * (q : ℤ) := by ring
  linarith only [hfac, hfac_lb, hpq_lt, hexp, hD_z]

/-- Direct `m = 2` two-prime upper bound: for `N` quasiperfect with `S ⊆ N.primeFactors`
    and `(N.primeFactors \ S).card = 2`, `N < omegaUpperBoundAux 2 A (sigma A)` (`O(A^8 / g^2)`). -/
private lemma qpn_prefix_two_prime_case {N : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) (hcard : (N.primeFactors \ S).card = 2) :
    let A := ∏ r ∈ S, r ^ N.factorization r
    N < omegaUpperBoundAux 2 A (sigma A) := by
  intro A
  set T := N.primeFactors \ S
  set B := ∏ r ∈ T, r ^ N.factorization r
  obtain ⟨hmul, hcop, hA_pos, _, hodd_sigA, _, _⟩ := unitary_split_props h_qpn hS
  change N = A * B at hmul; change Nat.Coprime A B at hcop; change 0 < A at hA_pos
  have hsigA_lt : sigma A < 2 * A :=
    num_lt_two_den_of_V_empty h_qpn hS (by change 0 < T.card; rw [hcard]; decide)
  have hsigA_pos : 1 ≤ sigma A := one_le_sigma hA_pos
  have hA_le_sigA : A ≤ sigma A := by
    unfold sigma
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hA_pos.ne'⟩)
  -- Express A = m₀^2 since N is an odd square
  have hA_sq : ∃ m₀ : ℕ, A = m₀ ^ 2 := by
    refine ⟨∏ r ∈ S, r ^ (N.factorization r / 2), ?_⟩
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn r
    rw [← pow_mul, hk]; congr 1; omega
  obtain ⟨m₀, hm0_eq⟩ := hA_sq
  have hm0_pos : 0 < m₀ := by
    by_contra h0; simp only [Nat.pos_iff_ne_zero, not_not] at h0; rw [h0] at hm0_eq; omega
  -- Extract the two distinct odd primes p < q in T
  obtain ⟨p₀, q₀, hpq0, hT0⟩ := Finset.card_eq_two.mp hcard
  have hpair : ∃ p q, p < q ∧ T = {p, q} := by
    rcases lt_or_gt_of_ne hpq0 with hlt | hgt
    · exact ⟨p₀, q₀, hlt, hT0⟩
    · exact ⟨q₀, p₀, hgt, by rw [hT0, Finset.pair_comm]⟩
  obtain ⟨p, q, hp_lt_q, hT_eq⟩ := hpair
  have hpq : p ≠ q := ne_of_lt hp_lt_q
  have hpT : p ∈ T := hT_eq ▸ Finset.mem_insert_self p {q}
  have hqT : q ∈ T := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp_mem : p ∈ N.primeFactors := Finset.sdiff_subset hpT
  have hq_mem : q ∈ N.primeFactors := Finset.sdiff_subset hqT
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  obtain ⟨hp_odd, hp_ge3⟩ := qpn_prime_odd_ge3 h_qpn hp_mem
  obtain ⟨hq_odd, _⟩ := qpn_prime_odd_ge3 h_qpn hq_mem
  have hp_add2_le_q : p + 2 ≤ q := by obtain ⟨kp, hkp⟩ := hp_odd; obtain ⟨kq, hkq⟩ := hq_odd; omega
  obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
  obtain ⟨b, hb_eq⟩ := qpn_factorization_even h_qpn q
  have h2a_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have h2b_ge2 := qpn_factorization_ge_two h_qpn hq_mem
  have ha_ge1 : 1 ≤ a := by omega
  have hb_ge1 : 1 ≤ b := by omega
  have hB_eq : B = p ^ (2 * a) * q ^ (2 * b) := by
    dsimp only [B]; rw [hT_eq, Finset.prod_pair hpq, ha_eq, hb_eq]
  have hN_eq : N = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by rw [hmul, hB_eq, hm0_eq, mul_assoc]
  have hcop_m0_p : Nat.Coprime m₀ p :=
    (((hm0_eq ▸ hB_eq ▸ hcop).coprime_dvd_right (dvd_mul_right _ _)).coprime_dvd_left
      (dvd_pow_self m₀ (by decide))).coprime_dvd_right (dvd_pow_self p (by omega))
  have hcop_m0_q : Nat.Coprime m₀ q :=
    (((hm0_eq ▸ hB_eq ▸ hcop).coprime_dvd_right (dvd_mul_left _ _)).coprime_dvd_left
      (dvd_pow_self m₀ (by decide))).coprime_dvd_right (dvd_pow_self q (by omega))
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have h_qpn_m0 : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := hN_eq ▸ h_qpn
  -- Unfold omegaUpperBoundAux 2 A (sigma A)
  set D := sigma A; set g := 2 * A - D; have hg_pos : 1 ≤ g := by omega
  set qMax := (2 * A * (D + 1) - 1) / g; set M := 2 * A * D * qMax
  have hgoal_eq : omegaUpperBoundAux 2 A D = 2 * M ^ 2 + M * qMax := by
    unfold omegaUpperBoundAux; dsimp only; have hne0 : D ≠ 0 := by omega
    simp only [hsigA_lt, hne0, ↓reduceIte]; rfl
  rw [hgoal_eq]
  have hqMax_ge1 : 1 ≤ qMax := by
    dsimp only [qMax]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
    have h1 : 4 * A ≤ 2 * A * (D + 1) := by
      have : 2 ≤ D + 1 := by omega
      calc 4 * A = 2 * A * 2 := by ring
        _ ≤ 2 * A * (D + 1) := Nat.mul_le_mul_left (2 * A) this
    omega
  -- Split into super-critical vs sub-critical smaller prime p
  by_cases hsub : D * p < 2 * A * (p - 1)
  · -- Case 1: Sub-critical p
    have hsub_m0 : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1) := by
      simpa only [← hm0_eq] using hsub
    have hq_sub := qpn_two_prime_tail_subcritical_q_bound hp_prime hq_prime hpq
      hcop_m0_p hcop_m0_q hsub_m0 h_qpn_m0
    rw [← hm0_eq] at hq_sub
    set gp := 2 * A * (p - 1) - D * p
    have hgp_pos : 1 ≤ gp := by omega
    have hgp_id : g * (p - 1) = gp + D := by
      dsimp only [g, gp]
      zify [le_of_lt hsigA_lt, hp_prime.one_le, le_of_lt hsub]
      ring
    have hq_le_qMax : q ≤ qMax := by
      dsimp only [qMax]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
      have hmul_g : g * (gp * q) < g * (2 * A * (p - 1)) :=
        Nat.mul_lt_mul_of_pos_left hq_sub (by omega)
      have h1 : g * (2 * A * (p - 1)) = 2 * A * (gp + D) := by
        calc g * (2 * A * (p - 1)) = 2 * A * (g * (p - 1)) := by ring
          _ = 2 * A * (gp + D) := by rw [hgp_id]
      have h2 : 2 * A * (gp + D) ≤ 2 * A * (D + 1) * gp := by
        have hD_le : D ≤ D * gp := Nat.le_mul_of_pos_right D hgp_pos
        have hsum : gp + D ≤ (D + 1) * gp := by
          calc gp + D ≤ gp + D * gp := Nat.add_le_add_left hD_le gp
            _ = (D + 1) * gp := by ring
        calc 2 * A * (gp + D) ≤ 2 * A * ((D + 1) * gp) := Nat.mul_le_mul_left (2 * A) hsum
          _ = 2 * A * (D + 1) * gp := by ring
      have h3 : (g * q) * gp < (2 * A * (D + 1)) * gp := by
        calc (g * q) * gp = g * (gp * q) := by ring
          _ < g * (2 * A * (p - 1)) := hmul_g
          _ = 2 * A * (gp + D) := h1
          _ ≤ 2 * A * (D + 1) * gp := h2
      have h4 : g * q < 2 * A * (D + 1) := Nat.lt_of_mul_lt_mul_right h3
      rw [Nat.mul_comm]
      omega
    -- Bound p < 4 * A / g <= 4 * D
    have h_euler := two_prime_euler_ineq hp_prime hq_prime hpq hcop_m0_p hcop_m0_q h_qpn_m0
    have hp_eb := smaller_prime_bound_of_euler hp_prime.two_le (le_of_lt hp_lt_q)
      (hm0_eq ▸ hsigA_lt) h_euler
    rw [← hm0_eq] at hp_eb h_euler
    have hp_lt_4D : p < 4 * D := by
      have h1 : p ≤ (2 * A - sigma A) * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    -- Euler balance identity: P < 2 * D * q ∨ Q < 2 * D * q
    set P := p ^ (2 * a)
    set Q := q ^ (2 * b)
    have hmin_pow : P < 2 * D * q ∨ Q < 2 * D * q :=
      two_prime_min_pow_lt_two_mul_D_q h_qpn hp_prime hq_prime hpq hp_ge3 hp_add2_le_q
        hsigA_pos hp_lt_4D (by rw [hmul, hB_eq]) (by simpa only [hB_eq] using hcop) h_euler
    -- Couple the bounded prime power with qpn_cofactor_pow_lt_two_mul_cofactor_add_prime
    rcases hmin_pow with hP_lt | hQ_lt
    · set A₁ := A * P
      have hA1_le : A₁ ≤ M := by
        dsimp only [A₁, M]
        have h1 : P ≤ 2 * D * qMax := le_trans (le_of_lt hP_lt) (Nat.mul_le_mul_left (2 * D) hq_le_qMax)
        calc A * P ≤ A * (2 * D * qMax) := Nat.mul_le_mul_left A h1
          _ = 2 * A * D * qMax := by ring
      have hN_A1 : N = A₁ * Q := by rw [hmul, hB_eq, mul_assoc]
      have hcop_A1_q : Nat.Coprime A₁ q :=
        (hm0_eq ▸ hcop_m0_q.pow_left 2).mul_left (hcop_pq.pow_left (2 * a))
      have hexact_q : ExactValuation q (2 * b) N := by
        rw [hN_A1]; exact exactVal_of_coprime_mul hq_prime hcop_A1_q
      have hlin_q := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hq_prime hb_ge1 hexact_q
      have hdiv_q : N / Q = A₁ := by rw [hN_A1, Nat.mul_div_cancel _ (Nat.pow_pos hq_prime.pos)]
      dsimp only at hlin_q
      rw [hdiv_q] at hlin_q
      have hQ_lt' : Q < 2 * A₁ + q := lt_of_le_of_lt hlin_q.1 hlin_q.2
      have hA1_pos : 0 < A₁ := Nat.mul_pos hA_pos (Nat.pow_pos hp_prime.pos)
      calc N = A₁ * Q := hN_A1
        _ < A₁ * (2 * A₁ + q) := Nat.mul_lt_mul_of_pos_left hQ_lt' hA1_pos
        _ = 2 * A₁ ^ 2 + A₁ * q := by ring
        _ ≤ 2 * M ^ 2 + M * qMax := by
            exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hA1_le 2))
              (Nat.mul_le_mul hA1_le hq_le_qMax)
    · set A₁ := A * Q
      have hA1_le : A₁ ≤ M := by
        dsimp only [A₁, M]
        have h1 : Q ≤ 2 * D * qMax := le_trans (le_of_lt hQ_lt) (Nat.mul_le_mul_left (2 * D) hq_le_qMax)
        calc A * Q ≤ A * (2 * D * qMax) := Nat.mul_le_mul_left A h1
          _ = 2 * A * D * qMax := by ring
      have hN_A1 : N = A₁ * P := by rw [hmul, hB_eq]; ring
      have hcop_A1_p : Nat.Coprime A₁ p :=
        (hm0_eq ▸ hcop_m0_p.pow_left 2).mul_left (hcop_pq.symm.pow_left (2 * b))
      have hexact_p : ExactValuation p (2 * a) N := by
        rw [hN_A1]; exact exactVal_of_coprime_mul hp_prime hcop_A1_p
      have hlin_p := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hp_prime ha_ge1 hexact_p
      have hdiv_p : N / P = A₁ := by rw [hN_A1, Nat.mul_div_cancel _ (Nat.pow_pos hp_prime.pos)]
      dsimp only at hlin_p
      rw [hdiv_p] at hlin_p
      have hP_lt' : P < 2 * A₁ + p := lt_of_le_of_lt hlin_p.1 hlin_p.2
      have hA1_pos : 0 < A₁ := Nat.mul_pos hA_pos (Nat.pow_pos hq_prime.pos)
      calc N = A₁ * P := hN_A1
        _ < A₁ * (2 * A₁ + p) := Nat.mul_lt_mul_of_pos_left hP_lt' hA1_pos
        _ = 2 * A₁ ^ 2 + A₁ * p := by ring
        _ ≤ 2 * M ^ 2 + M * qMax := by
            exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hA1_le 2))
              (Nat.mul_le_mul hA1_le (le_trans (le_of_lt hp_lt_q) hq_le_qMax))
  · -- Case 2: Super-critical p (2 * A * (p - 1) ≤ D * p)
    have hsup_ne : D * p ≠ 2 * A * (p - 1) := by
      have hodd_Dp : Odd (D * p) := hodd_sigA.mul hp_odd
      have heven_rhs : Even (2 * A * (p - 1)) := ⟨A * (p - 1), by ring⟩
      intro heq
      rw [heq] at hodd_Dp
      exact (Nat.not_odd_iff_even.mpr heven_rhs) hodd_Dp
    have hsup_gt : 2 * A * (p - 1) + 1 ≤ D * p := by omega
    set P := p ^ (2 * a)
    set Q := q ^ (2 * b)
    have hP_pos : 0 < P := Nat.pow_pos hp_prime.pos
    have hQ_gt1 : 1 < Q := by
      calc 1 < q := hq_prime.one_lt
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * b) := Nat.pow_le_pow_right hq_prime.pos (by omega)
    have hcop_AP_Q : Nat.Coprime (A * P) Q :=
      (hm0_eq ▸ (hcop_m0_q.pow_left 2).pow_right (2 * b)).mul_left
        ((hcop_pq.pow_left (2 * a)).pow_right (2 * b))
    have hsig_AP_lt : sigma (A * P) < 2 * (A * P) :=
      qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.mul_pos hA_pos hP_pos) hQ_gt1
        (by rw [hmul, hB_eq, mul_assoc]) hcop_AP_Q
    have hsig_AP_eq : sigma (A * P) = D * sigma P := by
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul (hm0_eq ▸ (hcop_m0_p.pow_left 2).pow_right (2 * a))
    rw [hsig_AP_eq] at hsig_AP_lt
    have hgp_eq : (p - 1) * sigma P + 1 = p * P := by
      have h := pred_mul_sigma_prime_pow_add_one hp_prime (2 * a)
      rw [pow_succ, mul_comm P p] at h; exact h
    have hP_lt_D : P < D := by
      have hmul_p1 : (p - 1) * (D * sigma P) < (p - 1) * (2 * (A * P)) :=
        Nat.mul_lt_mul_of_pos_left hsig_AP_lt (by omega)
      have h1 : (p - 1) * (D * sigma P) + D = D * p * P := by
        calc (p - 1) * (D * sigma P) + D = D * ((p - 1) * sigma P + 1) := by ring
          _ = D * (p * P) := by rw [hgp_eq]
          _ = D * p * P := by ring
      have h2 : (p - 1) * (2 * (A * P)) = (2 * A * (p - 1)) * P := by ring
      have h3 : (2 * A * (p - 1) + 1) * P ≤ D * p * P := Nat.mul_le_mul_right P hsup_gt
      linarith
    -- Apply m = 1 base case qpn_prefix_base_case to S' = insert p S
    set S' := insert p S
    have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hpT).2
    have hS'_sub : S' ⊆ N.primeFactors := Finset.insert_subset hp_mem hS
    have hcard_S' : (N.primeFactors \ S').card = 1 := by
      have hdiff : N.primeFactors \ S' = {q} := by
        ext r
        simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro ⟨hrN, hrp, hrS⟩
          have hrT : r ∈ T := Finset.mem_sdiff.mpr ⟨hrN, hrS⟩
          rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hrT
          exact hrT.resolve_left hrp
        · rintro rfl
          exact ⟨hq_mem, hpq.symm, (Finset.mem_sdiff.mp hqT).2⟩
      rw [hdiff, Finset.card_singleton]
    have hbase := qpn_prefix_base_case h_qpn hS'_sub hcard_S'
    dsimp only at hbase
    have hA'_eq : ∏ r ∈ S', r ^ N.factorization r = A * P := by
      dsimp only [S', A, P]
      rw [Finset.prod_insert hp_notS, ha_eq, mul_comm]
    rw [hA'_eq] at hbase
    set A₁ := A * P
    have hdiv_le : (2 * A₁ - 1) / (2 * A₁ - sigma A₁) ≤ 2 * A₁ :=
      le_trans (Nat.div_le_self _ _) (by omega)
    have hN_lt_4A1 : N < 4 * A₁ ^ 2 := by
      have h1 : A₁ * ((2 * A₁ - 1) / (2 * A₁ - sigma A₁)) ≤ A₁ * (2 * A₁) :=
        Nat.mul_le_mul_left A₁ hdiv_le
      have h2 : 2 * A₁ ^ 2 + A₁ * (2 * A₁) = 4 * A₁ ^ 2 := by ring
      omega
    have hA1_le_AD : A₁ ≤ A * D := Nat.mul_le_mul_left A (le_of_lt hP_lt_D)
    have h2AD_le_M : 2 * (A * D) ≤ M := by
      dsimp only [M]
      have : 2 * A * D * 1 ≤ 2 * A * D * qMax := Nat.mul_le_mul_left _ hqMax_ge1
      linarith
    have h4A1_le : 4 * A₁ ^ 2 ≤ 2 * M ^ 2 := by
      have h1 : (2 * A₁) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 4 * A₁ ^ 2 = (2 * A₁) ^ 2 := by ring
      omega
    omega

/-- **Gap-Preserving Prefix-Aware Upper Bound**: for any quasiperfect `N` and
    `S ⊆ N.primeFactors` with `m = (N.primeFactors \ S).card ≥ 1`,
    `N < omegaUpperBoundAux m A (sigma A)` where `A = ∏ p ∈ S, p ^ N.factorization p`. -/
theorem qpn_prefix_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (S : Finset ℕ), S ⊆ N.primeFactors →
      (N.primeFactors \ S).card = m →
      N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p)
        (sigma (∏ p ∈ S, p ^ N.factorization p)) := by
  intro m hm S hS hcard
  set A := ∏ p ∈ S, p ^ N.factorization p
  have hsigA_lt : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hS (by omega)
  match m with
  | 0 => omega
  | 1 =>
    unfold omegaUpperBoundAux
    simp only [hsigA_lt, ↓reduceIte]
    exact qpn_prefix_base_case h_qpn hS hcard
  | 2 =>
    exact qpn_prefix_two_prime_case h_qpn hS hcard
  | m' + 3 =>
    set M := m' + 3
    set C := if M ≤ sigma A + 1 then 1 else M
    have hC1 : 1 ≤ C := by dsimp only [C]; split_ifs <;> omega
    have hscale : (N.primeFactors \ (S ∪ ∅)).card ≤
        sigma A * (∏ p ∈ (∅ : Finset ℕ), p) + 1 ∨
        (N.primeFactors \ (S ∪ ∅)).card ≤ C := by
      simp only [Finset.union_empty, Finset.prod_empty, mul_one, hcard]
      by_cases hle : M ≤ sigma A + 1
      · exact Or.inl hle
      · right; dsimp only [C]; rw [if_neg hle]
    have hUV := qpn_uv_upper_bound h_qpn C hC1 (2 * M) S ∅ hS (Finset.empty_subset _)
      (Finset.disjoint_empty_right S) (by simp [hcard]) (by simp [hcard]; omega) hscale
    have hN_q := hUV.1 (by simpa only [Finset.prod_empty, mul_one] using hsigA_lt)
    simp only [Finset.prod_empty, mul_one, Finset.union_empty, Finset.card_empty,
      add_zero, hcard] at hN_q
    set g := 2 * A - sigma A
    have hg1 : 1 ≤ g := by omega
    have hnum_eq : (C : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / (g : ℚ)) =
        ((4 * C * A ^ 2 : ℕ) : ℚ) / (g : ℚ) := by
      push_cast; ring
    have hle : (C : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / (g : ℚ)) ≤
        (((4 * C * A ^ 2 + (g - 1)) / g : ℕ) : ℚ) := by
      rw [hnum_eq]
      exact div_le_ceilDiv_cast hg1
    have hlt_q : (N : ℚ) <
        ((((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * M - 1)) : ℕ) : ℚ) := by
      rw [Nat.cast_pow]
      exact lt_of_lt_of_le hN_q (pow_le_pow_left₀ (by positivity) hle _)
    have hlt_nat : N < ((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * M - 1)) := by
      exact_mod_cast hlt_q
    change N < omegaUpperBoundAux (m' + 3) A (sigma A)
    dsimp only [omegaUpperBoundAux]
    simp only [hsigA_lt, ↓reduceIte]
    exact hlt_nat

/-- **Monotone Gap-Preserving Prefix-Aware Upper Bound**: for any quasiperfect `N`,
    `S ⊆ N.primeFactors`, and `m ≥ 1` with `(N.primeFactors \ S).card ≤ m`,
    `N < omegaUpperBoundAux m A (sigma A)`. -/
@[ualbf_core_theorem]
theorem qpn_prefix_upper_bound_le {N m : ℕ} (h_qpn : IsQuasiperfect N)
    (hm : 1 ≤ m) {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (hcard : (N.primeFactors \ S).card ≤ m) :
    N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p)
      (sigma (∏ p ∈ S, p ^ N.factorization p)) := by
  set A := ∏ p ∈ S, p ^ N.factorization p
  have hA_pos : 1 ≤ A :=
    Finset.one_le_prod' fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS hp)).pos
  by_cases h0 : (N.primeFactors \ S).card = 0
  · have hdiff : N.primeFactors \ S = ∅ := Finset.card_eq_zero.mp h0
    have hSeq : S = N.primeFactors := by
      ext p
      constructor
      · exact fun hp => hS hp
      · intro hp
        by_contra hnot
        exact Finset.notMem_empty p (hdiff ▸ Finset.mem_sdiff.mpr ⟨hp, hnot⟩)
    have hAN : A = N := by
      dsimp only [A]
      rw [hSeq]
      exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
    have hlt1 : N < omegaUpperBoundAux 1 A (sigma A) := by
      rw [hAN]
      unfold omegaUpperBoundAux
      dsimp only
      have hN1 : 1 ≤ N := h_qpn.1
      have hsigN : ¬ (sigma N < 2 * N) := by have := h_qpn.2; omega
      simp only [hsigN, ↓reduceIte, Nat.div_one]
      nlinarith
    exact lt_of_lt_of_le hlt1 (omegaUpperBoundAux_mono_m (by decide) hm hA_pos)
  · have hcard1 : 1 ≤ (N.primeFactors \ S).card := by omega
    have hlt := qpn_prefix_upper_bound h_qpn (N.primeFactors \ S).card hcard1 S hS rfl
    exact lt_of_lt_of_le hlt (omegaUpperBoundAux_mono_m hcard1 hcard hA_pos)

end UALBF.QPN.UpperBoundByOmega
