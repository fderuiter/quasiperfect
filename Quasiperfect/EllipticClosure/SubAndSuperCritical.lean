import Quasiperfect.EllipticClosure.TwoPrime

/-!
# Sub-Critical Joint Two-Prime Closure and Super-Critical Floor Overflow
-/

namespace UALBF.QPN.EllipticClosure

open UALBF
open NumberTheory.QuadFormNeg2
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.QuadFormNeg2Bridge

/-! ### Part 3: Unconditional Joint Two-Prime Closure for Sub-Critical `(m₀, p)` Pairs -/

/-- Exact balance inequality for a two-prime tail `N = m₀² * p^(2a) * q^(2b)`:
    the positive Euler excess `Δ = σ(m₀²) p q - 2 m₀² (p - 1)(q - 1) ≥ 1` forces
    at least one of the two prime powers to be effectively bounded in terms of
    `σ(m₀²)`, `p`, and `q`: `p^(2a) < 3 * σ(m₀²) * q ∨ q^(2b) < 3 * σ(m₀²) * p`. -/
@[ualbf_core_theorem]
theorem two_prime_tail_min_pow_bound {m₀ p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    p ^ (2 * a) < 3 * sigma (m₀ ^ 2) * q ∨ q ^ (2 * b) < 3 * sigma (m₀ ^ 2) * p := by
  set N := m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)
  set D := sigma (m₀ ^ 2)
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hN0 : N = 0 := by simp [N, hm0]
    have := h_qpn.1
    omega
  have hD_pos : 1 ≤ D := one_le_sigma (Nat.pow_pos hm0_pos)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_m0_pq : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a) * q ^ (2 * b)) :=
    ((hcop_p.pow_left 2).pow_right (2 * a)).mul_right ((hcop_q.pow_left 2).pow_right (2 * b))
  have hcop_pa_qb : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    (hcop_pq.pow_left (2 * a)).pow_right (2 * b)
  have hsigma_N : sigma N = D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := by
    have hN_assoc : N = m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b)) := by simp [N, mul_assoc]
    rw [hN_assoc]
    change sigma (m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b))) =
      sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b)))
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_m0_pq, Nat.Coprime.sum_divisors_mul hcop_pa_qb]
  have hgp : (p - 1) * sigma (p ^ (2 * a)) + 1 = p * p ^ (2 * a) := by
    have h := pred_mul_sigma_prime_pow_add_one hp (2 * a)
    rw [pow_succ, mul_comm (p ^ (2 * a)) p] at h
    exact h
  have hgq : (q - 1) * sigma (q ^ (2 * b)) + 1 = q * q ^ (2 * b) := by
    have h := pred_mul_sigma_prime_pow_add_one hq (2 * b)
    rw [pow_succ, mul_comm (q ^ (2 * b)) q] at h
    exact h
  have h_euler : 2 * m₀ ^ 2 * (p - 1) * (q - 1) < D * p * q :=
    two_prime_euler_ineq hp hq hpq hcop_p hcop_q h_qpn
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  set P : ℤ := ((p ^ (2 * a) : ℕ) : ℤ)
  set Q : ℤ := ((q ^ (2 * b) : ℕ) : ℤ)
  set SP : ℤ := (sigma (p ^ (2 * a)) : ℤ)
  set SQ : ℤ := (sigma (q ^ (2 * b)) : ℤ)
  have hqpn_z : (2 : ℤ) * (m₀ : ℤ) ^ 2 * P * Q + 1 = (D : ℤ) * SP * SQ := by
    have h2 := h_qpn.2
    rw [hsigma_N] at h2
    have h2' : 2 * (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) + 1 =
        D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := h2.symm
    have hcast : ((2 * (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) + 1 : ℕ) : ℤ) =
        ((D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) : ℕ) : ℤ) := by exact_mod_cast h2'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hcast
    have hm0sq : ((m₀ ^ 2 : ℕ) : ℤ) = (m₀ : ℤ) ^ 2 := by push_cast; rfl
    rw [hm0sq] at hcast
    change 2 * ((m₀ : ℤ) ^ 2 * P * Q) + 1 = (D : ℤ) * (SP * SQ) at hcast
    linarith
  have hgp_z : ((p : ℤ) - 1) * SP = (p : ℤ) * P - 1 := by
    have hcast : (((p - 1) * sigma (p ^ (2 * a)) + 1 : ℕ) : ℤ) =
        ((p * p ^ (2 * a) : ℕ) : ℤ) := by exact_mod_cast hgp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hp1] at hcast
    change ((p : ℤ) - 1) * SP + 1 = (p : ℤ) * P at hcast
    linarith
  have hgq_z : ((q : ℤ) - 1) * SQ = (q : ℤ) * Q - 1 := by
    have hcast : (((q - 1) * sigma (q ^ (2 * b)) + 1 : ℕ) : ℤ) =
        ((q * q ^ (2 * b) : ℕ) : ℤ) := by exact_mod_cast hgq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hq1] at hcast
    change ((q : ℤ) - 1) * SQ + 1 = (q : ℤ) * Q at hcast
    linarith
  set Δ : ℤ := (D : ℤ) * (p : ℤ) * (q : ℤ) - 2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1)
  have h_id_z :
      Δ * P * Q + (D : ℤ) =
        (D : ℤ) * (p : ℤ) * P + (D : ℤ) * (q : ℤ) * Q + ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have hmul : ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (m₀ : ℤ) ^ 2 * P * Q + 1) =
        (D : ℤ) * (((p : ℤ) - 1) * SP) * (((q : ℤ) - 1) * SQ) := by
      calc ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (m₀ : ℤ) ^ 2 * P * Q + 1)
          = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((D : ℤ) * SP * SQ) := by rw [hqpn_z]
        _ = (D : ℤ) * (((p : ℤ) - 1) * SP) * (((q : ℤ) - 1) * SQ) := by ring
    rw [hgp_z, hgq_z] at hmul
    dsimp only [Δ]
    linarith
  have hΔ_ge1 : (1 : ℤ) ≤ Δ := by
    dsimp only [Δ]
    zify [hp1, hq1] at h_euler
    linarith
  by_contra hboth
  push Not at hboth
  obtain ⟨hpa_ge, hqb_ge⟩ := hboth
  have hpa_z : (3 : ℤ) * (D : ℤ) * (q : ℤ) ≤ P := by
    have h := (Nat.cast_le (α := ℤ)).mpr hpa_ge
    simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using h
  have hqb_z : (3 : ℤ) * (D : ℤ) * (p : ℤ) ≤ Q := by
    have h := (Nat.cast_le (α := ℤ)).mpr hqb_ge
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat] using h
  have hD_z : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
  have hp_z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hpa_pos : (0 : ℤ) ≤ P := Nat.cast_nonneg _
  have hqb_pos : (0 : ℤ) ≤ Q := Nat.cast_nonneg _
  have hterm1 : (3 : ℤ) * ((D : ℤ) * (p : ℤ) * P) ≤ P * Q := by
    have := mul_le_mul_of_nonneg_left hqb_z hpa_pos
    linarith
  have hterm2 : (3 : ℤ) * ((D : ℤ) * (q : ℤ) * Q) ≤ P * Q := by
    have := mul_le_mul_of_nonneg_right hpa_z hqb_pos
    linarith
  have hterm3 : (3 : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1)) < P * Q := by
    have h1 : (3 : ℤ) * (q : ℤ) ≤ P := by
      have : (3 : ℤ) * (1 : ℤ) * (q : ℤ) ≤ (3 : ℤ) * (D : ℤ) * (q : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      linarith
    have h2 : (3 : ℤ) * (p : ℤ) ≤ Q := by
      have : (3 : ℤ) * (1 : ℤ) * (p : ℤ) ≤ (3 : ℤ) * (D : ℤ) * (p : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      linarith
    have h3 : (9 : ℤ) * (p : ℤ) * (q : ℤ) ≤ P * Q := by
      have hm := mul_le_mul h1 h2 (by linarith) hpa_pos
      linarith
    have h4 : ((p : ℤ) - 1) * ((q : ℤ) - 1) < (p : ℤ) * (q : ℤ) := by
      have : (0 : ℤ) < (p : ℤ) + (q : ℤ) - 1 := by linarith
      linarith [show ((p : ℤ) - 1) * ((q : ℤ) - 1) = (p : ℤ) * (q : ℤ) - ((p : ℤ) + (q : ℤ) - 1) by ring]
    have h5 : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos (by linarith) (by linarith)
    linarith
  have hΔ_mul : P * Q ≤ Δ * P * Q := by
    have hprod_nn : (0 : ℤ) ≤ P * Q := mul_nonneg hpa_pos hqb_pos
    have hm := mul_le_mul_of_nonneg_right hΔ_ge1 hprod_nn
    linarith
  linarith

/-- **Unconditional Sub-Critical Two-Prime Tail Closure Above `qMin`**:
    whenever `(m₀, p)` is Euler sub-critical (`σ(m₀²) * p < 2 * m₀² * (p - 1)`) and
    `2 * m₀² * (p - 1) ≤ (2 * m₀² * (p - 1) - σ(m₀²) * p) * qMin`, no quasiperfect
    number of the form `m₀² * p^(2a) * q^(2b)` (`q ≠ p`, `qMin ≤ q`, `gcd(m₀, q) = 1`)
    exists for any `a, b ≥ 1`. In particular, setting `qMin = p + 1` closes the entire
    ordered two-prime tail (`p < q`) in O(1). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closure_ge {m₀ p qMin : ℕ}
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1))
    (hqMin : 2 * m₀ ^ 2 * (p - 1) ≤ (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → qMin ≤ q → 1 ≤ b → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b _ hq hqp hq_ge _ hcop_q h_qpn
  have hbound := qpn_two_prime_tail_subcritical_q_bound hp hq (Ne.symm hqp) hcop_p hcop_q hsub h_qpn
  have hmul : (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin ≤
      (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * q :=
    Nat.mul_le_mul_left _ hq_ge
  omega

/-- **Unconditional Joint Two-Prime Tail Finiteness for Sub-Critical `(m₀, p)` Pairs**:
    for any fixed exact prefix `m₀` and prime `p` (`Nat.Coprime m₀ p`) in the Euler
    sub-critical regime `σ(m₀²) * p < 2 * m₀² * (p - 1)`, the entire 3-parameter set of
    two-prime tail extensions `(a, q, b)` (`1 ≤ a`, `q` prime, `q ≠ p`, `1 ≤ b`,
    `Nat.Coprime m₀ q`) such that `m₀² * p^(2a) * q^(2b)` is quasiperfect is
    unconditionally finite. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_joint_finite (m₀ p : ℕ)
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1)) :
    Set.Finite { aqb : ℕ × ℕ × ℕ |
      1 ≤ aqb.1 ∧ aqb.2.1.Prime ∧ aqb.2.1 ≠ p ∧ 1 ≤ aqb.2.2 ∧ Nat.Coprime m₀ aqb.2.1 ∧
      IsQuasiperfect (m₀ ^ 2 * p ^ (2 * aqb.1) * aqb.2.1 ^ (2 * aqb.2.2)) } := by
  set D := sigma (m₀ ^ 2)
  set Qmax := 2 * m₀ ^ 2 * (p - 1)
  set A0 := 3 * D * Qmax
  set B0 := 3 * D * p
  set S_a := (Finset.range (A0 + 1) ×ˢ Finset.range (Qmax + 1)).biUnion fun aq =>
    (Finset.range (2 * sigma ((m₀ * p ^ aq.1) ^ 2) + 1)).map
      ⟨fun b => (aq.1, aq.2, b), fun _ _ h => by injection h with _ h'; injection h'⟩
  set S_b := (Finset.range (Qmax + 1) ×ˢ Finset.range (B0 + 1)).biUnion fun qb =>
    (Finset.range (2 * sigma ((m₀ * qb.1 ^ qb.2) ^ 2) + 1)).map
      ⟨fun a => (a, qb.1, qb.2), fun _ _ h => by injection h⟩
  refine ((S_a ∪ S_b).finite_toSet).subset ?_
  intro ⟨a, q, b⟩ ⟨ha, hq, hqp, hb, hcop_q, h_qpn⟩
  dsimp only at ha hq hqp hb hcop_q h_qpn
  have hq_bound : (Qmax - D * p) * q < Qmax :=
    qpn_two_prime_tail_subcritical_q_bound hp hq (Ne.symm hqp) hcop_p hcop_q hsub h_qpn
  have hgap_pos : 1 ≤ Qmax - D * p := by
    have : D * p < Qmax := hsub
    omega
  have hq_le : q ≤ Qmax := by
    have : q ≤ (Qmax - D * p) * q := Nat.le_mul_of_pos_left q hgap_pos
    omega
  have ha_lt_pow : a < p ^ (2 * a) := by
    calc a ≤ 2 * a := by omega
      _ < 2 ^ (2 * a) := Nat.lt_two_pow_self
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_left hp.two_le (2 * a)
  have hb_lt_pow : b < q ^ (2 * b) := by
    calc b ≤ 2 * b := by omega
      _ < 2 ^ (2 * b) := Nat.lt_two_pow_self
      _ ≤ q ^ (2 * b) := Nat.pow_le_pow_left hq.two_le (2 * b)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
  have hmin : p ^ (2 * a) < 3 * D * q ∨ q ^ (2 * b) < 3 * D * p :=
    two_prime_tail_min_pow_bound hp hq (Ne.symm hqp) hcop_p hcop_q h_qpn
  rcases hmin with hpa_lt | hqb_lt
  · have ha_le : a ≤ A0 := by
      have : 3 * D * q ≤ A0 := Nat.mul_le_mul_left (3 * D) hq_le
      omega
    have hqpn_q : IsQuasiperfect ((m₀ * p ^ a) ^ 2 * q ^ (2 * b)) := by
      have heq : (m₀ * p ^ a) ^ 2 * q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
        rw [mul_pow, ← pow_mul, mul_comm a 2]
      rwa [heq]
    have hcop_mpa_q : Nat.Coprime (m₀ * p ^ a) q := hcop_q.mul_left (hcop_pq.pow_left a)
    obtain ⟨_, _, _, _, _, hqb_bound⟩ :=
      qpn_one_prime_tail_norm_split_cofactor hq hb hcop_mpa_q hqpn_q
    have hb_lt : b < 2 * sigma ((m₀ * p ^ a) ^ 2) + 1 := by omega
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    left
    simp only [S_a, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨(a, q), ⟨by omega, by omega⟩, b, hb_lt, rfl⟩
  · have hb_le : b ≤ B0 := by omega
    have hqpn_p : IsQuasiperfect ((m₀ * q ^ b) ^ 2 * p ^ (2 * a)) := by
      have heq : (m₀ * q ^ b) ^ 2 * p ^ (2 * a) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
        rw [mul_pow, ← pow_mul, mul_comm b 2]; ring
      rwa [heq]
    have hcop_mqb_p : Nat.Coprime (m₀ * q ^ b) p := hcop_p.mul_left (hcop_pq.symm.pow_left b)
    obtain ⟨_, _, _, _, _, hpa_bound⟩ :=
      qpn_one_prime_tail_norm_split_cofactor hp ha hcop_mqb_p hqpn_p
    have ha_lt : a < 2 * sigma ((m₀ * q ^ b) ^ 2) + 1 := by omega
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    right
    simp only [S_b, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨(q, b), ⟨by omega, by omega⟩, a, ha_lt, rfl⟩

/-- Explicit predicate isolating the remaining **super-critical `(m₀, p)` two-prime tail gap**,
    where the Euler limit of `m₀² * p^∞` already reaches or exceeds `2`
    (`2 * m₀² * (p - 1) ≤ σ(m₀²) * p`), so `q` is not bounded uniformly in `a` by the
    Euler abundancy limit alone. For every fixed `(m₀, p, a)` slice inside this regime,
    second-prime finiteness holds unconditionally via `qpn_two_prime_tail_fixed_first_prime_finite`. -/
def IsSuperCriticalTwoPrimePrefix (m₀ p : ℕ) : Prop :=
  2 * m₀ ^ 2 * (p - 1) ≤ sigma (m₀ ^ 2) * p

/-- Structural dichotomy for any two-prime tail prefix `(m₀, p)`: either `(m₀, p)` lies in the
    Euler sub-critical regime (where `(a, q, b)` is unconditionally jointly finite by
    `qpn_two_prime_tail_subcritical_joint_finite`), or it lies in the explicitly isolated
    super-critical gap `IsSuperCriticalTwoPrimePrefix m₀ p`. -/
theorem qpn_two_prime_tail_subcritical_or_supercritical (m₀ p : ℕ) (hp : p.Prime)
    (hcop_p : Nat.Coprime m₀ p) :
    Set.Finite { aqb : ℕ × ℕ × ℕ |
      1 ≤ aqb.1 ∧ aqb.2.1.Prime ∧ aqb.2.1 ≠ p ∧ 1 ≤ aqb.2.2 ∧ Nat.Coprime m₀ aqb.2.1 ∧
      IsQuasiperfect (m₀ ^ 2 * p ^ (2 * aqb.1) * aqb.2.1 ^ (2 * aqb.2.2)) } ∨
    IsSuperCriticalTwoPrimePrefix m₀ p := by
  by_cases hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1)
  · exact Or.inl (qpn_two_prime_tail_subcritical_joint_finite m₀ p hp hcop_p hsub)
  · exact Or.inr (Nat.le_of_not_lt hsub)

/-! ### Part 4: Super-Critical Valuation-Floor Overflow & Finite Pair Closure -/

/-- Prime-power abundancy monotonicity: for any prime `p` and exponents `e ≤ k`,
    `σ(p^e) / p^e ≤ σ(p^k) / p^k`, cleared of denominators as
    `σ(p^e) * p^k ≤ σ(p^k) * p^e`. -/
lemma sigma_prime_pow_mul_le_of_le {p e k : ℕ} (hp : p.Prime) (hek : e ≤ k) :
    sigma (p ^ e) * p ^ k ≤ sigma (p ^ k) * p ^ e := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he := pred_mul_sigma_prime_pow_add_one hp e
  have hk := pred_mul_sigma_prime_pow_add_one hp k
  have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right hp.pos hek
  have hmul : (p - 1) * (sigma (p ^ e) * p ^ k) ≤ (p - 1) * (sigma (p ^ k) * p ^ e) := by
    have h1 : (p - 1) * (sigma (p ^ e) * p ^ k) = ((p - 1) * sigma (p ^ e)) * p ^ k := by ring
    have h2 : (p - 1) * (sigma (p ^ k) * p ^ e) = ((p - 1) * sigma (p ^ k)) * p ^ e := by ring
    rw [h1, h2]
    have he' : (p - 1) * sigma (p ^ e) = p ^ (e + 1) - 1 := by omega
    have hk' : (p - 1) * sigma (p ^ k) = p ^ (k + 1) - 1 := by omega
    rw [he', hk']
    have hpe1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    zify [hpe1, hpk1]
    have hz : ((p : ℤ) ^ e) ≤ ((p : ℤ) ^ k) := by exact_mod_cast hpow
    rw [pow_succ, pow_succ]
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hp1

/-- **Super-Critical Valuation-Floor Overflow Refutation**:
    for any two-prime tail `N = m₀² * p^(2a) * q^(2b)` (`p ≠ q` prime, `a, b ≥ 1`,
    `gcd(m₀, p) = gcd(m₀, q) = 1`), if a proven valuation floor `e ≤ v_p(N)` forces
    `2 * (m₀² * p^e) ≤ σ(m₀² * p^e)`, then `N` cannot be quasiperfect. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_supercritical_floor_overflow {m₀ p q a b e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)))
    (he : e ≤ (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)).factorization p)
    (hov : 2 * (m₀ ^ 2 * p ^ e) ≤ sigma (m₀ ^ 2 * p ^ e)) :
    False := by
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have := h_qpn.1
    simp [hm0] at this
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_rp : Nat.Coprime (m₀ ^ 2 * q ^ (2 * b)) p :=
    (hcop_p.pow_left 2).mul_left (hcop_pq.symm.pow_left (2 * b))
  have hN_rp : m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) = (m₀ ^ 2 * q ^ (2 * b)) * p ^ (2 * a) := by
    ring
  have hfac_p : (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)).factorization p = 2 * a := by
    rw [hN_rp]
    exact prime_pow_factorization_eq hp
      (Nat.mul_pos (Nat.pow_pos hm0_pos) (Nat.pow_pos hq.pos)) hcop_rp
  have he_le : e ≤ 2 * a := by omega
  have hcop_mp_e : Nat.Coprime (m₀ ^ 2) (p ^ e) := (hcop_p.pow_left 2).pow_right e
  have hcop_mp_2a : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a)) := (hcop_p.pow_left 2).pow_right (2 * a)
  have hsig_e : sigma (m₀ ^ 2 * p ^ e) = sigma (m₀ ^ 2) * sigma (p ^ e) := by
    unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_mp_e
  have hsig_2a : sigma (m₀ ^ 2 * p ^ (2 * a)) = sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) := by
    unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_mp_2a
  have hmono := sigma_prime_pow_mul_le_of_le hp he_le
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have h2a_ge : 2 * (m₀ ^ 2 * p ^ (2 * a)) ≤ sigma (m₀ ^ 2 * p ^ (2 * a)) := by
    rw [hsig_e] at hov
    rw [hsig_2a]
    apply Nat.le_of_mul_le_mul_right _ hpe_pos
    calc 2 * (m₀ ^ 2 * p ^ (2 * a)) * p ^ e
        = 2 * (m₀ ^ 2 * p ^ e) * p ^ (2 * a) := by ring
      _ ≤ sigma (m₀ ^ 2) * sigma (p ^ e) * p ^ (2 * a) := Nat.mul_le_mul_right _ hov
      _ = sigma (m₀ ^ 2) * (sigma (p ^ e) * p ^ (2 * a)) := by ring
      _ ≤ sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * p ^ e) := Nat.mul_le_mul_left _ hmono
      _ = sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) * p ^ e := by ring
  have hcop_unit : Nat.Coprime (m₀ ^ 2 * p ^ (2 * a)) (q ^ (2 * b)) :=
    ((hcop_q.pow_left 2).mul_left (hcop_pq.pow_left (2 * a))).pow_right (2 * b)
  have hqb_gt1 : 1 < q ^ (2 * b) := by
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * b) := Nat.pow_le_pow_right hq.pos (by omega)
  have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn
    (Nat.mul_pos (Nat.pow_pos hm0_pos) (Nat.pow_pos hp.pos)) hqb_gt1 rfl hcop_unit
  omega

/-- **Relational `33 ∣ N` Super-Critical Refutation**:
    whenever `3 ∣ m₀`, `¬ (3^6 ∣ m₀)` (so `v_3(m₀²) < 12`), and `gcd(m₀, 11) = gcd(m₀, q) = 1`,
    no two-prime tail `N = m₀² * 11^(2a) * q^(2b)` (`a ≥ 1`, `q ≠ 11`) can be quasiperfect,
    directly via `UALBF.QPN.PeriodicValuation.val_3_ge_12_of_div_33`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_supercritical_div33 {m₀ q a b : ℕ}
    (hq : q.Prime) (ha : 1 ≤ a)
    (h3 : 3 ∣ m₀) (h3_lt : ¬ (3 ^ 6 ∣ m₀))
    (hcop_q : Nat.Coprime m₀ q) :
    ¬ IsQuasiperfect (m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b)) := by
  intro h_qpn
  have h3_dvd_N : 3 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h3 (by decide)) _) _
  have h11_dvd_N : 11 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) _) _
  have h33 : 33 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd_N h11_dvd_N
  have hv3 := UALBF.QPN.PeriodicValuation.val_3_ge_12_of_div_33 h_qpn h33
  have hm0_ne : m₀ ≠ 0 := by
    intro h0; have := h_qpn.1; simp [h0] at this
  have h11_ne : (11 : ℕ) ^ (2 * a) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hq_ne : q ^ (2 * b) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq.pos)
  have hq_ne3 : q ≠ 3 := by
    intro hq3; subst hq3
    have := Nat.dvd_gcd h3 dvd_rfl
    rw [hcop_q.gcd_eq_one] at this
    omega
  have hnot3_11 : ¬ (3 ∣ 11 ^ (2 * a)) := fun hd => by
    have := Nat.prime_three.dvd_of_dvd_pow hd; omega
  have hnot3_q : ¬ (3 ∣ q ^ (2 * b)) := fun hd => by
    have h3q := Nat.prime_three.dvd_of_dvd_pow hd
    exact hq_ne3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm)
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hm0_ne) h11_ne) hq_ne,
    Finsupp.add_apply, Nat.factorization_mul (pow_ne_zero 2 hm0_ne) h11_ne,
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hnot3_11,
    Nat.factorization_eq_zero_of_not_dvd hnot3_q] at hv3
  have hm0_v3 : 6 ≤ m₀.factorization 3 := by omega
  exact h3_lt ((Nat.prime_three.pow_dvd_iff_le_factorization hm0_ne).mpr hm0_v3)

/-- **Layer 2 Finite-Check Closure for a Fixed Two-Prime Pair `(p, q)`**:
    using `two_prime_tail_min_pow_bound`, refuting `m₀² * p^(2a) * q^(2b)` for all `a, b ≥ 1`
    reduces unconditionally to checking only the finitely many `a ≥ 1` with
    `p^(2a) < 3 * σ(m₀²) * q` and `b ≥ 1` with `q^(2b) < 3 * σ(m₀²) * p`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_pair_closure_of_finite_check {m₀ p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (hA : ∀ a : ℕ, 1 ≤ a → p ^ (2 * a) < 3 * sigma (m₀ ^ 2) * q →
      ∀ b : ℕ, 1 ≤ b → ¬ IsQuasiperfect ((m₀ * p ^ a) ^ 2 * q ^ (2 * b)))
    (hB : ∀ b : ℕ, 1 ≤ b → q ^ (2 * b) < 3 * sigma (m₀ ^ 2) * p →
      ∀ a : ℕ, 1 ≤ a → ¬ IsQuasiperfect ((m₀ * q ^ b) ^ 2 * p ^ (2 * a))) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a b ha hb h_qpn
  rcases two_prime_tail_min_pow_bound hp hq hpq hcop_p hcop_q h_qpn with hpa_lt | hqb_lt
  · have heq : (m₀ * p ^ a) ^ 2 * q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, mul_comm a 2]
    exact hA a ha hpa_lt b hb (heq.symm ▸ h_qpn)
  · have heq : (m₀ * q ^ b) ^ 2 * p ^ (2 * a) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, mul_comm b 2]; ring
    exact hB b hb hqb_lt a ha (heq.symm ▸ h_qpn)

/-- **Layer 2 Ordered Sub-Critical Two-Prime Closure**:
    for a sub-critical `(m₀, p)` with Euler cutoff `qMin`, refuting every ordered pair
    `(p, q)` with `p < q < qMin` closes the entire ordered two-prime tail `p < q`
    for all `a, b ≥ 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_ordered_closure {m₀ p qMin : ℕ}
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1))
    (hqMin : 2 * m₀ ^ 2 * (p - 1) ≤ (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin)
    (hfin : ∀ q : ℕ, q.Prime → p < q → q < qMin → Nat.Coprime m₀ q →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → p < q → 1 ≤ b → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hpq hb hcop_q h_qpn
  by_cases hlt : q < qMin
  · exact hfin q hq hpq hlt hcop_q a b ha hb h_qpn
  · exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub hqMin
      a q b ha hq (Nat.ne_of_gt hpq) (Nat.le_of_not_lt hlt) hb hcop_q h_qpn

end UALBF.QPN.EllipticClosure
