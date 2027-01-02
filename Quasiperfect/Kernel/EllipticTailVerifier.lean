import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.FactorCertSoundness
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.EllipticClosure
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor

/-!
# Soundness Verifier for `EllipticTailCert`

Proves pure-kernel soundness of `checkEllipticTailCert` against
`Quasiperfect.EllipticClosure` (`qpn_one_prime_tail_closure_of_finite_check`,
`qpn_two_prime_tail_subcritical_q_bound`, `qpn_two_prime_tail_subcritical_closure_ge`)
and `Quasiperfect.BasicProperties` (`qpn_proper_unitary_sigma_lt_two_mul`,
`qpn_is_odd_square`):

- `checkEllipticTailCert_onePrimeOverflow_sound`: a passing `.onePrimeOverflow`
  certificate refutes every one-prime tail `m₀² * p^(2a)` (`a ≥ 1`, `gcd(m₀, p) = 1`).
- `checkEllipticTailCert_onePrimeRange_sound`: a passing `.onePrimeRange` certificate
  refutes every one-prime tail with odd prime `p ∈ [lo, lo + 2 * 2^depth)`.
- `checkEllipticTailCert_onePrimeFull_sound`: a passing `.onePrimeFull` certificate
  closes the entire infinite one-prime tail `m₀² * p^(2a)` for all primes `p` and `a ≥ 1`.
- `checkEllipticTailCert_twoPrimeSubcritical_sound`: a passing `.twoPrimeSubcritical`
  certificate closes the entire two-prime tail `m₀² * p^(2a) * q^(2b)` for all `q ≥ qMin`.
- `one_prime_tail_closure_of_shards`: assembles sharded Layer 3 `checkOnePrimeTree`
  proofs covering `[3, hi)` (`D ≤ hi * (hi - 1)`) into full unconditional one-prime
  infinite-tail closure.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open NumberTheory.PrimalityCert
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.EllipticClosure

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

/-! ### Part 1: Prefix Soundness (`checkPrefixSigmaSq`) -/

theorem checkPrefixSigmaSq_sound {m0 D : ℕ} {m0Cert : FactorCert}
    (h : checkPrefixSigmaSq m0 D m0Cert = true) :
    0 < m0 ∧ sigma (m0 ^ 2) = D := by
  unfold checkPrefixSigmaSq at h
  rcases cond_false_true h with ⟨hm0_pos, h⟩
  rcases cond_false_true h with ⟨hm0n, h⟩
  rcases cond_false_true h with ⟨hm0fc, hD_eq⟩
  simp only [nat_blt_eq_decide, nat_beq_eq_beq, decide_eq_true_eq, beq_iff_eq] at hm0_pos hm0n hD_eq
  obtain ⟨hm0_prod, hm0_facs, hm0_pw⟩ := checkFactorCert_sound m0Cert hm0fc
  refine ⟨hm0_pos, ?_⟩
  rw [← hm0n, ← hm0_prod,
    sigma_sq_prodPrimePows m0Cert.factors (fun pe hmem => (hm0_facs pe hmem).1) hm0_pw]
  exact hD_eq

/-! ### Part 2: One-Prime Candidate and Binary-Tree Soundness -/

private lemma checkOnePrimeExps_sound (m0 D p target : ℕ) :
    ∀ (fuel k : ℕ),
      checkOnePrimeExps m0 D p target (p ^ (2 * k)) (p ^ k) fuel = true →
      ∀ a : ℕ, k ≤ a → p ^ (2 * a) ∣ target → ¬ (D ∣ 2 * (m0 * p ^ a) ^ 2 + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k h
    simp [checkOnePrimeExps] at h
  | succ fuel ih =>
    intro k h a hka hdvd hnorm
    unfold checkOnePrimeExps at h
    by_cases hmod : target % p ^ (2 * k) = 0
    · have hbeq : Nat.beq (Nat.mod target (p ^ (2 * k))) 0 = true := by
        simpa [nat_beq_eq_beq, nat_mod_eq] using hmod
      rw [hbeq] at h
      dsimp only [cond] at h
      rcases eq_or_lt_of_le hka with rfl | hlt
      · have hnorm_mod : (2 * (m0 * p ^ k) ^ 2 + 1) % D = 0 := Nat.mod_eq_zero_of_dvd hnorm
        have hval_eq :
            Nat.add (Nat.mul 2 (Nat.mul (Nat.mul m0 (p ^ k)) (Nat.mul m0 (p ^ k)))) 1 =
              2 * (m0 * p ^ k) ^ 2 + 1 := by
          simp only [nat_add_eq, nat_mul_eq]; ring
        have hbeq_val :
            Nat.beq (Nat.mod (Nat.add (Nat.mul 2
              (Nat.mul (Nat.mul m0 (p ^ k)) (Nat.mul m0 (p ^ k)))) 1) D) 0 = true := by
          rw [hval_eq]
          simpa [nat_beq_eq_beq, nat_mod_eq] using hnorm_mod
        rw [hbeq_val] at h
        simp at h
      · have hcond_step :
            checkOnePrimeExps m0 D p target
              (Nat.mul (p ^ (2 * k)) (Nat.mul p p)) (Nat.mul (p ^ k) p) fuel = true := by
          cases hb : Nat.beq (Nat.mod (Nat.add (Nat.mul 2
              (Nat.mul (Nat.mul m0 (p ^ k)) (Nat.mul m0 (p ^ k)))) 1) D) 0
          · rw [hb] at h; exact h
          · rw [hb] at h; simp at h
        have hp2_eq : Nat.mul (p ^ (2 * k)) (Nat.mul p p) = p ^ (2 * (k + 1)) := by
          simp only [nat_mul_eq]
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
        have hp1_eq : Nat.mul (p ^ k) p = p ^ (k + 1) := by
          simp only [nat_mul_eq, pow_succ]
        rw [hp2_eq, hp1_eq] at hcond_step
        exact ih (k + 1) hcond_step a (by omega) hdvd hnorm
    · have hpow_dvd : p ^ (2 * k) ∣ p ^ (2 * a) := Nat.pow_dvd_pow p (by omega)
      have hdiv_k : p ^ (2 * k) ∣ target := dvd_trans hpow_dvd hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdiv_k)

theorem checkOnePrimeCand_sound {m0 D p : ℕ}
    (h : checkOnePrimeCand m0 D p = true)
    {a : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime m0 p)
    (hdvd : p ^ (2 * a) ∣ D + p - 1)
    (hnorm : D ∣ 2 * (m0 * p ^ a) ^ 2 + 1) :
    False := by
  unfold checkOnePrimeCand at h
  dsimp only at h
  have hp2_dvd : p ^ 2 ∣ D + p - 1 :=
    dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 * a)) hdvd
  have hmod : (D + p - 1) % (p * p) = 0 := by
    rw [← pow_two]
    exact Nat.mod_eq_zero_of_dvd hp2_dvd
  have hbeq : Nat.beq (Nat.mod (Nat.sub (Nat.add D p) 1) (Nat.mul p p)) 0 = true := by
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_sub_eq, nat_add_eq, nat_mul_eq, beq_iff_eq]
    exact hmod
  rw [hbeq] at h
  dsimp only [cond] at h
  have hgcd_not_gt : Nat.blt 1 (Nat.gcd m0 p) = false := by
    simp only [nat_blt_eq_decide, decide_eq_false_iff_not, not_lt]
    rw [hcop.gcd_eq_one]
  rw [hgcd_not_gt] at h
  dsimp only [cond] at h
  have h1 : Nat.mul p p = p ^ (2 * 1) := by simp [pow_two]
  have h2 : p = p ^ 1 := (pow_one p).symm
  have h3 : Nat.sub (Nat.add D p) 1 = D + p - 1 := rfl
  rw [h1, h3] at h
  conv at h => arg 1; arg 6; rw [h2]
  exact checkOnePrimeExps_sound m0 D p (D + p - 1) 64 1 h a ha hdvd hnorm

theorem checkOnePrimeTree_sound {m0 D : ℕ} :
    ∀ (depth lo : ℕ),
      checkOnePrimeTree m0 D depth lo = true →
      ∀ p a : ℕ, lo ≤ p → p < lo + 2 * 2 ^ depth → p % 2 = lo % 2 →
        1 ≤ a → Nat.Coprime m0 p →
        p * (p - 1) < D →
        p ^ (2 * a) ∣ D + p - 1 →
        D ∣ 2 * (m0 * p ^ a) ^ 2 + 1 →
        False := by
  intro depth
  induction depth with
  | zero =>
    intro lo h p a hlo_le hp_lt hmod ha hcop hp_bound hdvd hnorm
    have hp_eq : p = lo := by omega
    subst hp_eq
    unfold checkOnePrimeTree at h
    have hble_false : Nat.ble D (Nat.mul p (Nat.sub p 1)) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_false_iff_not, not_le]
      exact hp_bound
    rw [hble_false] at h
    dsimp only [cond] at h
    exact checkOnePrimeCand_sound h ha hcop hdvd hnorm
  | succ depth ih =>
    intro lo h p a hlo_le hp_lt hmod ha hcop hp_bound hdvd hnorm
    unfold checkOnePrimeTree at h
    have hlo_bound : lo * (lo - 1) < D := by
      have hmul_le : lo * (lo - 1) ≤ p * (p - 1) :=
        Nat.mul_le_mul hlo_le (Nat.sub_le_sub_right hlo_le 1)
      omega
    have hble_false : Nat.ble D (Nat.mul lo (Nat.sub lo 1)) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_false_iff_not, not_le]
      exact hlo_bound
    rw [hble_false] at h
    dsimp only [cond] at h
    rcases cond_false_true h with ⟨hleft, hright⟩
    have hshift : Nat.shiftLeft 2 depth = 2 * 2 ^ depth := by
      change 2 <<< depth = 2 * 2 ^ depth
      rw [Nat.shiftLeft_eq]
    rw [hshift] at hright
    have hpow_succ : 2 * 2 ^ (depth + 1) = 2 * 2 ^ depth + 2 * 2 ^ depth := by
      rw [pow_succ]; ring
    by_cases hmid : p < lo + 2 * 2 ^ depth
    · exact ih lo hleft p a hlo_le hmid hmod ha hcop hp_bound hdvd hnorm
    · have hmod_right : p % 2 = (lo + 2 * 2 ^ depth) % 2 := by omega
      exact ih (lo + 2 * 2 ^ depth) hright p a (by omega) (by omega) hmod_right ha hcop
        hp_bound hdvd hnorm

/-! ### Part 3: Main `EllipticTailCert` Soundness Theorems -/

/-- Soundness of `.onePrimeOverflow`: if `2 * m₀² ≤ σ(m₀²)`, no one-prime tail
    `m₀² * p^(2a)` (`a ≥ 1`, `gcd(m₀, p) = 1`) can be quasiperfect. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_onePrimeOverflow_sound
    {m0 D : ℕ} {m0Cert : FactorCert}
    (h : checkEllipticTailCert (.onePrimeOverflow m0 D m0Cert) = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true h with ⟨hpfx, hov⟩
  obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hov
  intro p a hp ha hcop h_qpn
  have htail_gt1 : 1 < p ^ (2 * a) := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
  have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm0_pos) htail_gt1 rfl
    ((hcop.pow_left 2).pow_right (2 * a))
  have hsq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  rw [hsq] at hov
  omega

/-- Soundness of `.onePrimeRange`: refutes every one-prime tail `m₀² * p^(2a)` with
    odd prime `p ∈ [lo, lo + 2 * 2^depth)`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_onePrimeRange_sound
    {m0 D lo depth : ℕ} {m0Cert : FactorCert}
    (h : checkEllipticTailCert (.onePrimeRange m0 D m0Cert lo depth) = true) :
    ∀ p a : ℕ, p.Prime → lo ≤ p → p < lo + 2 * 2 ^ depth → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true h with ⟨hpfx, h⟩
  rcases cond_false_true h with ⟨hlo3, h⟩
  rcases cond_false_true h with ⟨hlo_odd, htree⟩
  obtain ⟨_, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_ble_eq_decide, nat_beq_eq_beq, nat_mod_eq, decide_eq_true_eq, beq_iff_eq] at hlo3 hlo_odd
  intro p a hp hlo_le hp_lt ha hcop h_qpn
  obtain ⟨_, hdvd_norm, _, hdvd_cof, hp_bound, _⟩ :=
    qpn_one_prime_tail_norm_split_cofactor hp ha hcop h_qpn
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  rw [hD_eq] at hdvd_norm hdvd_cof hp_bound
  exact checkOnePrimeTree_sound depth lo htree p a hlo_le hp_lt (by omega) ha hcop
    hp_bound hdvd_cof hdvd_norm

/-- Soundness of `.onePrimeFull`: closes the entire infinite one-prime tail `m₀² * p^(2a)`
    for all primes `p` and `a ≥ 1`, backed by `qpn_one_prime_tail_closure_of_finite_check`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_onePrimeFull_sound
    {m0 D depth : ℕ} {m0Cert : FactorCert}
    (h : checkEllipticTailCert (.onePrimeFull m0 D m0Cert depth) = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true h with ⟨hpfx, h⟩
  rcases cond_false_true h with ⟨hhi, htree⟩
  obtain ⟨_, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, nat_add_eq, decide_eq_true_eq] at hhi
  have hshift : Nat.shiftLeft 2 depth = 2 * 2 ^ depth := by
    change 2 <<< depth = 2 * 2 ^ depth
    rw [Nat.shiftLeft_eq]
  rw [hshift] at hhi
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound hdvd_cof hdvd_norm h_qpn
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
    have h2dvd : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) (m0 ^ 2)
    have hmod0 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod1 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp_ne2
    · exact hodd
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  rw [hD_eq] at hp_bound hdvd_cof hdvd_norm
  have hp_lt : p < 3 + 2 * 2 ^ depth := by
    by_contra hge
    push Not at hge
    have hmul_le : (3 + 2 * 2 ^ depth) * (3 + 2 * 2 ^ depth - 1) ≤ p * (p - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  exact checkOnePrimeTree_sound depth 3 htree p a hp_ge3 hp_lt (by omega) ha hcop
    hp_bound hdvd_cof hdvd_norm

/-- Soundness of `.twoPrimeSubcritical`: closes all two-prime tails
    `m₀² * p^(2a) * q^(2b)` with `q ≥ qMin`, backed by
    `qpn_two_prime_tail_subcritical_q_bound` / `qpn_two_prime_tail_subcritical_closure_ge`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimeSubcritical_sound
    {m0 D p qMin : ℕ} {m0Cert : FactorCert} {pCert : PrimalityCert}
    (h : checkEllipticTailCert (.twoPrimeSubcritical m0 D p m0Cert pCert qMin) = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → qMin ≤ q → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true h with ⟨hpfx, h⟩
  rcases cond_false_true h with ⟨hp_target, h⟩
  rcases cond_false_true h with ⟨hp_cert, h⟩
  rcases cond_false_true h with ⟨hcop_p, h⟩
  rcases cond_false_true h with ⟨hsub, hqmin⟩
  obtain ⟨_, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_beq_eq_beq, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq, nat_sub_eq,
    beq_iff_eq, decide_eq_true_eq] at hp_target hcop_p hsub hqmin
  have hp_prime : p.Prime := by
    rw [← hp_target]
    exact checkPrimalityCert_sound pCert hp_cert
  have hm0_sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  rw [hm0_sq] at hsub hqmin
  rw [← hD_eq] at hsub hqmin
  exact qpn_two_prime_tail_subcritical_closure_ge hp_prime hcop_p hsub hqmin

/-! ### Part 4: Sharded One-Prime Tail Assembly Helper -/

/-- Assemble a finite list of sharded `.onePrimeRange` certificates covering `[3, hi)`
    (with `σ(m₀²) ≤ hi * (hi - 1)`) into full unconditional one-prime tail closure,
    backed by `qpn_one_prime_tail_closure_of_finite_check`. -/
theorem one_prime_tail_closure_of_shards
    {m0 D hi : ℕ} {m0Cert : FactorCert}
    (hpfx : checkPrefixSigmaSq m0 D m0Cert = true)
    (hhi : D ≤ hi * (hi - 1))
    (hcover : ∀ p : ℕ, 3 ≤ p → p < hi → p % 2 = 1 →
      ∃ lo depth, lo ≤ p ∧ p < lo + 2 * 2 ^ depth ∧ lo % 2 = 1 ∧
        checkOnePrimeTree m0 D depth lo = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  obtain ⟨_, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound hdvd_cof hdvd_norm h_qpn
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
    have h2dvd : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) (m0 ^ 2)
    have hmod0 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod1 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp_ne2
    · exact hodd
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  rw [hD_eq] at hp_bound hdvd_cof hdvd_norm
  have hp_lt_hi : p < hi := by
    by_contra hge
    push Not at hge
    have hmul_le : hi * (hi - 1) ≤ p * (p - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  obtain ⟨lo, depth, hlo_le, hp_lt, hlo_odd, htree⟩ := hcover p hp_ge3 hp_lt_hi hp_odd
  exact checkOnePrimeTree_sound depth lo htree p a hlo_le hp_lt (by omega) ha hcop
    hp_bound hdvd_cof hdvd_norm

/-- Soundness of `EllipticTailCert.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkEllipticTailCert (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `EllipticTailCert.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkEllipticTailCert (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.Certificate.EllipticTailCert
