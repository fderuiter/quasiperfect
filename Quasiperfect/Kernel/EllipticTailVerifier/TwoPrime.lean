import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.EllipticClosure
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.EllipticTailVerifier.TwoPrimeHelpers

/-!
# Soundness Verifier for Full Two-Prime `EllipticTailCert` Branches

Proves pure-kernel soundness for all two-prime constructors of `EllipticTailCert`:
- `checkEllipticTailCert_twoPrimeSupercritical_sound`
- `checkEllipticTailCert_twoPrimePair_sound`
- `checkEllipticTailCert_twoPrimeQRange_sound`
- `checkEllipticTailCert_twoPrimePRange_sound`
- `checkEllipticTailCert_twoPrimeFull_sound`

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open NumberTheory.PrimalityCert
open UALBF.QPN.BasicProperties
open UALBF.QPN.EllipticClosure
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Binary-Tree `q` and `p` Sweep Soundness -/

theorem checkTwoPrimeQTree_sound {m0 D p rhs gap : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (hp : p.Prime) (hcop_p : Nat.Coprime m0 p)
    (hrhs : rhs = 2 * m0 ^ 2 * (p - 1))
    (hsub : D * p < rhs) (hgap : gap = rhs - D * p) :
    ∀ (depth qLo : ℕ),
      qLo + 2 * 2 ^ depth < 1052676 →
      checkTwoPrimeQTree m0 D p rhs gap depth qLo = true →
      ∀ a q b : ℕ, 1 ≤ a → q.Prime → p ≠ q → qLo ≤ q → q < qLo + 2 * 2 ^ depth →
        q % 2 = qLo % 2 → 1 ≤ b → Nat.Coprime m0 q →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro depth
  induction depth with
  | zero =>
    intro qLo hltT h a q b ha hq hpq hlo hhi hmod hb hcop_q h_qpn
    have hq_eq : q = qLo := by omega
    subst hq_eq
    unfold checkTwoPrimeQTree at h
    have hq_bound : gap * q < rhs := by
      have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD, ← hrhs]; exact hsub
      have hraw := qpn_two_prime_tail_subcritical_q_bound hp hq hpq hcop_p hcop_q hsub' h_qpn
      rw [hgap, hrhs]; rw [hD] at hraw; exact hraw
    have hble_f : Nat.ble rhs (Nat.mul gap q) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le]; exact hq_bound
    have hgcd_f : Nat.blt 1 (Nat.gcd m0 q) = false := by
      rw [hcop_q.gcd_eq_one]; decide
    have hprime_t : NumberTheory.ReflectivePrimitives.isPrimeSmall q = true :=
      isPrimeSmall_complete_of_lt hq (by omega)
    rw [hble_f, hgcd_f, hprime_t] at h
    dsimp only [cond] at h
    exact checkTwoPrimePair_sound hm0_pos hD hp hq hpq hcop_p hcop_q h a b ha hb h_qpn
  | succ depth ih =>
    intro qLo hltT h a q b ha hq hpq hlo hhi hmod hb hcop_q h_qpn
    unfold checkTwoPrimeQTree at h
    have hq_bound : gap * q < rhs := by
      have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD, ← hrhs]; exact hsub
      have hraw := qpn_two_prime_tail_subcritical_q_bound hp hq hpq hcop_p hcop_q hsub' h_qpn
      rw [hgap, hrhs]; rw [hD] at hraw; exact hraw
    have hlo_bound : gap * qLo < rhs := by
      have : gap * qLo ≤ gap * q := Nat.mul_le_mul_left gap hlo
      omega
    have hble_f : Nat.ble rhs (Nat.mul gap qLo) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le]; exact hlo_bound
    rw [hble_f] at h
    dsimp only [cond] at h
    rcases cond_false_true_tp h with ⟨hleft, hright⟩
    have hshift : Nat.shiftLeft 2 depth = 2 * 2 ^ depth := by
      change 2 <<< depth = 2 * 2 ^ depth; rw [Nat.shiftLeft_eq]
    rw [hshift] at hright
    have hpow_s : 2 * 2 ^ (depth + 1) = 2 * 2 ^ depth + 2 * 2 ^ depth := by rw [pow_succ]; ring
    by_cases hmid : q < qLo + 2 * 2 ^ depth
    · exact ih qLo (by omega) hleft a q b ha hq hpq hlo hmid hmod hb hcop_q h_qpn
    · exact ih (qLo + 2 * 2 ^ depth) (by omega) hright a q b ha hq hpq (by omega) (by omega)
        (by omega) hb hcop_q h_qpn

private lemma odd_prime_ge3_of_two_prime_qpn {m0 p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h_qpn : IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ 3 ≤ p ∧ 3 ≤ q := by
  obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
  have hmod1 : (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) % 2 = 1 := Nat.odd_iff.mp hodd
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2
    have h2dvd : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) * q ^ (2 * b) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _) _
    have := Nat.mod_eq_zero_of_dvd h2dvd; omega
  have hq_ne2 : q ≠ 2 := by
    intro hq2; subst hq2
    have h2dvd : 2 ∣ m0 ^ 2 * p ^ (2 * a) * 2 ^ (2 * b) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    have := Nat.mod_eq_zero_of_dvd h2dvd; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_ne2
  have := hp.two_le; have := hq.two_le
  exact ⟨hp_odd, hq_odd, by omega, by omega⟩

theorem checkTwoPrimePCand_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D qDepth p : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hcop_p : Nat.Coprime m0 p)
    (hltT : p + 2 + 2 * 2 ^ qDepth < 1052676)
    (h : checkTwoPrimePCand m0 D (2 * (m0 * m0)) qDepth p = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → p < q → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hpq hb hcop_q h_qpn
  unfold checkTwoPrimePCand at h
  have hgcd_f : Nat.blt 1 (Nat.gcd m0 p) = false := by
    rw [hcop_p.gcd_eq_one]; decide
  have hp_t : NumberTheory.ReflectivePrimitives.isPrimeSmall p = true :=
    isPrimeSmall_complete_of_lt hp (by omega)
  rw [hgcd_f, hp_t] at h
  dsimp only [cond] at h
  have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  by_cases hsup : 2 * (m0 * m0) * (p - 1) ≤ D * p
  · have hble_t : Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p) = true := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_true_eq]; exact hsup
    rw [hble_t] at h; dsimp only [cond] at h
    exact checkSuperCriticalFloor_sound h_floor hD hp hcop_p h a q b ha hq (Nat.ne_of_gt hpq) hb hcop_q h_qpn
  · have hble_f : Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_false_iff_not, not_le]
      exact Nat.lt_of_not_ge hsup
    rw [hble_f] at h; dsimp only [cond] at h
    rcases cond_false_true_tp h with ⟨hqhi, hqtree⟩
    simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, nat_add_eq, decide_eq_true_eq] at hqhi
    have hshift : Nat.shiftLeft 2 qDepth = 2 * 2 ^ qDepth := by
      change 2 <<< qDepth = 2 * 2 ^ qDepth; rw [Nat.shiftLeft_eq]
    rw [hshift] at hqhi
    have hsub : D * p < 2 * (m0 * m0) * (p - 1) := Nat.lt_of_not_ge hsup
    have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD, ← hm0sq]; exact hsub
    have hqhi' : 2 * m0 ^ 2 * (p - 1) ≤
        (2 * m0 ^ 2 * (p - 1) - sigma (m0 ^ 2) * p) * (p + 2 + 2 * 2 ^ qDepth) := by
      rw [hD, ← hm0sq]; exact hqhi
    have ⟨_, hq_odd, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
    by_cases hq_lt : q < p + 2 + 2 * 2 ^ qDepth
    · exact checkTwoPrimeQTree_sound hm0_pos hD hp hcop_p (by rw [hm0sq]) hsub rfl qDepth (p + 2)
        hltT hqtree a q b ha hq (Nat.ne_of_lt hpq) (by omega) hq_lt (by omega) hb hcop_q h_qpn
    · exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub' hqhi' a q b ha hq
        (Nat.ne_of_gt hpq) (Nat.le_of_not_lt hq_lt) hb hcop_q h_qpn

theorem checkTwoPrimePTree_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D qDepth : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D) :
    ∀ (pDepth pLo : ℕ),
      pLo + 2 * 2 ^ pDepth + 2 + 2 * 2 ^ qDepth < 1052676 →
      checkTwoPrimePTree m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0)) qDepth
        pDepth pLo = true →
      ∀ p a q b : ℕ, p.Prime → q.Prime → p < q → pLo ≤ p → p < pLo + 2 * 2 ^ pDepth →
        p % 2 = pLo % 2 → 1 ≤ a → 1 ≤ b → Nat.Coprime m0 p → Nat.Coprime m0 q →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro pDepth
  induction pDepth with
  | zero =>
    intro pLo hltT h p a q b hp hq hpq hlo hhi hmod ha hb hcop_p hcop_q h_qpn
    have hp_eq : p = pLo := by omega
    subst hp_eq
    unfold checkTwoPrimePTree at h
    have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
    have hp_bound : (2 * (m0 * m0) - D) * p < 4 * (m0 * m0) := by
      obtain ⟨_, _, _, _, _, _, hpb⟩ :=
        qpn_two_prime_tail_norm_split_reduction hp hq (Nat.ne_of_lt hpq) (Nat.le_of_lt hpq)
          ha hb hcop_p hcop_q h_qpn
      rw [hm0sq, ← hD]; exact hpb
    have hble_f : Nat.ble (4 * (m0 * m0)) (Nat.mul (2 * (m0 * m0) - D) p) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le]; exact hp_bound
    rw [hble_f] at h; dsimp only [cond] at h
    have ⟨hp_odd, _, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
    exact checkTwoPrimePCand_sound h_floor hm0_pos hD hp hp_odd hcop_p (by omega) h a q b ha hq hpq hb hcop_q h_qpn
  | succ pDepth ih =>
    intro pLo hltT h p a q b hp hq hpq hlo hhi hmod ha hb hcop_p hcop_q h_qpn
    unfold checkTwoPrimePTree at h
    have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
    have hp_bound : (2 * (m0 * m0) - D) * p < 4 * (m0 * m0) := by
      obtain ⟨_, _, _, _, _, _, hpb⟩ :=
        qpn_two_prime_tail_norm_split_reduction hp hq (Nat.ne_of_lt hpq) (Nat.le_of_lt hpq)
          ha hb hcop_p hcop_q h_qpn
      rw [hm0sq, ← hD]; exact hpb
    have hlo_bound : (2 * (m0 * m0) - D) * pLo < 4 * (m0 * m0) := by
      have : (2 * (m0 * m0) - D) * pLo ≤ (2 * (m0 * m0) - D) * p := Nat.mul_le_mul_left _ hlo
      omega
    have hble_f : Nat.ble (4 * (m0 * m0)) (Nat.mul (2 * (m0 * m0) - D) pLo) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le]; exact hlo_bound
    rw [hble_f] at h; dsimp only [cond] at h
    rcases cond_false_true_tp h with ⟨hleft, hright⟩
    have hshift : Nat.shiftLeft 2 pDepth = 2 * 2 ^ pDepth := by
      change 2 <<< pDepth = 2 * 2 ^ pDepth; rw [Nat.shiftLeft_eq]
    rw [hshift] at hright
    have hpow_s : 2 * 2 ^ (pDepth + 1) = 2 * 2 ^ pDepth + 2 * 2 ^ pDepth := by rw [pow_succ]; ring
    by_cases hmid : p < pLo + 2 * 2 ^ pDepth
    · exact ih pLo (by omega) hleft p a q b hp hq hpq hlo hmid hmod ha hb hcop_p hcop_q h_qpn
    · exact ih (pLo + 2 * 2 ^ pDepth) (by omega) hright p a q b hp hq hpq (by omega) (by omega)
        (by omega) ha hb hcop_p hcop_q h_qpn

/-! ### Part 2: Main Two-Prime `EllipticTailCert` Soundness Theorems -/

/-- Soundness of `.twoPrimeSupercritical`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimeSupercritical_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D p : ℕ} {m0Cert : FactorCert} {pCert : PrimalityCert}
    (h : checkEllipticTailCert (.twoPrimeSupercritical m0 D p m0Cert pCert) = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true_tp h with ⟨hpfx, h⟩
  rcases cond_false_true_tp h with ⟨hpt, h⟩
  rcases cond_false_true_tp h with ⟨hpc, h⟩
  rcases cond_false_true_tp h with ⟨hcop, hsup⟩
  obtain ⟨_, hD⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_beq_eq_beq, beq_iff_eq] at hpt hcop
  have hp : p.Prime := by rw [← hpt]; exact checkPrimalityCert_sound pCert hpc
  exact checkSuperCriticalFloor_sound h_floor hD hp hcop hsup

/-- Soundness of `.twoPrimePair`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimePair_sound
    {m0 D p q : ℕ} {m0Cert : FactorCert} {pCert qCert : PrimalityCert}
    (h : checkEllipticTailCert (.twoPrimePair m0 D p q m0Cert pCert qCert) = true) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  rcases cond_false_true_tp h with ⟨hpfx, h⟩
  rcases cond_false_true_tp h with ⟨hpt, h⟩
  rcases cond_false_true_tp h with ⟨hpc, h⟩
  rcases cond_false_true_tp h with ⟨hqt, h⟩
  rcases cond_false_true_tp h with ⟨hqc, h⟩
  rcases cond_false_true_tp h with ⟨hne, h⟩
  rcases cond_false_true_tp h with ⟨hcop_p, h⟩
  rcases cond_false_true_tp h with ⟨hcop_q, hpair⟩
  obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_beq_eq_beq, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hpt hqt hne hcop_p hcop_q
  have hp : p.Prime := by rw [← hpt]; exact checkPrimalityCert_sound pCert hpc
  have hq : q.Prime := by rw [← hqt]; exact checkPrimalityCert_sound qCert hqc
  exact checkTwoPrimePair_sound hm0_pos hD hp hq hne hcop_p hcop_q hpair

/-- Soundness of `.twoPrimeQRange`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimeQRange_sound
    {m0 D p qLo qDepth : ℕ} {m0Cert : FactorCert} {pCert : PrimalityCert}
    (h : checkEllipticTailCert (.twoPrimeQRange m0 D p m0Cert pCert qLo qDepth) = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → qLo ≤ q → q < qLo + 2 * 2 ^ qDepth → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  dsimp only at h
  rcases cond_false_true_tp h with ⟨hpfx, h⟩
  rcases cond_false_true_tp h with ⟨hpt, h⟩
  rcases cond_false_true_tp h with ⟨hpc, h⟩
  rcases cond_false_true_tp h with ⟨hcop_p, h⟩
  rcases cond_false_true_tp h with ⟨hsub, h⟩
  rcases cond_false_true_tp h with ⟨hplo, h⟩
  rcases cond_false_true_tp h with ⟨hodd, h⟩
  rcases cond_false_true_tp h with ⟨hltT, htree⟩
  obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq, nat_sub_eq, nat_mod_eq, nat_add_eq,
    beq_iff_eq, decide_eq_true_eq] at hpt hcop_p hsub hplo hodd hltT
  have hshift : Nat.shiftLeft 2 qDepth = 2 * 2 ^ qDepth := by
    change 2 <<< qDepth = 2 * 2 ^ qDepth; rw [Nat.shiftLeft_eq]
  rw [hshift] at hltT
  have hp : p.Prime := by rw [← hpt]; exact checkPrimalityCert_sound pCert hpc
  have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  intro a q b ha hq hlo hhi hb hcop_q h_qpn
  have ⟨_, hq_odd, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
  exact checkTwoPrimeQTree_sound hm0_pos hD hp hcop_p (by rw [hm0sq]) hsub rfl qDepth qLo
    hltT htree a q b ha hq (by omega) hlo hhi (by omega) hb hcop_q h_qpn

/-- Soundness of `.twoPrimePRange`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimePRange_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D pLo pDepth qDepth : ℕ} {m0Cert : FactorCert}
    (h : checkEllipticTailCert (.twoPrimePRange m0 D m0Cert pLo pDepth qDepth) = true) :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p < q → pLo ≤ p → p < pLo + 2 * 2 ^ pDepth →
      1 ≤ a → 1 ≤ b → Nat.Coprime m0 p → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  dsimp only at h
  rcases cond_false_true_tp h with ⟨hpfx, h⟩
  rcases cond_false_true_tp h with ⟨hDlt, h⟩
  rcases cond_false_true_tp h with ⟨hlo3, h⟩
  rcases cond_false_true_tp h with ⟨hodd, h⟩
  rcases cond_false_true_tp h with ⟨hltT, htree⟩
  obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq,
    nat_mod_eq, nat_add_eq, decide_eq_true_eq, beq_iff_eq] at hDlt hlo3 hodd hltT
  have hshiftP : Nat.shiftLeft 2 pDepth = 2 * 2 ^ pDepth := by
    change 2 <<< pDepth = 2 * 2 ^ pDepth; rw [Nat.shiftLeft_eq]
  have hshiftQ : Nat.shiftLeft 2 qDepth = 2 * 2 ^ qDepth := by
    change 2 <<< qDepth = 2 * 2 ^ qDepth; rw [Nat.shiftLeft_eq]
  rw [hshiftP, hshiftQ] at hltT
  intro p a q b hp hq hpq hlo hhi ha hb hcop_p hcop_q h_qpn
  have ⟨hp_odd, _, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
  exact checkTwoPrimePTree_sound h_floor hm0_pos hD pDepth pLo hltT htree
    p a q b hp hq hpq hlo hhi (by omega) ha hb hcop_p hcop_q h_qpn

/-- Soundness of `.twoPrimeFull`: unconditional full two-prime infinite-tail closure for all
    distinct primes `p ≠ q` coprime to `m₀` and all `a, b ≥ 1`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailCert_twoPrimeFull_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {m0 D pDepth qDepth : ℕ} {m0Cert : FactorCert}
    (h : checkEllipticTailCert (.twoPrimeFull m0 D m0Cert pDepth qDepth) = true) :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime m0 p → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  unfold checkEllipticTailCert at h
  dsimp only at h
  rcases cond_false_true_tp h with ⟨hpfx, h⟩
  rcases cond_false_true_tp h with ⟨hDlt, h⟩
  rcases cond_false_true_tp h with ⟨hphi, h⟩
  rcases cond_false_true_tp h with ⟨hltT, htree⟩
  obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx
  simp only [nat_ble_eq_decide, nat_blt_eq_decide, nat_mul_eq, nat_sub_eq, nat_add_eq,
    decide_eq_true_eq] at hDlt hphi hltT
  have hshiftP : Nat.shiftLeft 2 pDepth = 2 * 2 ^ pDepth := by
    change 2 <<< pDepth = 2 * 2 ^ pDepth; rw [Nat.shiftLeft_eq]
  have hshiftQ : Nat.shiftLeft 2 qDepth = 2 * 2 ^ qDepth := by
    change 2 <<< qDepth = 2 * 2 ^ qDepth; rw [Nat.shiftLeft_eq]
  rw [hshiftP] at hphi hltT
  rw [hshiftQ] at hltT
  have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  have hordered : ∀ p a q b : ℕ, p.Prime → q.Prime → p < q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime m0 p → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
    intro p a q b hp hq hpq ha hb hcop_p hcop_q h_qpn
    have ⟨hp_odd, _, hp3, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
    obtain ⟨_, _, _, _, _, _, hpb⟩ :=
      qpn_two_prime_tail_norm_split_reduction hp hq (Nat.ne_of_lt hpq) (Nat.le_of_lt hpq)
        ha hb hcop_p hcop_q h_qpn
    rw [hD, ← hm0sq] at hpb
    have hp_lt : p < 3 + 2 * 2 ^ pDepth := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul_left (2 * (m0 * m0) - D) hge; omega
    exact checkTwoPrimePTree_sound h_floor hm0_pos hD pDepth 3 hltT htree
      p a q b hp hq hpq hp3 hp_lt (by omega) ha hb hcop_p hcop_q h_qpn
  intro p a q b hp hq hpq ha hb hcop_p hcop_q h_qpn
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hordered p a q b hp hq hlt ha hb hcop_p hcop_q h_qpn
  · have hswap : m0 ^ 2 * q ^ (2 * b) * p ^ (2 * a) = m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      ring
    exact hordered q b p a hq hp hgt hb ha hcop_q hcop_p (hswap.symm ▸ h_qpn)

end UALBF.Certificate.EllipticTailCert
