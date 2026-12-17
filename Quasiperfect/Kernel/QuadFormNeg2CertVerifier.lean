import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import NumberTheory.Attributes
import NumberTheory.PrimalityCertSoundness
import NumberTheory.QuadFormNeg2
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.QuadFormNeg2CertCore
import Quasiperfect.Obstruction
import Quasiperfect.QuadFormNeg2Bridge

/-!
# Soundness Verifier for `QuadFormNeg2Cert`

Proves pure-kernel soundness of `checkQuadFormNeg2Cert` against
`NumberTheory.QuadFormNeg2`, `Quasiperfect.Obstruction`, and
`Quasiperfect.QuadFormNeg2Bridge`:

- `checkQuadFormNeg2Cert_obstruction_sound`: a passing `.mod8Obstruction` certificate
  implies no quasiperfect number `n` has exact prefix square `m₀² ‖ n`.
- `checkQuadFormNeg2Cert_lower_bound_sound`: a passing `.crtLowerBound` certificate
  proves `residues.toFinset = quadFormNeg2MultiplierResidues m₀ (σ(m₀²))` via
  `card_quadFormNeg2MultiplierResidues_le_two_pow_omega` and `Finset.eq_of_subset_of_card_le`,
  discharging `qpn_lower_bound_of_exact_prefix_sq` without `O(D)` `Finset.range` evaluation.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2Cert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open NumberTheory.PrimalityCert
open NumberTheory.QuadFormNeg2
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.QuadFormNeg2Bridge

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

/-! ### Part 1: Soundness of `FactorCert` and `sigmaSqOfFactors` -/

private lemma checkStrictlyIncreasingFactorsFrom_sound (prev : ℕ) (fs : List (ℕ × ℕ))
    (h : checkStrictlyIncreasingFactorsFrom prev fs = true) :
    (∀ pe ∈ fs, prev < pe.1 ∧ 1 ≤ pe.2) ∧
    (fs.map Prod.fst).Pairwise (· < ·) := by
  induction fs generalizing prev with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    unfold checkStrictlyIncreasingFactorsFrom at h
    rcases cond_false_true h with ⟨hlt, h⟩
    rcases cond_false_true h with ⟨he, hrest⟩
    simp only [nat_blt_eq_decide, nat_ble_eq_decide, decide_eq_true_eq] at hlt he
    obtain ⟨hmem_rest, hpw_rest⟩ := ih q hrest
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hlt, he⟩
      · have ⟨h1, h2⟩ := hmem_rest x hx'
        exact ⟨lt_trans hlt h1, h2⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpw_rest⟩
      intro p hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      exact (hmem_rest x hx).1

private lemma checkStrictlyIncreasingFactors_sound (fs : List (ℕ × ℕ))
    (h : checkStrictlyIncreasingFactors fs = true) :
    (∀ pe ∈ fs, 1 ≤ pe.2) ∧ (fs.map Prod.fst).Pairwise (· < ·) := by
  cases fs with
  | nil => simp
  | cons pe rest =>
    rcases pe with ⟨q, e⟩
    unfold checkStrictlyIncreasingFactors at h
    rcases cond_false_true h with ⟨he, hrest⟩
    simp only [nat_ble_eq_decide, decide_eq_true_eq] at he
    obtain ⟨hmem_rest, hpw_rest⟩ := checkStrictlyIncreasingFactorsFrom_sound q rest hrest
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact (hmem_rest x hx').2
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpw_rest⟩
      intro p hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      exact (hmem_rest x hx).1

private lemma prodPrimePows_pos {fs : List (ℕ × ℕ)} (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    0 < prodPrimePows fs := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq]
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (ih fun x hx => hprime x (List.mem_cons_of_mem _ hx))

private lemma coprime_of_lt_primes {p : ℕ} {fs : List (ℕ × ℕ)}
    (hp : p.Prime)
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hlt : ∀ pe ∈ fs, p < pe.1) :
    Nat.Coprime p (prodPrimePows fs) := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq]
    have hq : q.Prime := hprime (q, e) (List.mem_cons_self ..)
    have hpq : p < q := hlt (q, e) (List.mem_cons_self ..)
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hpq)
    exact (hcop_pq.pow_right e).mul_right
      (ih (fun x hx => hprime x (List.mem_cons_of_mem _ hx))
          (fun x hx => hlt x (List.mem_cons_of_mem _ hx)))

private lemma sigma_sq_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    sigma (prodPrimePows fs ^ 2) = sigmaSqOfFactors fs := by
  induction fs with
  | nil =>
    simp [prodPrimePows, sigmaSqOfFactors, sigma]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx => hpw.1 x.1 (List.mem_map_of_mem hx)
    have hcop_p_rest : Nat.Coprime p (prodPrimePows rest) :=
      coprime_of_lt_primes hp hprime_rest hlt_rest
    have hcop_sq : Nat.Coprime ((p ^ e) ^ 2) (prodPrimePows rest ^ 2) :=
      ((hcop_p_rest.pow_left e).pow_left 2).pow_right 2
    unfold prodPrimePows sigmaSqOfFactors
    simp only [nat_mul_eq, nat_pow_eq]
    rw [mul_pow]
    have hsigma_mul : sigma ((p ^ e) ^ 2 * prodPrimePows rest ^ 2) =
        sigma ((p ^ e) ^ 2) * sigma (prodPrimePows rest ^ 2) := by
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop_sq
    rw [hsigma_mul, ← pow_mul, mul_comm e 2, ← sigmaPP_eq_sigma hp, ih hprime_rest hpw.2]

private lemma primeFactors_card_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hexp : ∀ pe ∈ fs, 1 ≤ pe.2)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    (prodPrimePows fs).primeFactors.card = fs.length := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have he : 1 ≤ e := hexp (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    have hexp_rest : ∀ x ∈ rest, 1 ≤ x.2 := fun x hx => hexp x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx => hpw.1 x.1 (List.mem_map_of_mem hx)
    have hrest_pos : 0 < prodPrimePows rest := prodPrimePows_pos hprime_rest
    have hcop_p_rest : Nat.Coprime p (prodPrimePows rest) :=
      coprime_of_lt_primes hp hprime_rest hlt_rest
    have hp_not_mem : p ∉ (prodPrimePows rest).primeFactors := by
      intro hmem
      have hdvd : p ∣ prodPrimePows rest := (Nat.mem_primeFactors.mp hmem).2.1
      have h1 : p ∣ 1 := by
        have hgcd : p ∣ Nat.gcd p (prodPrimePows rest) := Nat.dvd_gcd (dvd_refl p) hdvd
        rwa [hcop_p_rest.gcd_eq_one] at hgcd
      exact hp.not_dvd_one h1
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq, List.length_cons]
    rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hrest_pos.ne',
      Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union,
      Finset.card_insert_of_notMem hp_not_mem, ih hprime_rest hexp_rest hpw.2]

private lemma odd_prodPrimePows {fs : List (ℕ × ℕ)} (hodd : ∀ pe ∈ fs, 2 < pe.1)
    (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    Odd (prodPrimePows fs) := by
  induction fs with
  | nil =>
    exact ⟨0, by simp [prodPrimePows]⟩
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hp2 : 2 < p := hodd (p, e) (List.mem_cons_self ..)
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hpe_odd : Odd (p ^ e) := hp_odd.pow
    have hrest_odd : Odd (prodPrimePows rest) :=
      ih (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
         (fun x hx => hprime x (List.mem_cons_of_mem _ hx))
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq]
    exact hpe_odd.mul hrest_odd

/-- Soundness of `checkFactorCert`: extracts product equality, primality of all factors,
    positive exponents, and strict ordering of prime bases. -/
theorem checkFactorCert_sound (fc : FactorCert) (h : checkFactorCert fc = true) :
    prodPrimePows fc.factors = fc.n ∧
    (∀ pe ∈ fc.factors, pe.1.Prime ∧ 1 ≤ pe.2) ∧
    (fc.factors.map Prod.fst).Pairwise (· < ·) := by
  unfold checkFactorCert at h
  rcases cond_false_true h with ⟨hinc, h⟩
  rcases cond_false_true h with ⟨hprod, hcerts⟩
  simp only [nat_beq_eq_beq, beq_iff_eq] at hprod
  obtain ⟨hexp, hpw⟩ := checkStrictlyIncreasingFactors_sound fc.factors hinc
  have hprime := checkPrimeFactorCerts_sound fc.factors fc.primeCerts hcerts
  exact ⟨hprod, fun pe hmem => ⟨hprime pe hmem, hexp pe hmem⟩, hpw⟩

/-! ### Part 2: Soundness of Strictly Increasing Lists, Local Roots, and Multiplier Residues -/

private lemma checkStrictlyIncreasingNatFrom_sound (prev : ℕ) (rs : List ℕ)
    (h : checkStrictlyIncreasingNatFrom prev rs = true) :
    (∀ r ∈ rs, prev < r) ∧ rs.Pairwise (· < ·) := by
  induction rs generalizing prev with
  | nil => simp
  | cons r rest ih =>
    unfold checkStrictlyIncreasingNatFrom at h
    rcases cond_false_true h with ⟨hlt, hrest⟩
    simp only [nat_blt_eq_decide, decide_eq_true_eq] at hlt
    obtain ⟨hmem_rest, hpw_rest⟩ := ih r hrest
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact lt_trans hlt (hmem_rest x hx')
    · exact List.pairwise_cons.mpr ⟨hmem_rest, hpw_rest⟩

private lemma nodup_of_checkStrictlyIncreasingNat (rs : List ℕ)
    (h : checkStrictlyIncreasingNat rs = true) : rs.Nodup := by
  cases rs with
  | nil => simp
  | cons r rest =>
    unfold checkStrictlyIncreasingNat at h
    obtain ⟨hmem_rest, hpw_rest⟩ := checkStrictlyIncreasingNatFrom_sound r rest h
    have hpw : (r :: rest).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hmem_rest, hpw_rest⟩
    exact hpw.imp (fun {a b} hab => Nat.ne_of_lt hab)

private lemma checkLocalRoots_odd (fs : List (ℕ × ℕ)) (ss : List ℕ)
    (h : checkLocalRoots fs ss = true) :
    ∀ pe ∈ fs, 2 < pe.1 := by
  induction fs generalizing ss with
  | nil => intro _ hm; simp at hm
  | cons pe rest ih =>
    cases ss with
    | nil => simp [checkLocalRoots] at h
    | cons s ss' =>
      rcases pe with ⟨q, e⟩
      unfold checkLocalRoots at h
      dsimp only at h
      rcases cond_false_true h with ⟨hq2, h⟩
      rcases cond_false_true h with ⟨_, h⟩
      rcases cond_false_true h with ⟨_, hrest⟩
      simp only [nat_blt_eq_decide, decide_eq_true_eq] at hq2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hq2
      · exact ih ss' hrest x hx'

private lemma checkMultiplierResidues_sound (m0 D rMin : ℕ) (rs : List ℕ)
    (h : checkMultiplierResidues m0 D rMin rs = true) :
    ∀ r ∈ rs,
      r < D ∧
      D ∣ 2 * (m0 * r) ^ 2 + 1 ∧
      (Odd r → Nat.Coprime m0 r → rMin ≤ r) := by
  induction rs with
  | nil => intro _ hm; simp at hm
  | cons r rest ih =>
    unfold checkMultiplierResidues at h
    dsimp only at h
    rcases cond_false_true h with ⟨hrlt, h⟩
    rcases cond_false_true h with ⟨hdvd, h⟩
    rcases cond_false_true h with ⟨hvalid, hrest⟩
    simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_mul_eq,
      decide_eq_true_eq, beq_iff_eq] at hrlt hdvd
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨hrlt, ?_, ?_⟩
      · have hsq : 2 * (m0 * x) ^ 2 + 1 = 2 * (m0 * x * (m0 * x)) + 1 := by ring
        rw [hsq]
        exact Nat.dvd_of_mod_eq_zero hdvd
      · intro hodd hcop
        have hmod2 : x % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
        have hgcd1 : Nat.gcd m0 x = 1 := hcop.gcd_eq_one
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_ble_eq_decide,
          beq_iff_eq, decide_eq_true_eq, hmod2, hgcd1, ↓reduceIte] at hvalid
        exact hvalid
    · exact ih hrest x hx'

private lemma coprime_of_mod_mul_eq_one {m0 m0Inv D : ℕ}
    (h : cond (Nat.beq D 1) true (Nat.beq (Nat.mod (Nat.mul m0 m0Inv) D) 1) = true) :
    Nat.Coprime m0 D := by
  rw [cond_eq_ite, nat_beq_eq_beq] at h
  split at h
  · rename_i hD1
    simp only [beq_iff_eq] at hD1
    subst hD1
    exact Nat.coprime_one_right m0
  · simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, beq_iff_eq] at h
    refine Nat.coprime_of_dvd' ?_
    intro k _ hkm0 hkD
    have hdiv : m0 * m0Inv = D * (m0 * m0Inv / D) + 1 := by
      have := Nat.div_add_mod (m0 * m0Inv) D
      omega
    have hk_lhs : k ∣ m0 * m0Inv := dvd_mul_of_dvd_left hkm0 m0Inv
    have hk_term : k ∣ D * (m0 * m0Inv / D) := dvd_mul_of_dvd_left hkD _
    have hk_1 : k ∣ m0 * m0Inv - D * (m0 * m0Inv / D) := Nat.dvd_sub hk_lhs hk_term
    have hsub : m0 * m0Inv - D * (m0 * m0Inv / D) = 1 := by omega
    rwa [hsub] at hk_1

/-! ### Part 3: Main Soundness Theorems -/

/-- Pure-kernel soundness of the mod-8 obstruction branch of `checkQuadFormNeg2Cert`:
    a passing `.mod8Obstruction` certificate proves that no quasiperfect number `n` has
    exact prefix square `m₀² ‖ n`. -/
@[ualbf_core_theorem]
theorem checkQuadFormNeg2Cert_obstruction_sound
    {m0 D q : ℕ} {m0Cert : FactorCert} {qCert : PrimeCert}
    (hcheck : checkQuadFormNeg2Cert (.mod8Obstruction m0 D m0Cert q qCert) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) → False := by
  unfold checkQuadFormNeg2Cert at hcheck
  rcases cond_false_true hcheck with ⟨hm0n, hcheck⟩
  rcases cond_false_true hcheck with ⟨hm0fc, hcheck⟩
  rcases cond_false_true hcheck with ⟨hD_eq, hcheck⟩
  rcases cond_false_true hcheck with ⟨hq_target, hcheck⟩
  rcases cond_false_true hcheck with ⟨hq_cert, hcheck⟩
  rcases cond_false_true hcheck with ⟨hq_gt2, hcheck⟩
  rcases cond_false_true hcheck with ⟨hq_dvd, hmod8⟩
  simp only [nat_beq_eq_beq, nat_blt_eq_decide, nat_mod_eq, beq_iff_eq,
    decide_eq_true_eq] at hm0n hD_eq hq_target hq_gt2 hq_dvd
  obtain ⟨hm0_prod, hm0_facs, hm0_pw⟩ := checkFactorCert_sound m0Cert hm0fc
  have hD_sigma : sigma (m0 ^ 2) = D := by
    rw [← hm0n, ← hm0_prod, sigma_sq_prodPrimePows m0Cert.factors (fun pe h => (hm0_facs pe h).1) hm0_pw]
    exact hD_eq
  have hq_prime : q.Prime := by
    rw [← hq_target]
    exact checkPrimalityCert_sound qCert hq_cert
  have hq_odd : q ≠ 2 := by omega
  have hq_mod8 : q % 8 = 5 ∨ q % 8 = 7 := by
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hmod8
    split at hmod8
    · left; assumption
    · right; exact beq_iff_eq.mp hmod8
  intro n h_qpn h_dvd h_cop
  obtain ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have hm0_pos : 0 < m0 := by
    rw [← hm0n, ← hm0_prod]
    exact prodPrimePows_pos (fun pe h => (hm0_facs pe h).1)
  have hm0_dvd_m : m0 ∣ m := by
    rw [hm_sq] at h_dvd
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h_dvd
  obtain ⟨m1, hm1⟩ := hm0_dvd_m
  have hn_eq : n = m0 ^ 2 * m1 ^ 2 := by
    rw [hm_sq, hm1, mul_pow]
  have hdiv_eq : n / m0 ^ 2 = m1 ^ 2 := by
    rw [hn_eq, Nat.mul_div_cancel_left _ (Nat.pow_pos hm0_pos)]
  have hcop_m1 : Nat.Coprime m0 m1 := by
    rw [hdiv_eq] at h_cop
    exact h_cop.coprime_dvd_right (dvd_pow_self m1 (by decide : 2 ≠ 0))
  have hcop_sq : Nat.Coprime (m0 ^ 2) (m1 ^ 2) := (hcop_m1.pow_left 2).pow_right 2
  have hsigma_mul : sigma n = sigma (m0 ^ 2) * sigma (m1 ^ 2) := by
    rw [hn_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop_sq
  have hq_dvd_sigma_n : q ∣ sigma n := by
    rw [hsigma_mul, hD_sigma]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq_dvd) _
  have hgood := legendre_cattaneo_obstruction h_qpn hq_prime hq_odd hq_dvd_sigma_n
  omega

/-- Pure-kernel soundness of the CRT residue-enumeration branch of `checkQuadFormNeg2Cert`:
    a passing `.crtLowerBound` certificate discharges `qpn_lower_bound_of_exact_prefix_sq`
    in `O(ω(D) + 2^ω(D))` kernel steps without `O(D)` `Finset.range` evaluation. -/
@[ualbf_core_theorem]
theorem checkQuadFormNeg2Cert_lower_bound_sound
    {m0 D rMin m0Inv : ℕ} {m0Cert dCert : FactorCert} {localRoots residues : List ℕ}
    (hcheck : checkQuadFormNeg2Cert
      (.crtLowerBound m0 D rMin m0Cert dCert localRoots m0Inv residues) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) →
      m0 ^ 2 * rMin ^ 2 ≤ n := by
  unfold checkQuadFormNeg2Cert at hcheck
  rcases cond_false_true hcheck with ⟨hm0n, hcheck⟩
  rcases cond_false_true hcheck with ⟨hm0fc, hcheck⟩
  rcases cond_false_true hcheck with ⟨hD_eq, hcheck⟩
  rcases cond_false_true hcheck with ⟨hDn, hcheck⟩
  rcases cond_false_true hcheck with ⟨hDfc, hcheck⟩
  rcases cond_false_true hcheck with ⟨hlocal, hcheck⟩
  rcases cond_false_true hcheck with ⟨hinv, hcheck⟩
  rcases cond_false_true hcheck with ⟨hrMin_le, hcheck⟩
  rcases cond_false_true hcheck with ⟨hlen, hcheck⟩
  rcases cond_false_true hcheck with ⟨hinc, hres⟩
  simp only [nat_beq_eq_beq, nat_ble_eq_decide, nat_pow_eq, beq_iff_eq,
    decide_eq_true_eq] at hm0n hD_eq hDn hrMin_le hlen
  obtain ⟨hm0_prod, hm0_facs, hm0_pw⟩ := checkFactorCert_sound m0Cert hm0fc
  obtain ⟨hD_prod, hD_facs, hD_pw⟩ := checkFactorCert_sound dCert hDfc
  have hD_sigma : sigma (m0 ^ 2) = D := by
    rw [← hm0n, ← hm0_prod, sigma_sq_prodPrimePows m0Cert.factors (fun pe h => (hm0_facs pe h).1) hm0_pw]
    exact hD_eq
  have hD_odd_facs : ∀ pe ∈ dCert.factors, 2 < pe.1 :=
    checkLocalRoots_odd dCert.factors localRoots hlocal
  have hD_odd : Odd D := by
    rw [← hDn, ← hD_prod]
    exact odd_prodPrimePows hD_odd_facs (fun pe h => (hD_facs pe h).1)
  have hcop_m0_D : Nat.Coprime m0 D := coprime_of_mod_mul_eq_one hinv
  have homega : D.primeFactors.card = dCert.factors.length := by
    rw [← hDn, ← hD_prod]
    exact primeFactors_card_prodPrimePows dCert.factors
      (fun pe h => (hD_facs pe h).1) (fun pe h => (hD_facs pe h).2) hD_pw
  have hres_props := checkMultiplierResidues_sound m0 D rMin residues hres
  have hsub : residues.toFinset ⊆ quadFormNeg2MultiplierResidues m0 D := by
    intro r hr
    have hmem : r ∈ residues := List.mem_toFinset.mp hr
    obtain ⟨hrlt, hdvd, _⟩ := hres_props r hmem
    rw [quadFormNeg2MultiplierResidues, Finset.mem_filter, Finset.mem_range]
    exact ⟨hrlt, hdvd⟩
  have hnodup : residues.Nodup := nodup_of_checkStrictlyIncreasingNat residues hinc
  have hcard_res : residues.toFinset.card = 2 ^ dCert.factors.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hcard_bound : (quadFormNeg2MultiplierResidues m0 D).card ≤ residues.toFinset.card := by
    rw [hcard_res, ← homega]
    exact card_quadFormNeg2MultiplierResidues_le_two_pow_omega hD_odd hcop_m0_D
  have hset_eq : residues.toFinset = quadFormNeg2MultiplierResidues m0 D :=
    Finset.eq_of_subset_of_card_le hsub hcard_bound
  have hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m0 (sigma (m0 ^ 2)),
      Odd r → Nat.Coprime m0 r → rMin ≤ r := by
    intro r hr hodd hcop
    rw [hD_sigma, ← hset_eq, List.mem_toFinset] at hr
    exact (hres_props r hr).2.2 hodd hcop
  intro n h_qpn h_dvd h_cop
  exact qpn_lower_bound_of_exact_prefix_sq h_qpn h_dvd h_cop (hD_sigma ▸ hrMin_le) hmin

end UALBF.Certificate.QuadFormNeg2Cert
