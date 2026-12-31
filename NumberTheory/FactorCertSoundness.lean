import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import NumberTheory.Basic
import NumberTheory.PrimalityCert
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
/-!
# Layer 1 Soundness for `FactorCert`, Multiplicative Evaluators, and Mathlib Bridges

Pure Layer 1 soundness proofs for the zero-Mathlib `FactorCert`,
`checkStrictlyIncreasingFactors`, `checkFactorCert`, `sigmaPowOfFactors`, `sigmaOfFactors`,
`sigmaSqOfFactors`, `totientOfFactors`, and `tauOfFactors` evaluators defined in
`NumberTheory.PrimalityCert`, together with exact bridges to Mathlib's `Nat.primeFactors`
and `Nat.factorization`.

Zero `IsQuasiperfect` hypotheses, zero `sorry`, zero `admit`, zero `native_decide`,
and zero custom axioms.
-/

namespace NumberTheory.PrimalityCert

open NumberTheory
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

lemma checkStrictlyIncreasingFactorsFrom_sound (prev : ℕ) (fs : List (ℕ × ℕ))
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

lemma checkStrictlyIncreasingFactors_sound (fs : List (ℕ × ℕ))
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

lemma prodPrimePows_pos {fs : List (ℕ × ℕ)} (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    0 < prodPrimePows fs := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq]
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (ih fun x hx => hprime x (List.mem_cons_of_mem _ hx))

lemma coprime_of_lt_primes {p : ℕ} {fs : List (ℕ × ℕ)}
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

lemma sigma_pow_prodPrimePows (k : ℕ) (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    sigma (prodPrimePows fs ^ k) = sigmaPowOfFactors k fs := by
  induction fs with
  | nil =>
    simp [prodPrimePows, sigmaPowOfFactors, sigma]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx => hpw.1 x.1 (List.mem_map_of_mem hx)
    have hcop_p_rest : Nat.Coprime p (prodPrimePows rest) :=
      coprime_of_lt_primes hp hprime_rest hlt_rest
    have hcop_pow : Nat.Coprime ((p ^ e) ^ k) (prodPrimePows rest ^ k) :=
      ((hcop_p_rest.pow_left e).pow_left k).pow_right k
    unfold prodPrimePows sigmaPowOfFactors
    simp only [nat_mul_eq, nat_pow_eq]
    rw [mul_pow]
    have hsigma_mul : sigma ((p ^ e) ^ k * prodPrimePows rest ^ k) =
        sigma ((p ^ e) ^ k) * sigma (prodPrimePows rest ^ k) := by
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop_pow
    rw [hsigma_mul, ← pow_mul, mul_comm e k, ← sigmaPP_eq_sigma hp, ih hprime_rest hpw.2]

lemma sigma_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    sigma (prodPrimePows fs) = sigmaOfFactors fs := by
  simpa [sigmaOfFactors] using sigma_pow_prodPrimePows 1 fs hprime hpw

lemma sigma_sq_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    sigma (prodPrimePows fs ^ 2) = sigmaSqOfFactors fs :=
  sigma_pow_prodPrimePows 2 fs hprime hpw

lemma totient_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    Nat.totient (prodPrimePows fs) = totientOfFactors fs := by
  induction fs with
  | nil =>
    simp [prodPrimePows, totientOfFactors]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx => hpw.1 x.1 (List.mem_map_of_mem hx)
    have hcop : Nat.Coprime (p ^ e) (prodPrimePows rest) :=
      (coprime_of_lt_primes hp hprime_rest hlt_rest).pow_left e
    unfold prodPrimePows totientOfFactors
    simp only [nat_mul_eq, nat_pow_eq, nat_sub_eq]
    rw [Nat.totient_mul hcop, ih hprime_rest hpw.2]
    cases e with
    | zero => simp
    | succ e' =>
      have hne : Nat.beq (e' + 1) 0 = false := rfl
      rw [hne, cond_false, Nat.totient_prime_pow hp (Nat.succ_pos e')]

lemma tau_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    (prodPrimePows fs).divisors.card = tauOfFactors fs := by
  induction fs with
  | nil =>
    simp [prodPrimePows, tauOfFactors]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx => hpw.1 x.1 (List.mem_map_of_mem hx)
    have hcop : Nat.Coprime (p ^ e) (prodPrimePows rest) :=
      (coprime_of_lt_primes hp hprime_rest hlt_rest).pow_left e
    unfold prodPrimePows tauOfFactors
    simp only [nat_mul_eq, nat_pow_eq, nat_add_eq]
    rw [Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range, ih hprime_rest hpw.2]

lemma primeFactors_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hexp : ∀ pe ∈ fs, 1 ≤ pe.2) :
    (prodPrimePows fs).primeFactors = (fs.map Prod.fst).toFinset := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have he : 1 ≤ e := hexp (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    have hexp_rest : ∀ x ∈ rest, 1 ≤ x.2 := fun x hx => hexp x (List.mem_cons_of_mem _ hx)
    have hrest_pos : 0 < prodPrimePows rest := prodPrimePows_pos hprime_rest
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq, List.map_cons, List.toFinset_cons]
    rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hrest_pos.ne',
      Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union,
      ih hprime_rest hexp_rest]

lemma factorization_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    (prodPrimePows fs).factorization = (fs.map fun pe => Finsupp.single pe.1 pe.2).sum := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp : p.Prime := hprime (p, e) (List.mem_cons_self ..)
    have hprime_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    have hrest_pos : 0 < prodPrimePows rest := prodPrimePows_pos hprime_rest
    unfold prodPrimePows
    simp only [nat_mul_eq, nat_pow_eq, List.map_cons, List.sum_cons]
    rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hrest_pos.ne',
      hp.factorization_pow, ih hprime_rest]

lemma primeFactors_card_prodPrimePows (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (hexp : ∀ pe ∈ fs, 1 ≤ pe.2)
    (hpw : (fs.map Prod.fst).Pairwise (· < ·)) :
    (prodPrimePows fs).primeFactors.card = fs.length := by
  rw [primeFactors_prodPrimePows fs hprime hexp,
    List.toFinset_card_of_nodup (hpw.imp fun h => ne_of_lt h), List.length_map]

lemma odd_prodPrimePows {fs : List (ℕ × ℕ)} (hodd : ∀ pe ∈ fs, 2 < pe.1)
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

/-- Soundness of `checkFactorCert` for general power divisor sums: `fc.n > 0` and
    `sigmaPowOfFactors k fc.factors = sigma (fc.n ^ k)`. -/
theorem checkFactorCert_sigma_pow (k : ℕ) (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ sigmaPowOfFactors k fc.factors = sigma (fc.n ^ k) := by
  obtain ⟨hprod, hfacs, hpw⟩ := checkFactorCert_sound fc h
  have hprime : ∀ pe ∈ fc.factors, pe.1.Prime := fun pe hmem => (hfacs pe hmem).1
  refine ⟨?_, ?_⟩
  · rw [← hprod]; exact prodPrimePows_pos hprime
  · rw [← hprod]; exact (sigma_pow_prodPrimePows k fc.factors hprime hpw).symm

/-- Soundness of `checkFactorCert` for divisor sums: `fc.n > 0` and
    `sigmaOfFactors fc.factors = sigma fc.n`. -/
theorem checkFactorCert_sigma (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ sigmaOfFactors fc.factors = sigma fc.n := by
  simpa [sigmaOfFactors] using checkFactorCert_sigma_pow 1 fc h

/-- Soundness of `checkFactorCert` for square divisor sums: `fc.n > 0` and
    `sigmaSqOfFactors fc.factors = sigma (fc.n ^ 2)`. -/
theorem checkFactorCert_sigma_sq (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ sigmaSqOfFactors fc.factors = sigma (fc.n ^ 2) :=
  checkFactorCert_sigma_pow 2 fc h

/-- Soundness of `checkFactorCert` for Euler's totient: `fc.n > 0` and
    `totientOfFactors fc.factors = Nat.totient fc.n`. -/
theorem checkFactorCert_totient (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ totientOfFactors fc.factors = Nat.totient fc.n := by
  obtain ⟨hprod, hfacs, hpw⟩ := checkFactorCert_sound fc h
  have hprime : ∀ pe ∈ fc.factors, pe.1.Prime := fun pe hmem => (hfacs pe hmem).1
  refine ⟨?_, ?_⟩
  · rw [← hprod]; exact prodPrimePows_pos hprime
  · rw [← hprod]; exact (totient_prodPrimePows fc.factors hprime hpw).symm

/-- Soundness of `checkFactorCert` for divisor counts: `fc.n > 0` and
    `tauOfFactors fc.factors = fc.n.divisors.card`. -/
theorem checkFactorCert_tau (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ tauOfFactors fc.factors = fc.n.divisors.card := by
  obtain ⟨hprod, hfacs, hpw⟩ := checkFactorCert_sound fc h
  have hprime : ∀ pe ∈ fc.factors, pe.1.Prime := fun pe hmem => (hfacs pe hmem).1
  refine ⟨?_, ?_⟩
  · rw [← hprod]; exact prodPrimePows_pos hprime
  · rw [← hprod]; exact (tau_prodPrimePows fc.factors hprime hpw).symm

/-- Soundness of `checkFactorCert` for Mathlib `Nat.primeFactors`: `fc.n > 0` and
    `fc.n.primeFactors = (fc.factors.map Prod.fst).toFinset`. -/
theorem checkFactorCert_primeFactors (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧ fc.n.primeFactors = (fc.factors.map Prod.fst).toFinset := by
  obtain ⟨hprod, hfacs, _⟩ := checkFactorCert_sound fc h
  have hprime : ∀ pe ∈ fc.factors, pe.1.Prime := fun pe hmem => (hfacs pe hmem).1
  have hexp : ∀ pe ∈ fc.factors, 1 ≤ pe.2 := fun pe hmem => (hfacs pe hmem).2
  refine ⟨?_, ?_⟩
  · rw [← hprod]; exact prodPrimePows_pos hprime
  · rw [← hprod]; exact primeFactors_prodPrimePows fc.factors hprime hexp

/-- Soundness of `checkFactorCert` for Mathlib `Nat.factorization`: `fc.n > 0` and
    `fc.n.factorization = (fc.factors.map fun pe => Finsupp.single pe.1 pe.2).sum`. -/
theorem checkFactorCert_factorization (fc : FactorCert) (h : checkFactorCert fc = true) :
    0 < fc.n ∧
    fc.n.factorization = (fc.factors.map fun pe => Finsupp.single pe.1 pe.2).sum := by
  obtain ⟨hprod, hfacs, _⟩ := checkFactorCert_sound fc h
  have hprime : ∀ pe ∈ fc.factors, pe.1.Prime := fun pe hmem => (hfacs pe hmem).1
  refine ⟨?_, ?_⟩
  · rw [← hprod]; exact prodPrimePows_pos hprime
  · rw [← hprod]; exact factorization_prodPrimePows fc.factors hprime

end NumberTheory.PrimalityCert
