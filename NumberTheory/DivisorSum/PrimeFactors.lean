import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import NumberTheory.DivisorSum.Basic

/-!
# Unitary Product Splits, Ordered Prime Factors, `Ω(n)`, and `τ(n)`

Pure Layer 1 prime-factor and multiplicity API with zero domain-specific hypotheses:
- Unitary subset products (`prodPow`, `prodSigma`, `prodPow_pos`, `prodPow_coprime`,
  `sigma_prodPow`, `prodPow_full`, `prodPow_split`, `sigma_split`,
  `sdiff_erase_eq_singleton`, `prodPow_split_erase`, `sigma_split_erase`,
  `prodPow_le_prodSigma`)
- Ordered largest prime factors (`largestPrimeFactor`, `secondLargestPrimeFactor`,
  `thirdLargestPrimeFactor`, `fourthLargestPrimeFactor` and their characterization
  theorems, plus `cofactor_decomp_largestPrimeFactor`)
- Prime-factor multiplicity `Ω(n)` and divisor-count `τ(n)` (`bigOmega_prod`,
  `one_le_bigOmega_of_two_le`, `card_divisors_eq_prod_primeFactors`).
-/

namespace UALBF.Pure.DivisorSum

open NumberTheory

/-! ### Unitary Product Decomposition Over Prime Factor Subsets -/

/-- Product of the exact prime powers `p ^ v_p(N)` over a subset `T` of prime factors. -/
noncomputable def prodPow (N : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, p ^ (N.factorization p)

/-- Product of the prime-power divisor sums `σ(p ^ v_p(N))` over a subset `T`. -/
noncomputable def prodSigma (N : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, sigma (p ^ (N.factorization p))

lemma prodPow_pos {N : ℕ} (T : Finset ℕ) (hT : T ⊆ N.primeFactors) :
    0 < prodPow N T := by
  unfold prodPow
  apply Finset.prod_pos
  intro p hp
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos

lemma prodPow_coprime {N : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ N.primeFactors) (hB : B ⊆ N.primeFactors) (hdisj : Disjoint A B) :
    Nat.Coprime (prodPow N A) (prodPow N B) := by
  unfold prodPow
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow
  have hp' := Nat.prime_of_mem_primeFactors (hA hp)
  have hq' := Nat.prime_of_mem_primeFactors (hB hq)
  have hne : p ≠ q := by
    intro h_eq
    subst h_eq
    exact Finset.disjoint_left.mp hdisj hp hq
  exact (Nat.coprime_primes hp' hq').mpr hne

lemma sigma_prodPow {N : ℕ} {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    sigma (prodPow N T) = prodSigma N T := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp [prodPow, prodSigma, sigma]
  | @insert p s hps ih =>
    have hp : p ∈ N.primeFactors := hT (Finset.mem_insert_self p s)
    have hs : s ⊆ N.primeFactors := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (p ^ (N.factorization p)) (prodPow N s) := by
      have h := prodPow_coprime (N := N) (A := {p}) (B := s)
        (Finset.singleton_subset_iff.mpr hp) hs (Finset.disjoint_singleton_left.mpr hps)
      simpa [prodPow] using h
    rw [prodPow, Finset.prod_insert hps, prodSigma, Finset.prod_insert hps]
    change sigma (p ^ (N.factorization p) * prodPow N s) =
      sigma (p ^ (N.factorization p)) * prodSigma N s
    rw [← ih hs]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop

lemma prodPow_full {N : ℕ} (hN : N ≠ 0) :
    prodPow N N.primeFactors = N := by
  unfold prodPow
  exact Nat.prod_factorization_pow_eq_self hN

lemma prodPow_split {N : ℕ} (hN : N ≠ 0) {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    N = prodPow N T * prodPow N (N.primeFactors \ T) := by
  have h := Finset.prod_sdiff (f := fun p => p ^ (N.factorization p)) hT
  rw [mul_comm] at h
  change prodPow N T * prodPow N (N.primeFactors \ T) = prodPow N N.primeFactors at h
  rw [prodPow_full hN] at h
  exact h.symm

lemma sigma_split {N : ℕ} (hN : N ≠ 0) {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    sigma N = prodSigma N T * prodSigma N (N.primeFactors \ T) := by
  have h_eq := prodPow_split hN hT
  have hcop := prodPow_coprime (N := N) hT Finset.sdiff_subset disjoint_sdiff_self_right
  conv_lhs => rw [h_eq]
  rw [← sigma_prodPow hT, ← sigma_prodPow Finset.sdiff_subset]
  unfold sigma
  exact Nat.Coprime.sum_divisors_mul hcop

lemma sdiff_erase_eq_singleton {S : Finset ℕ} {P : ℕ} (hP : P ∈ S) :
    S \ S.erase P = {P} := by
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hnot⟩
    by_contra hne
    exact hnot ⟨hne, hq⟩
  · rintro rfl
    exact ⟨hP, fun h => h.1 rfl⟩

lemma prodPow_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    N = prodPow N (N.primeFactors.erase P) * P ^ N.factorization P := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := prodPow_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodPow] using h

lemma sigma_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    sigma N = prodSigma N (N.primeFactors.erase P) * sigma (P ^ N.factorization P) := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := sigma_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodSigma] using h

lemma prodPow_le_prodSigma (N : ℕ) (T : Finset ℕ) (hT : T ⊆ N.primeFactors) :
    prodPow N T ≤ prodSigma N T := by
  simp only [prodPow, prodSigma]
  apply Finset.prod_le_prod'
  intro q hq
  have hq_pos : 0 < q ^ N.factorization q :=
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (hT hq)).pos
  exact self_le_sigma hq_pos

/-! ### Ordered Largest Prime Factors (`P^+`, `P_2^+`, `P_3^+`, `P_4^+`) -/

/-- The largest prime factor `P^+(n)` of a natural number `n`, defined as the
    supremum of `n.primeFactors` (returning `0` when `n ≤ 1`). -/
def largestPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- Any prime factor `q ∈ n.primeFactors` is at most `largestPrimeFactor n`. -/
theorem largestPrimeFactor_ge_of_mem {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ largestPrimeFactor n :=
  Finset.le_sup (f := id) hq

/-- Any prime `q ∣ n` for `n ≠ 0` is at most `largestPrimeFactor n`. -/
theorem largestPrimeFactor_ge_of_dvd {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hdvd : q ∣ n) :
    q ≤ largestPrimeFactor n :=
  largestPrimeFactor_ge_of_mem (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn⟩)

/-- Whenever `1 ≤ largestPrimeFactor n`, the supremum is attained by a prime factor of `n`. -/
theorem exists_mem_primeFactors_eq_largestPrimeFactor {n : ℕ} (hpos : 1 ≤ largestPrimeFactor n) :
    ∃ q ∈ n.primeFactors, q = largestPrimeFactor n := by
  have hne : n.primeFactors.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : largestPrimeFactor n = 0 := by simp [largestPrimeFactor, h_empty]
    omega
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  exact ⟨q, hq_mem, hq_eq.symm⟩

/-- The second-largest prime factor `P_2^+(n)` of a natural number `n`, defined as the
    supremum of `n.primeFactors.erase (largestPrimeFactor n)` (returning `0` if `ω(n) ≤ 1`). -/
def secondLargestPrimeFactor (n : ℕ) : ℕ :=
  (n.primeFactors.erase (largestPrimeFactor n)).sup id

/-- Any prime factor `q ∈ n.primeFactors.erase (largestPrimeFactor n)` is at most
    `secondLargestPrimeFactor n`. -/
theorem secondLargestPrimeFactor_ge_of_mem {n q : ℕ}
    (hq : q ∈ n.primeFactors.erase (largestPrimeFactor n)) :
    q ≤ secondLargestPrimeFactor n :=
  Finset.le_sup (f := id) hq

/-- Whenever `1 ≤ secondLargestPrimeFactor n`, the supremum is attained by a prime factor
    in `n.primeFactors.erase (largestPrimeFactor n)`. -/
theorem exists_mem_primeFactors_eq_secondLargestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ secondLargestPrimeFactor n) :
    ∃ q ∈ n.primeFactors.erase (largestPrimeFactor n), q = secondLargestPrimeFactor n := by
  have hne : (n.primeFactors.erase (largestPrimeFactor n)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : secondLargestPrimeFactor n = 0 := by simp [secondLargestPrimeFactor, h_empty]
    omega
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  exact ⟨q, hq_mem, hq_eq.symm⟩

/-- Whenever `1 ≤ secondLargestPrimeFactor n`, strictly
    `secondLargestPrimeFactor n < largestPrimeFactor n`. -/
theorem secondLargestPrimeFactor_lt_largestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ secondLargestPrimeFactor n) :
    secondLargestPrimeFactor n < largestPrimeFactor n := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor hpos
  have hq_ne : q ≠ largestPrimeFactor n := (Finset.mem_erase.mp hq_mem).1
  have hq_le : q ≤ largestPrimeFactor n :=
    largestPrimeFactor_ge_of_mem (Finset.mem_of_mem_erase hq_mem)
  omega

/-- The third-largest prime factor `P_3^+(n)` of a natural number `n`. -/
def thirdLargestPrimeFactor (n : ℕ) : ℕ :=
  ((n.primeFactors.erase (largestPrimeFactor n)).erase (secondLargestPrimeFactor n)).sup id

/-- Any prime factor remaining after erasing the two largest prime factors is at most
    `thirdLargestPrimeFactor n`. -/
theorem thirdLargestPrimeFactor_ge_of_mem {n q : ℕ}
    (hq : q ∈ (n.primeFactors.erase (largestPrimeFactor n)).erase (secondLargestPrimeFactor n)) :
    q ≤ thirdLargestPrimeFactor n :=
  Finset.le_sup (f := id) hq

/-- Whenever `1 ≤ thirdLargestPrimeFactor n`, the supremum is attained. -/
theorem exists_mem_primeFactors_eq_thirdLargestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ thirdLargestPrimeFactor n) :
    ∃ q ∈ (n.primeFactors.erase (largestPrimeFactor n)).erase (secondLargestPrimeFactor n),
      q = thirdLargestPrimeFactor n := by
  have hne :
      ((n.primeFactors.erase (largestPrimeFactor n)).erase
        (secondLargestPrimeFactor n)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : thirdLargestPrimeFactor n = 0 := by simp [thirdLargestPrimeFactor, h_empty]
    omega
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  exact ⟨q, hq_mem, hq_eq.symm⟩

/-- Whenever `1 ≤ thirdLargestPrimeFactor n`, strictly
    `thirdLargestPrimeFactor n < secondLargestPrimeFactor n`. -/
theorem thirdLargestPrimeFactor_lt_secondLargestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ thirdLargestPrimeFactor n) :
    thirdLargestPrimeFactor n < secondLargestPrimeFactor n := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_primeFactors_eq_thirdLargestPrimeFactor hpos
  have hq_ne : q ≠ secondLargestPrimeFactor n := (Finset.mem_erase.mp hq_mem).1
  have hq_le : q ≤ secondLargestPrimeFactor n :=
    secondLargestPrimeFactor_ge_of_mem (Finset.mem_of_mem_erase hq_mem)
  omega

/-- The fourth-largest prime factor `P_4^+(n)` of a natural number `n`. -/
def fourthLargestPrimeFactor (n : ℕ) : ℕ :=
  (((n.primeFactors.erase (largestPrimeFactor n)).erase (secondLargestPrimeFactor n)).erase
    (thirdLargestPrimeFactor n)).sup id

/-- Any prime factor remaining after erasing the three largest prime factors is at most
    `fourthLargestPrimeFactor n`. -/
theorem fourthLargestPrimeFactor_ge_of_mem {n q : ℕ}
    (hq : q ∈ ((n.primeFactors.erase (largestPrimeFactor n)).erase
      (secondLargestPrimeFactor n)).erase (thirdLargestPrimeFactor n)) :
    q ≤ fourthLargestPrimeFactor n :=
  Finset.le_sup (f := id) hq

/-- Whenever `1 ≤ fourthLargestPrimeFactor n`, the supremum is attained. -/
theorem exists_mem_primeFactors_eq_fourthLargestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ fourthLargestPrimeFactor n) :
    ∃ q ∈ ((n.primeFactors.erase (largestPrimeFactor n)).erase
        (secondLargestPrimeFactor n)).erase (thirdLargestPrimeFactor n),
      q = fourthLargestPrimeFactor n := by
  have hne :
      (((n.primeFactors.erase (largestPrimeFactor n)).erase
        (secondLargestPrimeFactor n)).erase (thirdLargestPrimeFactor n)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : fourthLargestPrimeFactor n = 0 := by simp [fourthLargestPrimeFactor, h_empty]
    omega
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  exact ⟨q, hq_mem, hq_eq.symm⟩

/-- Whenever `1 ≤ fourthLargestPrimeFactor n`, strictly
    `fourthLargestPrimeFactor n < thirdLargestPrimeFactor n`. -/
theorem fourthLargestPrimeFactor_lt_thirdLargestPrimeFactor {n : ℕ}
    (hpos : 1 ≤ fourthLargestPrimeFactor n) :
    fourthLargestPrimeFactor n < thirdLargestPrimeFactor n := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_primeFactors_eq_fourthLargestPrimeFactor hpos
  have hq_ne : q ≠ thirdLargestPrimeFactor n := (Finset.mem_erase.mp hq_mem).1
  have hq_le : q ≤ thirdLargestPrimeFactor n :=
    thirdLargestPrimeFactor_ge_of_mem (Finset.mem_of_mem_erase hq_mem)
  omega

/-- Cofactor decomposition of `n` stripping its largest prime factor `P = largestPrimeFactor n`:
    `n = prodPow n (n.primeFactors.erase P) * P ^ (n.factorization P)`. -/
theorem cofactor_decomp_largestPrimeFactor {n : ℕ} (hn : n ≠ 0)
    (hpos : 1 ≤ largestPrimeFactor n) :
    n = prodPow n (n.primeFactors.erase (largestPrimeFactor n)) *
        (largestPrimeFactor n) ^ (n.factorization (largestPrimeFactor n)) := by
  obtain ⟨P, hP_mem, hP_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor hpos
  rw [← hP_eq]
  exact prodPow_split_erase hn hP_mem

/-! ### Prime-Factor Multiplicity `Ω(n)` and Divisor-Count `τ(n)` -/

/-- Additivity of `Ω(n) = n.factorization.sum (fun _ k => k)` over finite products
    of nonzero natural numbers. -/
lemma bigOmega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization.sum (fun _ k => k) =
      ∑ i ∈ s, (f i).factorization.sum (fun _ k => k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.factorization_mul ha_ne hprod_ne,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        ih hs_ne]

/-- Any natural number `m ≥ 2` has `Ω(m) ≥ 1`. -/
lemma one_le_bigOmega_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ m.factorization.sum (fun _ k => k) := by
  have hm_ne : m ≠ 0 := by omega
  have hm_ne1 : m ≠ 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm_ne1
  have hq_mem : q ∈ m.factorization.support :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hm_ne⟩
  have hq_pos : 1 ≤ m.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_mem)
  calc 1 ≤ m.factorization q := hq_pos
    _ ≤ m.factorization.sum (fun _ k => k) := by
        unfold Finsupp.sum
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq_mem

/-- For any nonzero `N`, `N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1)`. -/
lemma card_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  rw [Nat.card_divisors hN]

end UALBF.Pure.DivisorSum
