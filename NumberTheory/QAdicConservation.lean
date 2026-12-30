import NumberTheory.Basic
import NumberTheory.Cyclotomic
import NumberTheory.MultiplicativeOrder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Global `q`-adic Valuation Conservation for Divisor Sums

Pure Layer 1 number-theoretic valuation conservation for the divisor-sum
function `σ(n)`, finset valuation-balance elimination helpers, generic
uniqueness and multiplicity templates, and modular valuation criteria for
`2 * N + 1`:

- `factorization_sigma`:
  for any `n ≠ 0` and any `q : ℕ`,
  `v_q(σ(n)) = ∑_{p ∈ n.primeFactors} v_q(σ(p^{v_p(n)}))`.
- `finset_sum_eq_one_elim` and `finset_sum_ge_two_elim`:
  pure finset sum-elimination lemmas for `ℕ`-valued functions.
- `sigma_unique_prime_of_factorization_eq_one`,
  `sigma_unique_prime_exponent_structure_of_factorization_eq_one`, and
  `sigma_factorization_ge_two_dichotomy`:
  generic uniqueness and multiplicity templates for `σ(n)`.
- `factorization_two_mul_add_one_eq_one_of_mod`,
  `factorization_two_mul_add_one_three_eq_one_of_mod_nine`, and
  `factorization_two_mul_add_one_three_ge_two_of_mod_nine_four`:
  pure modular valuation criteria for `2 * N + 1`.
-/

namespace NumberTheory.QAdicConservation

open NumberTheory.Cyclotomic
open NumberTheory.MultiplicativeOrder

/-! ### Part 1: Global `q`-adic Valuation Conservation -/

/-- Multiplicative prime-power decomposition of `σ(n)` for `n ≠ 0`. -/
lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    sigma n = ∏ p ∈ n.primeFactors, sigma (p ^ n.factorization p) := by
  have h_lhs : sigma n =
      ∏ p ∈ n.primeFactors, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
    unfold sigma
    rw [Nat.sum_divisors hn]
  rw [h_lhs]
  apply Finset.prod_congr rfl
  intro p hp
  unfold sigma
  rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

/-- For any prime `p` and exponent `e`, `σ(p^e) ≠ 0`. -/
lemma sigma_prime_pow_ne_zero {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) ≠ 0 := by
  have hsigma : sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  have hpos : 0 < sigma (p ^ e) := by
    rw [hsigma]
    have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
    have hle : p ^ 0 ≤ ∑ k ∈ Finset.range (e + 1), p ^ k :=
      Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _) h0
    simpa using hle
  exact hpos.ne'

/-- **Global `q`-adic valuation conservation**:
    for any nonzero `n` and any natural number `q`,
    `v_q(σ(n)) = ∑_{p ∈ n.primeFactors} v_q(σ(p^{v_p(n)}))`. -/
@[ualbf_core_theorem]
theorem factorization_sigma {n q : ℕ} (hn : n ≠ 0) :
    (sigma n).factorization q =
      ∑ p ∈ n.primeFactors, (sigma (p ^ n.factorization p)).factorization q := by
  rw [sigma_eq_prod_primeFactors hn]
  have hne : ∀ p ∈ n.primeFactors, sigma (p ^ n.factorization p) ≠ 0 := by
    intro p hp
    exact sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp)
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]

/-! ### Part 2: Pure Finset Valuation-Balance Elimination Helpers -/

/-- If a finite sum of natural numbers equals `1`, then a unique element
    contributes `1` and all other elements contribute `0`. -/
theorem finset_sum_eq_one_elim {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  have hne : ∃ x ∈ s, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hle : f x₀ ≤ ∑ x ∈ s, f x :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx₀
  have hfx₀_eq : f x₀ = 1 := by omega
  refine ⟨x₀, hx₀, hfx₀_eq, ?_⟩
  intro x hx hne_x
  have hsplit : ∑ y ∈ s, f y = f x₀ + ∑ y ∈ s.erase x₀, f y :=
    (Finset.add_sum_erase s f hx₀).symm
  have herase_zero : ∑ y ∈ s.erase x₀, f y = 0 := by omega
  have hmem_erase : x ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hne_x, hx⟩
  have hle_e : f x ≤ ∑ y ∈ s.erase x₀, f y :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hmem_erase
  omega

/-- If a finite sum of natural numbers is at least `2`, then either two distinct
    elements each contribute at least `1`, or a single element contributes at least `2`. -/
theorem finset_sum_ge_two_elim {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hsum : 2 ≤ ∑ x ∈ s, f x) :
    (∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ 1 ≤ f x₁ ∧ 1 ≤ f x₂) ∨
    (∃ x ∈ s, 2 ≤ f x) := by
  by_cases hbig : ∃ x ∈ s, 2 ≤ f x
  · exact Or.inr hbig
  · left
    push Not at hbig
    have hne1 : ∃ x₁ ∈ s, 1 ≤ f x₁ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ s, f x = 0 :=
        Finset.sum_eq_zero (fun x hx => by have := hall x hx; omega)
      omega
    obtain ⟨x₁, hx₁, hfx₁⟩ := hne1
    have hfx₁_eq : f x₁ = 1 := by have := hbig x₁ hx₁; omega
    have hsplit : ∑ y ∈ s, f y = f x₁ + ∑ y ∈ s.erase x₁, f y :=
      (Finset.add_sum_erase s f hx₁).symm
    have hrest : 1 ≤ ∑ y ∈ s.erase x₁, f y := by omega
    have hne2 : ∃ x₂ ∈ s.erase x₁, 1 ≤ f x₂ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y ∈ s.erase x₁, f y = 0 :=
        Finset.sum_eq_zero (fun y hy => by have := hall y hy; omega)
      omega
    obtain ⟨x₂, hx₂_mem, hfx₂⟩ := hne2
    obtain ⟨hne12, hx₂⟩ := Finset.mem_erase.mp hx₂_mem
    exact ⟨x₁, hx₁, x₂, hx₂, hne12.symm, hfx₁, hfx₂⟩

/-- The number of elements in `s` with `1 ≤ f x` is at most `∑ x ∈ s, f x`. -/
theorem finset_sum_card_pos_le {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} :
    (s.filter (fun x => 1 ≤ f x)).card ≤ ∑ x ∈ s, f x := by
  calc (s.filter (fun x => 1 ≤ f x)).card
      = ∑ _x ∈ s.filter (fun x => 1 ≤ f x), 1 := by simp
    _ ≤ ∑ x ∈ s.filter (fun x => 1 ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)

/-! ### Part 3: Generic Uniqueness and Multiplicity Templates -/

/-- **General `q`-adic uniqueness template**:
    if `n ≠ 0` and `v_q(σ(n)) = 1`, then there is a unique prime factor `p₀ ∣ n`
    contributing `v_q(σ(p₀^{v_{p₀}(n)})) = 1`, while every other `p ∈ n.primeFactors`
    has `v_q(σ(p^{v_p(n)})) = 0`. -/
@[ualbf_core_theorem]
theorem sigma_unique_prime_of_factorization_eq_one {n q : ℕ}
    (hn : n ≠ 0) (hval : (sigma n).factorization q = 1) :
    ∃ p₀ ∈ n.primeFactors,
      (sigma (p₀ ^ n.factorization p₀)).factorization q = 1 ∧
      (∀ p ∈ n.primeFactors, p ≠ p₀ → (sigma (p ^ n.factorization p)).factorization q = 0) ∧
      (∀ p ∈ n.primeFactors, 1 ≤ (sigma (p ^ n.factorization p)).factorization q → p = p₀) := by
  have hsum : ∑ p ∈ n.primeFactors, (sigma (p ^ n.factorization p)).factorization q = 1 := by
    rw [← factorization_sigma hn, hval]
  obtain ⟨p₀, hp₀, h1, hother⟩ := finset_sum_eq_one_elim hsum
  refine ⟨p₀, hp₀, h1, hother, ?_⟩
  intro p hp hge1
  by_contra hne
  have := hother p hp hne
  omega

/-- **General odd-prime `v_q(σ(n)) = 1` exponent-structure template**:
    combines global valuation conservation with odd-prime LTE to determine
    the exact local exponent constraints on the unique active prime `p₀` and all
    inactive primes `p ≠ p₀`. -/
@[ualbf_core_theorem]
theorem sigma_unique_prime_exponent_structure_of_factorization_eq_one {n q : ℕ}
    (hn : n ≠ 0) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hval : (sigma n).factorization q = 1) :
    ∃ p₀ ∈ n.primeFactors,
      ((q ∣ p₀ - 1 ∧ (n.factorization p₀ + 1).factorization q = 1) ∨
        (¬ (q ∣ p₀ - 1) ∧
          orderOf (p₀ : ZMod q) ∣ n.factorization p₀ + 1 ∧
          (p₀ ^ orderOf (p₀ : ZMod q) - 1).factorization q = 1 ∧
          (n.factorization p₀ + 1).factorization q = 0)) ∧
      (∀ p ∈ n.primeFactors, p ≠ p₀ →
        (q ∣ p - 1 → ¬ (q ∣ n.factorization p + 1)) ∧
        (¬ (q ∣ p - 1) → ¬ (orderOf (p : ZMod q) ∣ n.factorization p + 1))) := by
  obtain ⟨p₀, hp₀, h1, hother, _⟩ := sigma_unique_prime_of_factorization_eq_one hn hval
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hq_ne_p₀ : q ≠ p₀ := by
    rintro rfl
    have h0 := factorization_sigma_prime_pow_self hq (k := n.factorization q)
    omega
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · by_cases hdvd : q ∣ p₀ - 1
    · left
      refine ⟨hdvd, ?_⟩
      rw [← factorization_sigma_prime_pow_of_dvd_sub_one hp₀_prime hq hq_odd hdvd]
      exact h1
    · right
      have hq_dvd_s0 : q ∣ sigma (p₀ ^ n.factorization p₀) := by
        have hge1 : 1 ≤ (sigma (p₀ ^ n.factorization p₀)).factorization q := by omega
        simpa using (hq.pow_dvd_iff_le_factorization (sigma_prime_pow_ne_zero hp₀_prime)).mpr hge1
      have hord : orderOf (p₀ : ZMod q) ∣ n.factorization p₀ + 1 :=
        (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp₀_prime hq hq_ne_p₀ hdvd).mp hq_dvd_s0
      have hform :=
        factorization_sigma_prime_pow_of_orderOf_dvd hp₀_prime hq hq_odd hq_ne_p₀ hdvd hord
      have hpd_ge1 : 1 ≤ (p₀ ^ orderOf (p₀ : ZMod q) - 1).factorization q := by
        haveI : Fact q.Prime := ⟨hq⟩
        have hp₀_ne0 : (p₀ : ZMod q) ≠ 0 := by
          intro h0
          exact hq_ne_p₀ ((Nat.prime_dvd_prime_iff_eq hq hp₀_prime).mp
            ((ZMod.natCast_eq_zero_iff p₀ q).mp h0))
        have hd_pos : 0 < orderOf (p₀ : ZMod q) := by
          have hd_dvd : orderOf (p₀ : ZMod q) ∣ q - 1 := by
            rw [orderOf_dvd_iff_pow_eq_one]
            exact ZMod.pow_card_sub_one_eq_one hp₀_ne0
          rcases Nat.eq_zero_or_pos (orderOf (p₀ : ZMod q)) with h0 | hpos
          · rw [h0, zero_dvd_iff] at hd_dvd
            have := hq.two_le
            omega
          · exact hpos
        have hpd_gt1 : 1 < p₀ ^ orderOf (p₀ : ZMod q) := one_lt_pow₀ hp₀_prime.one_lt hd_pos.ne'
        have hq_dvd_pd : q ∣ p₀ ^ orderOf (p₀ : ZMod q) - 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hpow1 : (p₀ : ZMod q) ^ orderOf (p₀ : ZMod q) = 1 :=
            pow_orderOf_eq_one (p₀ : ZMod q)
          have hcast : ((p₀ ^ orderOf (p₀ : ZMod q) - 1 : ℕ) : ZMod q) =
              ((p₀ ^ orderOf (p₀ : ZMod q) : ℕ) : ZMod q) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p₀ ^ orderOf (p₀ : ZMod q)), Nat.cast_one]
          rw [hcast, Nat.cast_pow, hpow1, sub_self]
        exact (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hq_dvd_pd)
      refine ⟨hdvd, hord, by omega, by omega⟩
  · intro p hp hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hzero : (sigma (p ^ n.factorization p)).factorization q = 0 := hother p hp hne
    have hq_ndvd_sp : ¬ (q ∣ sigma (p ^ n.factorization p)) := by
      intro hdiv
      have hge1 : 1 ≤ (sigma (p ^ n.factorization p)).factorization q :=
        (hq.pow_dvd_iff_le_factorization (sigma_prime_pow_ne_zero hp_prime)).mp (by simpa using hdiv)
      omega
    constructor
    · intro hdvd hq_k
      exact hq_ndvd_sp ((prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hq_k)
    · intro hndvd hord
      by_cases hqp : q = p
      · subst hqp
        haveI : Fact q.Prime := ⟨hq⟩
        have hord0 : orderOf (q : ZMod q) = 0 := by
          rw [ZMod.natCast_self]
          refine orderOf_eq_zero_iff.mpr (fun hfin => ?_)
          rw [isOfFinOrder_iff_pow_eq_one] at hfin
          obtain ⟨m, hm, hpow⟩ := hfin
          rw [zero_pow hm.ne'] at hpow
          exact zero_ne_one hpow
        rw [hord0, zero_dvd_iff] at hord
        exact Nat.succ_ne_zero _ hord
      · exact hq_ndvd_sp
          ((prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hqp hndvd).mpr hord)

/-- **General `q`-adic multiplicity template**:
    if `n ≠ 0` and `v_q(σ(n)) ≥ 2` for a prime `q`, then either two distinct
    prime factors `p₁, p₂ ∣ n` satisfy `q ∣ σ(p_i^{v_{p_i}(n)})`, or a single
    prime factor `p ∣ n` satisfies `v_q(σ(p^{v_p(n)})) ≥ 2`. -/
@[ualbf_core_theorem]
theorem sigma_factorization_ge_two_dichotomy {n q : ℕ}
    (hn : n ≠ 0) (hq : q.Prime) (hval : 2 ≤ (sigma n).factorization q) :
    (∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
      p₁ ≠ p₂ ∧
      q ∣ sigma (p₁ ^ n.factorization p₁) ∧
      q ∣ sigma (p₂ ^ n.factorization p₂)) ∨
    (∃ p ∈ n.primeFactors, 2 ≤ (sigma (p ^ n.factorization p)).factorization q) := by
  have hsum : 2 ≤ ∑ p ∈ n.primeFactors, (sigma (p ^ n.factorization p)).factorization q := by
    rw [← factorization_sigma hn]
    exact hval
  rcases finset_sum_ge_two_elim hsum with ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ | ⟨p, hp, hge2⟩
  · left
    have hd1 : q ∣ sigma (p₁ ^ n.factorization p₁) := by
      simpa using (hq.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₁))).mpr h1
    have hd2 : q ∣ sigma (p₂ ^ n.factorization p₂) := by
      simpa using (hq.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₂))).mpr h2
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hd1, hd2⟩
  · exact Or.inr ⟨p, hp, hge2⟩

/-- **General `q`-adic active-prime cardinality cap**:
    if `n ≠ 0` and `v_q(σ(n)) = k`, then at most `k` prime factors `p ∈ n.primeFactors`
    satisfy `1 ≤ v_q(σ(p^{v_p(n)}))`, while every other `p ∈ n.primeFactors` satisfies
    `v_q(σ(p^{v_p(n)})) = 0`. -/
@[ualbf_core_theorem]
theorem sigma_active_primes_card_le {n q k : ℕ}
    (hn : n ≠ 0) (hval : (sigma n).factorization q = k) :
    (n.primeFactors.filter
      (fun p => 1 ≤ (sigma (p ^ n.factorization p)).factorization q)).card ≤ k ∧
    ∀ p ∈ n.primeFactors,
      p ∉ n.primeFactors.filter
        (fun p => 1 ≤ (sigma (p ^ n.factorization p)).factorization q) →
      (sigma (p ^ n.factorization p)).factorization q = 0 := by
  constructor
  · calc (n.primeFactors.filter
            (fun p => 1 ≤ (sigma (p ^ n.factorization p)).factorization q)).card
        ≤ ∑ p ∈ n.primeFactors, (sigma (p ^ n.factorization p)).factorization q :=
          finset_sum_card_pos_le
      _ = (sigma n).factorization q := (factorization_sigma hn).symm
      _ = k := hval
  · intro p hp hnot
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    have hlt := hnot hp
    omega

/-- **General odd-prime `v_q(σ(n)) = 0` exclusion template**:
    if `n ≠ 0`, `q` is an odd prime, and `v_q(σ(n)) = 0`, then every prime factor
    `p ∈ n.primeFactors` has `v_q(σ(p^{v_p(n)})) = 0`, ruling out both
    `q ∣ p - 1 ∧ q ∣ v_p(n) + 1` and `¬ (q ∣ p - 1) ∧ orderOf (p : ZMod q) ∣ v_p(n) + 1`. -/
@[ualbf_core_theorem]
theorem sigma_exponent_exclusion_of_factorization_eq_zero {n q : ℕ}
    (hn : n ≠ 0) (hq : q.Prime) (_hq_odd : q ≠ 2)
    (hval : (sigma n).factorization q = 0) :
    ∀ p ∈ n.primeFactors,
      (sigma (p ^ n.factorization p)).factorization q = 0 ∧
      (q ∣ p - 1 → ¬ (q ∣ n.factorization p + 1)) ∧
      (¬ (q ∣ p - 1) → ¬ (orderOf (p : ZMod q) ∣ n.factorization p + 1)) := by
  have hsum : ∑ p ∈ n.primeFactors, (sigma (p ^ n.factorization p)).factorization q = 0 := by
    rw [← factorization_sigma hn, hval]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hzero : (sigma (p ^ n.factorization p)).factorization q = 0 := by
    have hle : (sigma (p ^ n.factorization p)).factorization q ≤
        ∑ r ∈ n.primeFactors, (sigma (r ^ n.factorization r)).factorization q :=
      Finset.single_le_sum (f := fun r => (sigma (r ^ n.factorization r)).factorization q)
        (fun _ _ => Nat.zero_le _) hp
    omega
  have hq_ndvd_sp : ¬ (q ∣ sigma (p ^ n.factorization p)) := by
    intro hdiv
    have hge1 : 1 ≤ (sigma (p ^ n.factorization p)).factorization q :=
      (hq.pow_dvd_iff_le_factorization (sigma_prime_pow_ne_zero hp_prime)).mp (by simpa using hdiv)
    omega
  refine ⟨hzero, ?_, ?_⟩
  · intro hdvd hq_k
    exact hq_ndvd_sp ((prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hq_k)
  · intro hndvd hord
    by_cases hqp : q = p
    · subst hqp
      haveI : Fact q.Prime := ⟨hq⟩
      have hord0 : orderOf (q : ZMod q) = 0 := by
        rw [ZMod.natCast_self]
        refine orderOf_eq_zero_iff.mpr (fun hfin => ?_)
        rw [isOfFinOrder_iff_pow_eq_one] at hfin
        obtain ⟨m, hm, hpow⟩ := hfin
        rw [zero_pow hm.ne'] at hpow
        exact zero_ne_one hpow
      rw [hord0, zero_dvd_iff] at hord
      exact Nat.succ_ne_zero _ hord
    · exact hq_ndvd_sp
        ((prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hqp hndvd).mpr hord)

/-! ### Part 4: Pure Modular Valuation Criteria for `2 * N + 1` -/

/-- Modular criterion for exact valuation `v_q(2N + 1) = 1`:
    for any odd prime `q`, if `N % q = q / 2` and `N % q^2 ≠ q^2 / 2`, then
    `(2 * N + 1).factorization q = 1`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_eq_one_of_mod {N q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2)
    (hmod1 : N % q = q / 2) (hmod2 : N % (q ^ 2) ≠ q ^ 2 / 2) :
    (2 * N + 1).factorization q = 1 := by
  have hq_odd' : Odd q := hq.odd_of_ne_two hq_odd
  obtain ⟨k, hk⟩ := hq_odd'
  have hdiv1 : q ∣ 2 * N + 1 := by
    have hq2 : q / 2 = k := by omega
    set t := N / q with ht
    have hN : N = q * t + k := by
      have hdm := (Nat.div_add_mod N q).symm
      rw [← ht, hmod1, hq2] at hdm
      exact hdm
    refine ⟨2 * t + 1, ?_⟩
    rw [hN, hk]
    ring
  have hndiv2 : ¬ (q ^ 2 ∣ 2 * N + 1) := by
    intro hsq
    have hqsq_odd : q ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    have hqsq_half : q ^ 2 / 2 = 2 * k ^ 2 + 2 * k := by omega
    have hrem : (2 * N + 1) % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hsq
    have hN_lt : N % (q ^ 2) < q ^ 2 := Nat.mod_lt N (pow_pos hq.pos 2)
    have h2N : (2 * (N % (q ^ 2)) + 1) % (q ^ 2) = 0 := by
      have h1 : 2 * N + 1 = 2 * (q ^ 2 * (N / q ^ 2) + N % q ^ 2) + 1 := by
        rw [Nat.div_add_mod]
      have h2 : 2 * N + 1 = q ^ 2 * (2 * (N / q ^ 2)) + (2 * (N % q ^ 2) + 1) := by
        linarith
      rw [h2, Nat.mul_add_mod] at hrem
      exact hrem
    have hbound : 2 * (N % (q ^ 2)) + 1 < 2 * (q ^ 2) := by omega
    have hcases : 2 * (N % (q ^ 2)) + 1 = q ^ 2 := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2N
      have ht_pos : t ≠ 0 := by
        intro ht0; rw [ht0] at ht; omega
      have ht_lt2 : t < 2 := by nlinarith
      have ht1 : t = 1 := by omega
      rw [ht1, mul_one] at ht
      exact ht
    omega
  have hge1 : 1 ≤ (2 * N + 1).factorization q :=
    (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdiv1)
  have hlt2 : ¬ (2 ≤ (2 * N + 1).factorization q) := by
    intro hge2
    exact hndiv2 ((hq.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  omega

/-- When `N % 9 ∈ {1, 7}`, exact 3-adic valuation `v_3(2N + 1) = 1`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_eq_one_of_mod_nine {N : ℕ}
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    (2 * N + 1).factorization 3 = 1 := by
  apply factorization_two_mul_add_one_eq_one_of_mod Nat.prime_three (by decide)
  · rcases hmod with h | h <;> omega
  · rcases hmod with h | h <;> omega

/-- When `N % 9 = 4`, exact 3-adic valuation satisfies `v_3(2N + 1) ≥ 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_ge_two_of_mod_nine_four {N : ℕ} (hmod : N % 9 = 4) :
    2 ≤ (2 * N + 1).factorization 3 := by
  have h9 : 3 ^ 2 ∣ 2 * N + 1 := by omega
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9

/-- When `N % 27 ∈ {4, 22}`, exact 3-adic valuation is `v_3(2N + 1) = 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_eq_two_of_mod_27 {N : ℕ}
    (hmod : N % 27 = 4 ∨ N % 27 = 22) :
    (2 * N + 1).factorization 3 = 2 := by
  have h9 : 3 ^ 2 ∣ 2 * N + 1 := by rcases hmod with h | h <;> omega
  have h27 : ¬ (3 ^ 3 ∣ 2 * N + 1) := by rcases hmod with h | h <;> omega
  have hge2 : 2 ≤ (2 * N + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9
  have hlt3 : ¬ (3 ≤ (2 * N + 1).factorization 3) := by
    intro hge3
    exact h27 ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hge3)
  omega

/-- Modular criterion for zero valuation `v_q(2N + 1) = 0`:
    for any odd prime `q`, if `N % q ≠ q / 2`, then `(2 * N + 1).factorization q = 0`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_eq_zero_of_mod {N q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hmod : N % q ≠ q / 2) :
    (2 * N + 1).factorization q = 0 := by
  have hndiv : ¬ (q ∣ 2 * N + 1) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq_odd
    have hrem : (2 * N + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hN_lt : N % q < q := Nat.mod_lt N hq.pos
    have h2N : (2 * (N % q) + 1) % q = 0 := by
      have h1 : 2 * N + 1 = q * (2 * (N / q)) + (2 * (N % q) + 1) := by
        have hdm := Nat.div_add_mod N q
        linarith
      rw [h1, Nat.mul_add_mod] at hrem
      exact hrem
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2N
    have ht_pos : t ≠ 0 := by intro ht0; rw [ht0] at ht; omega
    have ht_lt2 : t < 2 := by nlinarith
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndiv

end NumberTheory.QAdicConservation
