import Quasiperfect.Spoofs
import Quasiperfect.Spoofs.OddBounds
import Quasiperfect.Basic
import Quasiperfect.CofactorIdentity
import Quasiperfect.QuadFormNeg2Bridge
import Quasiperfect.TouchardQPN

/-!
# Canonical Spoof Bridge and QPN Primality-Sensitivity Barriers

Connects genuine quasiperfect numbers (`UALBF.IsQuasiperfect`) to generalized
(spoof) factorizations (`UALBF.QPN.Spoofs.IsQuasiperfectSpoof`) and formally
classifies which QPN reduction families survive on spoofs versus which require
unique prime factorization and coprimality:

1. **Canonical embedding**: `canonicalFactorization N` maps any positive `N : ℕ`
   to its sorted prime-power factorization, preserving value and `sigma`, and
   embedding `IsQuasiperfect N → IsQuasiperfectSpoof (canonicalFactorization N)`.
2. **Survival theorems on spoofs**:
   - `TouchardQPN`: `spoof_odd_sigma_mod_48` and `spoof_odd_sigma_mod_24`.
   - `CofactorIdentity`: `spoof_cofactor_identity_cons` and
     `spoof_cofactor_pow_dvd_cons` for any list split `F = (b, e) :: rest`.
   - `QuadFormNeg2Bridge`: `spoof_odd_bipartition_zsqrtd_norm_split` for any
     odd-base spoof bipartition `F = F₀ ++ F₁`.
3. **Explicit pure-kernel failure barrier theorems** (on `[(2, 1), (2, 1)]`):
   - `spoof_touchard_mod_16_and_48_barrier` (violates `TouchardQPN` mod 16/48/24).
   - `spoof_cofactor_prime_valuation_barrier` (violates `qpn_cofactor_pow_dvd`).
   - `spoof_quadform_coprimality_barrier` (violates coprimality/oddness and
     `sigma (m₀^2) ∣ 2(m₀ m₁)^2 + 1` in `QuadFormNeg2Bridge`).

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.SpoofBridge

open UALBF
open UALBF.QPN.Spoofs
open UALBF.QPN.TouchardQPN
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.QuadFormNeg2Bridge
open NumberTheory.QuadFormNeg2

/-! ## Canonical Prime-Power Embedding (`IsQuasiperfect → IsQuasiperfectSpoof`) -/

/-- Canonical generalized factorization of `N : ℕ` formed from its sorted prime
    factors and exact prime-power valuations. -/
def canonicalFactorization (N : ℕ) : GeneralizedFactorization :=
  (N.primeFactors.sort (· ≤ ·)).map fun (p : ℕ) => ((p : ℤ), N.factorization p)

private lemma spoofVal_map_nat (L : List ℕ) (f : ℕ → ℕ) :
    spoofVal (L.map fun (p : ℕ) => ((p : ℤ), f p)) = ((L.map fun p => p ^ f p).prod : ℤ) := by
  induction L with
  | nil => simp [spoofVal]
  | cons p rest ih =>
    simp only [List.map_cons, spoofVal, List.prod_cons, ih]
    push_cast
    ring

private lemma spoofFactorSigma_eq_sum_range (b : ℤ) :
    ∀ e : ℕ, spoofFactorSigma b e = ∑ j ∈ Finset.range (e + 1), b ^ j
  | 0 => by simp [spoofFactorSigma]
  | e + 1 => by
    rw [spoofFactorSigma, spoofFactorSigma_eq_sum_range b e, ← Finset.sum_range_succ]

private lemma spoofFactorSigma_prime_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    spoofFactorSigma (p : ℤ) e = (sigma (p ^ e) : ℤ) := by
  rw [spoofFactorSigma_eq_sum_range]
  have hsum : sigma (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsum]
  push_cast
  rfl

private lemma spoofSigma_map_prime (L : List ℕ) (f : ℕ → ℕ)
    (hprime : ∀ p ∈ L, p.Prime) :
    spoofSigma (L.map fun (p : ℕ) => ((p : ℤ), f p)) =
      ((L.map fun p => sigma (p ^ f p)).prod : ℤ) := by
  induction L with
  | nil => simp [spoofSigma]
  | cons p rest ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, spoofSigma, List.prod_cons, ih hrest, spoofFactorSigma_prime_eq_sigma hp]
    push_cast
    rfl

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ x ∈ L, Nat.Coprime a x) → Nat.Coprime a L.prod
  | [], _ => Nat.coprime_one_right a
  | x :: rest, h => by
    simp only [List.prod_cons]
    exact (h x (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma sigma_list_prod_prime_pow :
    ∀ (L : List ℕ) (f : ℕ → ℕ), L.Nodup → (∀ p ∈ L, p.Prime) →
      sigma (L.map fun p => p ^ f p).prod = (L.map fun p => sigma (p ^ f p)).prod
  | [], _, _, _ => by simp [sigma]
  | p :: rest, f, hnd, hprime => by
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    have hcop_prod : Nat.Coprime (p ^ f p) (rest.map fun q => q ^ f q).prod := by
      refine coprime_list_prod_right fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨q, hq_mem, rfl⟩
      have hq : q.Prime := hrest q hq_mem
      have hne : p ≠ q := fun h => hnd.1 (h ▸ hq_mem)
      exact ((Nat.coprime_primes hp hq).mpr hne).pow (f p) (f q)
    simp only [List.map_cons, List.prod_cons]
    have hmul : sigma (p ^ f p * (rest.map fun q => q ^ f q).prod) =
        sigma (p ^ f p) * sigma (rest.map fun q => q ^ f q).prod := by
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop_prod
    rw [hmul, sigma_list_prod_prime_pow rest f hnd.2 hrest]

private lemma prod_sort_primeFactors_pow {N : ℕ} (hN : 0 < N) :
    ((N.primeFactors.sort (· ≤ ·)).map fun p => p ^ N.factorization p).prod = N := by
  have hperm : (N.primeFactors.sort (· ≤ ·)).Perm N.primeFactors.toList :=
    Finset.sort_perm_toList N.primeFactors (· ≤ ·)
  rw [(hperm.map fun p => p ^ N.factorization p).prod_eq]
  have htoList : (N.primeFactors.toList.map fun p => p ^ N.factorization p).prod =
      ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [htoList]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne'

/-- Value preservation: `spoofVal (canonicalFactorization N) = N` for all `N > 0`. -/
@[ualbf_core_theorem]
theorem spoofVal_canonicalFactorization {N : ℕ} (hN : 0 < N) :
    spoofVal (canonicalFactorization N) = (N : ℤ) := by
  unfold canonicalFactorization
  rw [spoofVal_map_nat, prod_sort_primeFactors_pow hN]

/-- Divisor-sum preservation: `spoofSigma (canonicalFactorization N) = σ(N)` for all `N > 0`. -/
@[ualbf_core_theorem]
theorem spoofSigma_canonicalFactorization {N : ℕ} (hN : 0 < N) :
    spoofSigma (canonicalFactorization N) = (sigma N : ℤ) := by
  unfold canonicalFactorization
  have hprime : ∀ p ∈ N.primeFactors.sort (· ≤ ·), p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hnd : (N.primeFactors.sort (· ≤ ·)).Nodup := N.primeFactors.sort_nodup (· ≤ ·)
  rw [spoofSigma_map_prime _ _ hprime, ← sigma_list_prod_prime_pow _ _ hnd hprime,
      prod_sort_primeFactors_pow hN]

/-- Canonical embedding of genuine quasiperfect numbers into generalized spoof
    factorizations, preserving both value and divisor sum. -/
@[ualbf_core_theorem]
theorem isQuasiperfect_to_spoof {N : ℕ} (h_qpn : IsQuasiperfect N) :
    IsQuasiperfectSpoof (canonicalFactorization N) ∧
    spoofVal (canonicalFactorization N) = (N : ℤ) ∧
    spoofSigma (canonicalFactorization N) = (sigma N : ℤ) := by
  have hval := spoofVal_canonicalFactorization h_qpn.1
  have hsig := spoofSigma_canonicalFactorization h_qpn.1
  refine ⟨⟨?_, ?_, ?_⟩, hval, hsig⟩
  · intro x hx
    unfold canonicalFactorization at hx
    rcases List.mem_map.mp hx with ⟨p, hp_sort, rfl⟩
    have hp_mem : p ∈ N.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp_sort
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hval_pos : 1 ≤ N.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp_mem))
    exact ⟨by simpa using hp_prime.two_le, hval_pos⟩
  · rw [hval]; exact_mod_cast h_qpn.1
  · rw [hsig, hval]; exact_mod_cast h_qpn.2

/-! ## Survival Theorems on Spoofs (`TouchardQPN`, `CofactorIdentity`, `QuadFormNeg2Bridge`) -/

/-- `TouchardQPN` mod-48 survival: every all-odd-base quasiperfect spoof satisfies
    `spoofSigma F % 48 ∈ {3, 19}`, matching `qpn_sigma_mod_48`. -/
@[ualbf_core_theorem]
theorem spoof_odd_sigma_mod_48 {F : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof F) (h_odd : ∀ p ∈ F, Odd p.1) :
    spoofSigma F % 48 = 3 ∨ spoofSigma F % 48 = 19 := by
  have h16 := spoof_odd_sigma_mod_16 h_spoof h_odd
  obtain ⟨_, m, hm⟩ := spoof_odd_is_square h_spoof h_odd
  have hmod3 : spoofVal F % 3 = 0 ∨ spoofVal F % 3 = 1 := by
    rw [hm, sq, Int.mul_emod]
    have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h3 with h | h | h <;> simp [h]
  have hsig := h_spoof.2.2
  rcases hmod3 with h0 | h1 <;> omega

/-- `TouchardQPN` mod-24 survival: every all-odd-base quasiperfect spoof satisfies
    `spoofSigma F % 24 ∈ {3, 19}`, matching `qpn_sigma_mod_24`. -/
@[ualbf_core_theorem]
theorem spoof_odd_sigma_mod_24 {F : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof F) (h_odd : ∀ p ∈ F, Odd p.1) :
    spoofSigma F % 24 = 3 ∨ spoofSigma F % 24 = 19 := by
  rcases spoof_odd_sigma_mod_48 h_spoof h_odd with h3 | h19 <;> omega

/-- `CofactorIdentity` list-split survival: for ANY quasiperfect spoof
    `F = (b, e) :: rest`, the exact algebraic cofactor identity
    `(spoofSigma rest * b - 2 * spoofVal rest * (b - 1)) * b ^ e = spoofSigma rest + b - 1`
    holds unconditionally (even for composite, repeated, negative, or even bases). -/
@[ualbf_core_theorem]
theorem spoof_cofactor_identity_cons {b : ℤ} {e : ℕ} {rest : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof ((b, e) :: rest)) :
    (spoofSigma rest * b - 2 * spoofVal rest * (b - 1)) * b ^ e =
      spoofSigma rest + b - 1 := by
  have hsig : spoofFactorSigma b e * spoofSigma rest = 2 * (b ^ e * spoofVal rest) + 1 := by
    simpa [spoofSigma, spoofVal] using h_spoof.2.2
  have hg : (b - 1) * spoofFactorSigma b e = b * b ^ e - 1 := by
    have h := geom_identity b e
    rw [pow_succ'] at h
    exact h
  have hstep : (b * b ^ e - 1) * spoofSigma rest = (b - 1) * (2 * (b ^ e * spoofVal rest) + 1) := by
    calc (b * b ^ e - 1) * spoofSigma rest
        = ((b - 1) * spoofFactorSigma b e) * spoofSigma rest := by rw [← hg]
      _ = (b - 1) * (spoofFactorSigma b e * spoofSigma rest) := by ring
      _ = (b - 1) * (2 * (b ^ e * spoofVal rest) + 1) := by rw [hsig]
  linarith

/-- `CofactorIdentity` list-split divisibility survival: for any quasiperfect spoof
    `F = (b, e) :: rest`, `b ^ e ∣ (spoofSigma rest + b - 1)`. -/
@[ualbf_core_theorem]
theorem spoof_cofactor_pow_dvd_cons {b : ℤ} {e : ℕ} {rest : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof ((b, e) :: rest)) :
    b ^ e ∣ spoofSigma rest + b - 1 :=
  ⟨spoofSigma rest * b - 2 * spoofVal rest * (b - 1),
    by linarith [spoof_cofactor_identity_cons h_spoof]⟩

private lemma spoofVal_append (F₀ F₁ : GeneralizedFactorization) :
    spoofVal (F₀ ++ F₁) = spoofVal F₀ * spoofVal F₁ := by
  induction F₀ with
  | nil => simp [spoofVal]
  | cons p rest ih =>
    rcases p with ⟨b, e⟩
    simp only [List.cons_append, spoofVal, ih]
    ring

private lemma spoofSigma_append (F₀ F₁ : GeneralizedFactorization) :
    spoofSigma (F₀ ++ F₁) = spoofSigma F₀ * spoofSigma F₁ := by
  induction F₀ with
  | nil => simp [spoofSigma]
  | cons p rest ih =>
    rcases p with ⟨b, e⟩
    simp only [List.cons_append, spoofSigma, ih]
    ring

private lemma spoofVal_sq_of_even_exp :
    ∀ (F : GeneralizedFactorization), (∀ p ∈ F, Even p.2) →
      ∃ m : ℕ, (m : ℤ) ^ 2 = spoofVal F
  | [], _ => ⟨1, by simp [spoofVal]⟩
  | (b, e) :: rest, heven => by
    obtain ⟨k, hk⟩ := heven (b, e) (List.mem_cons_self ..)
    dsimp only at hk
    obtain ⟨r, hr⟩ :=
      spoofVal_sq_of_even_exp rest (fun q hq => heven q (List.mem_cons_of_mem _ hq))
    refine ⟨(b ^ k).natAbs * r, ?_⟩
    simp only [spoofVal, ← hr, hk, Nat.cast_mul, mul_pow]
    have habs : ((b ^ k).natAbs : ℤ) ^ 2 = (b ^ k) ^ 2 := Int.natAbs_sq (b ^ k)
    rw [habs, pow_add]; ring

private lemma spoofSigma_pos_of_odd_spoof_sublist :
    ∀ (F : GeneralizedFactorization),
      (∀ p ∈ F, 2 ≤ p.1.natAbs ∧ 1 ≤ p.2) →
      (∀ p ∈ F, Odd p.1) →
      (∀ p ∈ F, Even p.2) →
      0 < spoofSigma F
  | [], _, _, _ => by simp [spoofSigma]
  | (b, e) :: rest, hvalid, hodd, heven => by
    have hv := hvalid (b, e) (List.mem_cons_self ..)
    have ho := hodd (b, e) (List.mem_cons_self ..)
    have he := heven (b, e) (List.mem_cons_self ..)
    have he2 := even_ge_two he hv.2
    have hhead : 0 < spoofFactorSigma b e := by
      rcases odd_abs_ge_three ho hv.1 with hneg | hpos
      · exact (factor_neg_bounds hneg he he2).1
      · exact factor_sigma_pos_of_pos (by omega) e
    have hrest := spoofSigma_pos_of_odd_spoof_sublist rest
      (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
      (fun q hq => hodd q (List.mem_cons_of_mem _ hq))
      (fun q hq => heven q (List.mem_cons_of_mem _ hq))
    simp only [spoofSigma]
    exact mul_pos hhead hrest

/-- `QuadFormNeg2Bridge` survival: for ANY odd-base spoof bipartition `F = F₀ ++ F₁`,
    `spoofVal F₀ = m₀^2`, `spoofVal F₁ = m₁^2`, `spoofSigma F₀ ∣ 2 (m₀ m₁)^2 + 1`,
    and `spoofSigma F₀` admits a global `ℤ[√(-2)]` norm-split factorization inside
    `1 + (m₀ m₁)√(-2)` with `IsRelPrime z (star z)`. -/
@[ualbf_core_theorem]
theorem spoof_odd_bipartition_zsqrtd_norm_split {F₀ F₁ : GeneralizedFactorization}
    (h_spoof : IsQuasiperfectSpoof (F₀ ++ F₁))
    (h_odd : ∀ p ∈ F₀ ++ F₁, Odd p.1) :
    ∃ m₀ m₁ : ℕ,
      (m₀ : ℤ) ^ 2 = spoofVal F₀ ∧
      (m₁ : ℤ) ^ 2 = spoofVal F₁ ∧
      (spoofSigma F₀).toNat ∣ 2 * (m₀ * m₁) ^ 2 + 1 ∧
      ∃ z : Zsqrtd (-2),
        z.norm = spoofSigma F₀ ∧
        z ∣ (⟨1, ((m₀ * m₁ : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
        star z ∣ (⟨1, -((m₀ * m₁ : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
        IsRelPrime z (star z) := by
  have heven := spoof_odd_all_even_exp h_spoof h_odd
  have heven₀ : ∀ p ∈ F₀, Even p.2 := fun p hp => heven p (List.mem_append_left F₁ hp)
  have heven₁ : ∀ p ∈ F₁, Even p.2 := fun p hp => heven p (List.mem_append_right F₀ hp)
  obtain ⟨m₀, hm₀⟩ := spoofVal_sq_of_even_exp F₀ heven₀
  obtain ⟨m₁, hm₁⟩ := spoofVal_sq_of_even_exp F₁ heven₁
  have hs₀_pos : 0 < spoofSigma F₀ := spoofSigma_pos_of_odd_spoof_sublist F₀
    (fun p hp => h_spoof.1 p (List.mem_append_left F₁ hp))
    (fun p hp => h_odd p (List.mem_append_left F₁ hp)) heven₀
  have hs₁_pos : 0 < spoofSigma F₁ := spoofSigma_pos_of_odd_spoof_sublist F₁
    (fun p hp => h_spoof.1 p (List.mem_append_right F₀ hp))
    (fun p hp => h_odd p (List.mem_append_right F₀ hp)) heven₁
  have hsig_eq : spoofSigma F₀ * spoofSigma F₁ = 2 * ((m₀ : ℤ) * (m₁ : ℤ)) ^ 2 + 1 := by
    have h := h_spoof.2.2
    rw [spoofSigma_append, spoofVal_append, ← hm₀, ← hm₁] at h
    linarith
  have hdvd_nat : (spoofSigma F₀).toNat ∣ 2 * (m₀ * m₁) ^ 2 + 1 := by
    refine ⟨(spoofSigma F₁).toNat, ?_⟩
    have hcast : (((spoofSigma F₀).toNat * (spoofSigma F₁).toNat : ℕ) : ℤ) =
        ((2 * (m₀ * m₁) ^ 2 + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hs₀_pos),
          Int.toNat_of_nonneg (le_of_lt hs₁_pos)]
      push_cast
      exact hsig_eq
    exact_mod_cast hcast.symm
  obtain ⟨z, hnorm, hz, hstar, hrel⟩ := exists_zsqrtd_norm_split_of_dvd hdvd_nat
  rw [Int.toNat_of_nonneg (le_of_lt hs₀_pos)] at hnorm
  exact ⟨m₀, m₁, hm₀, hm₁, hdvd_nat, z, hnorm, hz, hstar, hrel⟩

/-! ## Explicit Pure-Kernel Failure Barrier Theorems -/

/-- `TouchardQPN` failure barrier: the general spoof `[(2, 1), (2, 1)]` satisfies
    `IsQuasiperfectSpoof` yet violates `qpn_sigma_mod_16`, `qpn_sigma_mod_48`, and
    `qpn_sigma_mod_24` (since `spoofSigma = 9`). -/
@[ualbf_core_theorem]
theorem spoof_touchard_mod_16_and_48_barrier :
    IsQuasiperfectSpoof [(2, 1), (2, 1)] ∧
    spoofSigma [(2, 1), (2, 1)] % 16 ≠ 3 ∧
    (spoofSigma [(2, 1), (2, 1)] % 48 ≠ 3 ∧ spoofSigma [(2, 1), (2, 1)] % 48 ≠ 19) ∧
    (spoofSigma [(2, 1), (2, 1)] % 24 ≠ 3 ∧ spoofSigma [(2, 1), (2, 1)] % 24 ≠ 19) :=
  ⟨spoof_cattaneo_multiplicativity_barrier.1, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

/-- `CofactorIdentity` prime-valuation failure barrier: on `F = [(2, 1), (2, 1)]` with
    `N = (spoofVal F).toNat = 4`, `2 ∈ N.primeFactors` has prime valuation `v₂(N) = 2`,
    yet `2 ^ (2 * (N.factorization 2 / 2)) ∤ σ(N / 2 ^ (2 * (N.factorization 2 / 2))) + 2 - 1`
    (`4 ∤ 2`), showing `qpn_cofactor_pow_dvd` requires unique prime factorization. -/
@[ualbf_core_theorem]
theorem spoof_cofactor_prime_valuation_barrier :
    let F : GeneralizedFactorization := [(2, 1), (2, 1)]
    let N : ℕ := (spoofVal F).toNat
    let a : ℕ := N.factorization 2 / 2
    let r : ℕ := N / 2 ^ (2 * a)
    IsQuasiperfectSpoof F ∧
    2 ∈ N.primeFactors ∧
    ¬ (2 ^ (2 * a) ∣ sigma r + 2 - 1) := by
  have hN : (spoofVal [(2, 1), (2, 1)]).toNat = 4 := by decide
  have hfac : (4 : ℕ).factorization 2 = 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h2mem : (2 : ℕ) ∈ (4 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have hsig1 : sigma 1 = 1 := by simp [sigma]
  dsimp only
  rw [hN, hfac]
  refine ⟨spoof_cattaneo_multiplicativity_barrier.1, h2mem, ?_⟩
  norm_num [hsig1]

/-- `QuadFormNeg2Bridge` coprimality-filter failure barrier: on `F = [(2, 1)] ++ [(2, 1)]`,
    the bipartition violates both `Nat.Coprime` (`gcd 2 2 = 2 ≠ 1`) and `Odd` (`¬ Odd 2`),
    and the genuine-sigma prefix divisibility `σ(2^2) ∣ 2 * (2 * 1)^2 + 1` (`7 ∣ 9`) fails,
    showing `qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one` and
    `qpn_lower_bound_of_min_valid_residue` depend on coprimality and prime factorization. -/
@[ualbf_core_theorem]
theorem spoof_quadform_coprimality_barrier :
    let F₀ : GeneralizedFactorization := [(2, 1)]
    let F₁ : GeneralizedFactorization := [(2, 1)]
    IsQuasiperfectSpoof (F₀ ++ F₁) ∧
    ¬ Nat.Coprime (spoofVal F₀).toNat (spoofVal F₁).toNat ∧
    ¬ Odd (spoofVal F₁) ∧
    ¬ (sigma (2 ^ 2) ∣ 2 * (2 * 1) ^ 2 + 1) := by
  have hsig4 : sigma (2 ^ 2) = 7 := by
    have hsum : sigma (2 ^ 2) = ∑ j ∈ Finset.range 3, 2 ^ j := by
      unfold sigma
      exact Nat.sum_divisors_prime_pow Nat.prime_two
    rw [hsum]
    decide
  refine ⟨spoof_cattaneo_multiplicativity_barrier.1, by decide, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hval : spoofVal [(2, 1)] = 2 := by decide
    rw [hval] at hk
    omega
  · rw [hsig4]
    decide

end UALBF.QPN.SpoofBridge
