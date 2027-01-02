import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.Soundness.ContextBase

/-!
# Generalized `forcedDiv * oddSqProd` Lower Bound for `BranchCtx`

Proves `ctx_unassigned_oddSqProd_le` and `ctx_cofactor_card_le_of_forcedDiv_bound`
for `BranchCtx` with arbitrary (empty or non-empty) `ctx.higherDivs`, shared by
sharded `EllipticTail` branch closure and `BranchCtx` Farkas cardinality rows.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.Soundness

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.QPN.BasicProperties

private lemma oddSqProd_shift (m : ℕ) :
    ∀ r : ℕ, oddSqProd m (r + 1) = m ^ 2 * oddSqProd (m + 2) r
  | 0 => by
    change oddSqProd m 0 * ((m + 2 * 0) * (m + 2 * 0)) = m ^ 2 * 1
    unfold oddSqProd
    simp [pow_two]
  | r + 1 => by
    change oddSqProd m (r + 1) * ((m + 2 * (r + 1)) * (m + 2 * (r + 1))) =
      m ^ 2 * (oddSqProd (m + 2) r * ((m + 2 + 2 * r) * (m + 2 + 2 * r)))
    rw [oddSqProd_shift m r]
    have h1 : m + 2 * (r + 1) = m + 2 + 2 * r := by omega
    rw [h1, mul_assoc]

private lemma oddSqProd_le_prod_sq :
    ∀ (r m : ℕ) (S : Finset ℕ),
      r ≤ S.card →
      (∀ p ∈ S, m ≤ p ∧ p % 2 = 1) →
      oddSqProd m r ≤ ∏ p ∈ S, p ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro m S _ hS
    unfold oddSqProd
    exact Finset.one_le_prod' fun p hp =>
      Nat.one_le_pow 2 p (by have := (hS p hp).2; omega)
  | succ r ih =>
    intro m S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p0 := S.min' hne
    have hp0_mem : p0 ∈ S := Finset.min'_mem S hne
    have ⟨hp0_ge, hp0_odd⟩ := hS p0 hp0_mem
    have hS' : ∀ q ∈ S.erase p0, m + 2 ≤ q ∧ q % 2 = 1 := by
      intro q hq
      have hq_mem : q ∈ S := Finset.mem_of_mem_erase hq
      have hq_ne : q ≠ p0 := Finset.ne_of_mem_erase hq
      have hp0_le_q : p0 ≤ q := Finset.min'_le S q hq_mem
      have ⟨_, hq_odd⟩ := hS q hq_mem
      exact ⟨by omega, hq_odd⟩
    have hcard' : r ≤ (S.erase p0).card := by
      rw [Finset.card_erase_of_mem hp0_mem]; omega
    have hih := ih (m + 2) (S.erase p0) hcard' hS'
    have hprod_eq : ∏ p ∈ S, p ^ 2 = p0 ^ 2 * ∏ p ∈ S.erase p0, p ^ 2 :=
      (Finset.mul_prod_erase S (fun p => p ^ 2) hp0_mem).symm
    rw [oddSqProd_shift m r, hprod_eq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp0_ge 2) hih

/-- Generalized forced-divisor × unassigned-odd-squares lower bound for `BranchCtx`
    with arbitrary (possibly non-empty) `ctx.higherDivs`. -/
theorem ctx_unassigned_oddSqProd_le {ctx : BranchCtx} {N r : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (hr : r ≤ (N.primeFactors.filter fun p =>
      ¬ (p ∣ ctx.prefixProd) ∧ p ∉ ctx.higherDivs.map Prod.fst).card) :
    ctx.forcedDiv * oddSqProd ctx.minPrime r ≤ N := by
  set U := N.primeFactors.filter fun p =>
    ¬ (p ∣ ctx.prefixProd) ∧ p ∉ ctx.higherDivs.map Prod.fst
  have hoddN : Odd N := (qpn_is_odd_square h_qpn).1
  have hU_props : ∀ p ∈ U, ctx.minPrime ≤ p ∧ p % 2 = 1 := by
    intro p hp
    simp only [U, Finset.mem_filter] at hp
    have hp_prime := (Nat.mem_primeFactors.mp hp.1).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp.1).2.1
    have hp_not_hi : ∀ k, (p, k) ∉ ctx.higherDivs := fun k hk =>
      hp.2.2 (List.mem_map.mpr ⟨(p, k), hk, rfl⟩)
    exact ⟨hctx.min_prime_le p hp_prime hp_dvd hp.2.1 hp_not_hi,
      odd_prime_of_dvd_odd hoddN hp_prime hp_dvd⟩
  have hprod_dvd_cop : ∀ S : Finset ℕ, S ⊆ U →
      (∏ p ∈ S, p ^ 2) ∣ N ∧ ctx.forcedDiv.Coprime (∏ p ∈ S, p ^ 2) := by
    intro S hSU
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨one_dvd N, Nat.coprime_one_right _⟩
    | @insert p s hp_not_s ih =>
      have hpU : p ∈ U := hSU (Finset.mem_insert_self p s)
      have hsU : s ⊆ U := fun x hx => hSU (Finset.mem_insert_of_mem hx)
      rcases ih hsU with ⟨hs_dvd, hs_cop⟩
      simp only [U, Finset.mem_filter] at hpU
      have hp_prime := (Nat.mem_primeFactors.mp hpU.1).1
      have hp_ge2 := qpn_factorization_ge_two h_qpn hpU.1
      have hp2_dvd : p ^ 2 ∣ N :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hp_ge2
      have hp_cop_s : (p ^ 2).Coprime (∏ q ∈ s, q ^ 2) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro q hq
        have hqU := hsU hq
        simp only [U, Finset.mem_filter] at hqU
        have hq_prime := (Nat.mem_primeFactors.mp hqU.1).1
        have hne : p ≠ q := fun heq => hp_not_s (heq ▸ hq)
        exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow_right 2
      have hp_cop_forced : ctx.forcedDiv.Coprime (p ^ 2) := by
        unfold BranchCtx.forcedDiv
        apply Nat.Coprime.mul_left
        · exact (hp_prime.coprime_iff_not_dvd.mpr hpU.2.1).symm.pow_right 2
        · exact (higherDivProd_coprime_prime hp_prime ctx.higherDivs
            (fun r k hrk => (hctx.higher_valid r k hrk).1) hpU.2.2).symm.pow_right 2
      rw [Finset.prod_insert hp_not_s]
      exact ⟨hp_cop_s.mul_dvd_of_dvd_of_dvd hp2_dvd hs_dvd, hp_cop_forced.mul_right hs_cop⟩
  rcases hprod_dvd_cop U (Finset.Subset.refl U) with ⟨hU_dvd, hU_cop⟩
  have hmul_dvd : ctx.forcedDiv * (∏ p ∈ U, p ^ 2) ∣ N :=
    hU_cop.mul_dvd_of_dvd_of_dvd (forcedDiv_dvd hctx) hU_dvd
  have hmul_le : ctx.forcedDiv * (∏ p ∈ U, p ^ 2) ≤ N := Nat.le_of_dvd h_qpn.1 hmul_dvd
  have hodd_le := oddSqProd_le_prod_sq r ctx.minPrime U hr hU_props
  exact le_trans (Nat.mul_le_mul_left ctx.forcedDiv hodd_le) hmul_le

/-- Generalized cofactor cardinality bound for `BranchCtx` with arbitrary `ctx.higherDivs`. -/
theorem ctx_cofactor_card_le_of_forcedDiv_bound {ctx : BranchCtx} {m0 N bound k : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hle : N ≤ bound)
    (hpfx : ctx.prefixProd = m0 ^ 2) (hhi_le : ctx.higherDivs.length ≤ k)
    (hbound : bound < ctx.forcedDiv * oddSqProd ctx.minPrime (k + 1 - ctx.higherDivs.length)) :
    (N / m0 ^ 2).primeFactors.card ≤ k := by
  by_contra hgt
  push Not at hgt
  set R := N / m0 ^ 2
  set U := N.primeFactors.filter fun p =>
    ¬ (p ∣ ctx.prefixProd) ∧ p ∉ ctx.higherDivs.map Prod.fst
  have hdvd : m0 ^ 2 ∣ N := hpfx ▸ hctx.prefix_dvd
  have hcop : (m0 ^ 2).Coprime R := by have h := hctx.prefix_coprime; rw [hpfx] at h; exact h
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hsub : R.primeFactors ⊆ (ctx.higherDivs.map Prod.fst).toFinset ∪ U := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_R := (Nat.mem_primeFactors.mp hp).2.1
    have hp_N : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right hp_dvd_R _, Nat.ne_of_gt h_qpn.1⟩
    have hp_not_pfx : ¬ (p ∣ ctx.prefixProd) := fun hdm => by
      rw [hpfx] at hdm
      exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hp_dvd_R)
    by_cases hmem : p ∈ ctx.higherDivs.map Prod.fst
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hmem)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_N, hp_not_pfx, hmem⟩)
  have hcard_le : R.primeFactors.card ≤ ctx.higherDivs.length + U.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (ctx.higherDivs.map Prod.fst).toFinset U
    have h3 : (ctx.higherDivs.map Prod.fst).toFinset.card ≤ ctx.higherDivs.length := by
      simpa using List.toFinset_card_le (ctx.higherDivs.map Prod.fst)
    omega
  have hr : k + 1 - ctx.higherDivs.length ≤ U.card := by omega
  have hN_ge := ctx_unassigned_oddSqProd_le h_qpn hctx hr
  omega

/-- Generalized total-`ω(N)` bound for `BranchCtx` with arbitrary `ctx.higherDivs`. -/
theorem ctx_omega_le_of_forcedDiv_bound {ctx : BranchCtx} {N bound k : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hle : N ≤ bound)
    (hass_le : ctx.exactVals.length + ctx.higherDivs.length ≤ k)
    (hbound : bound < ctx.forcedDiv * oddSqProd ctx.minPrime
      (k - (ctx.exactVals.length + ctx.higherDivs.length) + 1)) :
    N.primeFactors.card ≤ k := by
  by_contra hgt
  push Not at hgt
  set U := N.primeFactors.filter fun p =>
    ¬ (p ∣ ctx.prefixProd) ∧ p ∉ ctx.higherDivs.map Prod.fst
  have hsub : N.primeFactors ⊆
      (ctx.exactVals.map Prod.fst).toFinset ∪
        ((ctx.higherDivs.map Prod.fst).toFinset ∪ U) := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    by_cases hpfx : p ∣ ctx.prefixProd
    · rcases (hctx.prefix_prime_dvd p hp_prime).mp hpfx with ⟨e, he⟩
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, e), he, rfl⟩))
    · by_cases hhi : p ∈ ctx.higherDivs.map Prod.fst
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hhi))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpfx, hhi⟩))
  have hcard_le : N.primeFactors.card ≤ ctx.exactVals.length + ctx.higherDivs.length + U.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (ctx.exactVals.map Prod.fst).toFinset
      ((ctx.higherDivs.map Prod.fst).toFinset ∪ U)
    have h3 := Finset.card_union_le (ctx.higherDivs.map Prod.fst).toFinset U
    have h4 : (ctx.exactVals.map Prod.fst).toFinset.card ≤ ctx.exactVals.length := by
      simpa using List.toFinset_card_le (ctx.exactVals.map Prod.fst)
    have h5 : (ctx.higherDivs.map Prod.fst).toFinset.card ≤ ctx.higherDivs.length := by
      simpa using List.toFinset_card_le (ctx.higherDivs.map Prod.fst)
    omega
  have hr : k - (ctx.exactVals.length + ctx.higherDivs.length) + 1 ≤ U.card := by omega
  have hN_ge := ctx_unassigned_oddSqProd_le h_qpn hctx hr
  omega

end UALBF.Certificate.Soundness
