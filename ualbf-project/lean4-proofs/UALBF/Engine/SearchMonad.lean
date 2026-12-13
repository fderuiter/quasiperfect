import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Basic
import UALBF.Basic
import UALBF.Engine.SearchState
import UALBF.Engine.CyclotomicGraph
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.Coprime3Omega9Cert

namespace UALBF.Engine

abbrev SearchM := StateRefT SearchState IO

-- Suffix bound checks (Rule A)
def ruleA_pruning (target_bound : Nat) : SearchM Bool := do
  let s ← get
  return s.n_l > target_bound

-- Deep Divisibility chain checks (Rule B)
def ruleB_pruning : SearchM Bool := do
  let s ← get
  return s.sigma_factors.any (fun sf => s.factors.any (fun f => f.toNat == sf))

/--
  Rule A soundness for a bounded search.
  If the partial product `s.n_l` already exceeds `target_bound`, every positive
  extension `N` of it (every `N` with `s.n_l ∣ N`) also exceeds `target_bound`, so
  pruning the branch loses no candidate `N ≤ target_bound`. This says nothing about
  quasiperfect numbers above `target_bound`.
-/
@[ualbf_core_theorem]
theorem ruleA_safe (s : SearchState) (target_bound : Nat) (N : Nat)
    (h_prune : s.n_l > target_bound)
    (h_ext : s.n_l ∣ N)
    (h_pos : 0 < N) :
    target_bound < N :=
  Nat.lt_of_lt_of_le h_prune (Nat.le_of_dvd h_pos h_ext)

/--
  Rule B exclusion soundness for the search engine.
  If every prime in `s.factors` divides `N`, every prime in `s.sigma_factors` divides
  `σ(p^(2e))` for some exact-valued component `p^(2e) ‖ N`, and `ruleB_pruning` detects
  a collision between `s.sigma_factors` and `s.factors`, then `N` cannot be quasiperfect.
-/
@[ualbf_core_theorem]
theorem ruleB_exclusion_safe (s : SearchState) (N : ℕ)
    (h_qpn : IsQuasiperfect N)
    (h_factors : ∀ f ∈ s.factors.toList, f.toNat ∣ N)
    (h_sigma_factors : ∀ sf ∈ s.sigma_factors.toList,
      sf.Prime ∧ ∃ p e, p.Prime ∧ ExactValuation p (2 * e) N ∧ sf ∣ sigma (p ^ (2 * e)))
    (h_collision : s.sigma_factors.any (fun sf => s.factors.any (fun f => f.toNat == sf)) = true) :
    False := by
  rw [Array.any_eq_true] at h_collision
  obtain ⟨i, hi, h_inner⟩ := h_collision
  rw [Array.any_eq_true] at h_inner
  obtain ⟨j, hj, h_eq⟩ := h_inner
  have h_eq' : (s.factors[j]).toNat = s.sigma_factors[i] := beq_iff_eq.mp h_eq
  have hf_mem : s.factors[j] ∈ s.factors.toList := Array.getElem_mem_toList hj
  have hsf_mem : s.sigma_factors[i] ∈ s.sigma_factors.toList := Array.getElem_mem_toList hi
  have hsf_dvd_N : s.sigma_factors[i] ∣ N := by
    rw [← h_eq']
    exact h_factors _ hf_mem
  obtain ⟨hsf_prime, p, e, hp_prime, h_exact, hsf_dvd_sigma⟩ := h_sigma_factors _ hsf_mem
  exact UALBF.QPN.BasicProperties.qpn_exact_val_sigma_not_dvd
    h_qpn hp_prime hsf_prime h_exact hsf_dvd_sigma hsf_dvd_N

/--
  Prasad-Sunitha Search Tree Component Bounding Theorem.
  Proves that candidate integers constructed from a finite search component list
  cannot exceed the maximum factor count derived from the component list length,
  and therefore cannot yield a quasiperfect number when the component count is strictly
  less than the required Prasad-Sunitha bound.
-/
@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound {N : ℕ} {components : Finset ℕ} {bound : ℕ}
    (h_sub : N.primeFactors ⊆ components)
    (h_ps_bound : bound ≤ N.primeFactors.card) :
    bound ≤ components.card :=
  le_trans h_ps_bound (Finset.card_le_card h_sub)

/--
  Corollary connecting a quasiperfect candidate integer N coprime to 15
  and constructed from a component list to the Prasad-Sunitha bound (15).
-/
@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound h_qpn h_coprime)

/--
  Corollary connecting a quasiperfect candidate integer N coprime to 3
  and constructed from a component list to the 8-factor lower bound.
-/
@[ualbf_core_theorem]
theorem coprime_3_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound h_qpn h_coprime)

/--
  Corollary connecting any quasiperfect candidate integer N constructed from
  a component list to the unconditional 7-factor lower bound.
-/
@[ualbf_core_theorem]
theorem baseline_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (UALBF.QPN.PrasadSunitha.qpn_omega_bound h_qpn)

/--
  Corollary connecting a quasiperfect candidate integer N divisible by 5 and coprime to 3
  and constructed from a component list to the div-5-coprime-3 bound (8).
-/
@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_div_5_coprime_3 {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (h_div_5 : 5 ∈ N.primeFactors)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub
    (UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound h_qpn h_coprime h_div_5)

/--
  Corollary connecting any quasiperfect candidate integer N constructed from a component list
  to the unconditional Hagis & Cohen (1982) 7-factor lower bound.
-/
@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_hagis1982 {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS ≤ components.card :=
  prasad_sunitha_component_bound h_sub (UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound h_qpn)

def dfs_step : SearchM Unit := do
  let s ← get
  set s

@[export ualbf_search_monad_step]
def ualbf_search_monad_step_impl (_ctx : UInt64) : IO Unit :=
  return ()

end UALBF.Engine
