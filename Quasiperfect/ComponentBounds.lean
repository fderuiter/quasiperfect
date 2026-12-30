import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Quasiperfect.Basic
import Quasiperfect.PrasadSunitha

namespace UALBF.QPN.ComponentBounds

open UALBF.QPN.PrasadSunitha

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
  Parameterized corollary connecting a quasiperfect candidate integer N coprime to 15
  and constructed from a component list to the Prasad-Sunitha bound (16).
-/
theorem prasad_sunitha_component_bound_qpn_of_omega (h_omega : OmegaBoundsHyp)
    {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (qpn_coprime_15_omega_bound_of_cert h_omega h_qpn h_coprime)

/--
  Parameterized corollary connecting a quasiperfect candidate integer N coprime to 3
  and constructed from a component list to the 10-factor lower bound.
-/
theorem coprime_3_component_bound_qpn_of_omega (h_omega : OmegaBoundsHyp)
    {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (h_omega.cop3_ge10 h_qpn h_coprime)

/--
  Parameterized corollary connecting any quasiperfect candidate integer N constructed from
  a component list to the unconditional 7-factor lower bound.
-/
theorem baseline_component_bound_qpn_of_omega (h_omega : OmegaBoundsHyp)
    {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (qpn_omega_bound_of_cert h_omega h_qpn)

/--
  Parameterized corollary connecting a quasiperfect candidate integer N divisible by 5 and
  coprime to 3 and constructed from a component list to the div-5-coprime-3 bound (10).
-/
theorem prasad_sunitha_component_bound_div_5_coprime_3_of_omega (h_omega : OmegaBoundsHyp)
    {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (_h_div_5 : 5 ∈ N.primeFactors)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound h_sub (h_omega.cop3_ge10 h_qpn h_coprime)

/--
  Parameterized corollary connecting any quasiperfect candidate integer N constructed from
  a component list to the unconditional Hagis & Cohen (1982) 7-factor lower bound.
-/
theorem prasad_sunitha_component_bound_hagis1982_of_omega (h_omega : OmegaBoundsHyp)
    {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS ≤ components.card :=
  prasad_sunitha_component_bound h_sub (qpn_hagis1982_omega_bound_of_cert h_omega h_qpn)

end UALBF.QPN.ComponentBounds
