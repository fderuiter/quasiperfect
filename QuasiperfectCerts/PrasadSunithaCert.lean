import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.ComponentBounds
import Quasiperfect.AbundancyBound
import Quasiperfect.LjunggrenBridge
import Quasiperfect.SigmaDiophantine
import Quasiperfect.Kernel.Soundness
import Quasiperfect.Kernel.PeriodicScreenVerifier
import QuasiperfectCerts.HagisCohenCert
import QuasiperfectCerts.Coprime3Omega10Cert
import QuasiperfectCerts.Coprime15Omega16Cert
import QuasiperfectCerts.Coprime21Omega12Cert
import QuasiperfectCerts.ValuationOrderCert

/-!
# Unconditional Certificate Instantiations for `OmegaBoundsHyp` and Dependent Core Theorems

Layer 3 module combining the pure-kernel `ω(N)` refutation certificates
(`HagisCohenCert`, `Coprime3Omega10Cert`, `Coprime15Omega16Cert`, `Coprime21Omega12Cert`)
and `ValuationOrderCert` to discharge `OmegaBoundsHyp` and instantiate all unconditional
`@[ualbf_core_theorem]` / `@[ualbf_manifest_bound]` theorems from `PrasadSunitha`,
`BaselineLowerBound`, `ComponentBounds`, `AbundancyBound`, `LjunggrenBridge`,
`SigmaDiophantine`, `Kernel.Soundness`, and `Kernel.PeriodicScreenVerifier` in their
exact original namespaces.
-/

namespace UALBF.QPN.PrasadSunitha

open UALBF

/-- Discharged `OmegaBoundsHyp` bundle combining the four Layer 3 pure-kernel `ω(N)`
    refutation certificates (`3 ∣ N → ω ≥ 7`, `gcd(N, 3) = 1 → ω ≥ 10`,
    `gcd(N, 15) = 1 → ω ≥ 16`, and `gcd(N, 21) = 1 → ω ≥ 12`). -/
theorem omegaBoundsHyp : OmegaBoundsHyp where
  div3_ge7 := fun h_qpn h3 => UALBF.QPN.HagisCohen.qpn_div_3_omega_bound h_qpn h3
  cop3_ge10 := fun h_qpn h_cop => UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 h_qpn h_cop
  cop15_ge16 := fun h_qpn h_cop => UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16 h_qpn h_cop
  cop21_ge12 := fun h_qpn h_cop => UALBF.QPN.HagisCohen.qpn_coprime_21_omega_ge_12 h_qpn h_cop

@[ualbf_core_theorem]
theorem qpn_coprime_15_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND ≤ N.primeFactors.card :=
  qpn_coprime_15_omega_bound_of_cert omegaBoundsHyp h_qpn h_coprime

@[ualbf_core_theorem]
theorem qpn_hagis1982_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS ≤ N.primeFactors.card :=
  qpn_hagis1982_omega_bound_of_cert omegaBoundsHyp h_qpn

@[ualbf_core_theorem]
theorem qpn_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND ≤ N.primeFactors.card :=
  qpn_omega_bound_of_cert omegaBoundsHyp h_qpn

@[ualbf_core_theorem]
theorem qpn_omega7_minFac_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    3 ∣ N ∧ N.minFac = 3 :=
  qpn_omega7_minFac_eq_3_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem qpn_omega7_p1_le_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    N.minFac ≤ 3 :=
  qpn_omega7_p1_le_3_of_cert omegaBoundsHyp h_qpn h_omega

@[ualbf_core_theorem]
theorem verify_prasad_sunitha {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND ≤ N.primeFactors.card :=
  qpn_coprime_15_omega_bound h_qpn h_coprime

end UALBF.QPN.PrasadSunitha

namespace UALBF.QPN.AnalyticalLowerBound

open UALBF UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional_sq {N : ℕ} (h_qpn : IsQuasiperfect N) :
    23520996524025 ≤ N :=
  qpn_lower_bound_unconditional_sq_of_omega omegaBoundsHyp h_qpn

@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    15285071557677427358507559514565648611799881 ≤ N :=
  qpn_lower_bound_coprime_15_sq_of_omega omegaBoundsHyp h_qpn h_coprime

end UALBF.QPN.AnalyticalLowerBound

namespace UALBF.QPN.ComponentBounds

open UALBF UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound_qpn_of_omega omegaBoundsHyp h_qpn h_coprime h_sub

@[ualbf_core_theorem]
theorem coprime_3_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  coprime_3_component_bound_qpn_of_omega omegaBoundsHyp h_qpn h_coprime h_sub

@[ualbf_core_theorem]
theorem baseline_component_bound_qpn {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND ≤ components.card :=
  baseline_component_bound_qpn_of_omega omegaBoundsHyp h_qpn h_sub

@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_div_5_coprime_3 {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1)
    (h_div_5 : 5 ∈ N.primeFactors)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ components.card :=
  prasad_sunitha_component_bound_div_5_coprime_3_of_omega omegaBoundsHyp h_qpn h_coprime h_div_5 h_sub

@[ualbf_core_theorem]
theorem prasad_sunitha_component_bound_hagis1982 {N : ℕ} {components : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_sub : N.primeFactors ⊆ components) :
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS ≤ components.card :=
  prasad_sunitha_component_bound_hagis1982_of_omega omegaBoundsHyp h_qpn h_sub

end UALBF.QPN.ComponentBounds

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.ValuationOrderCert

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem head_product_bound_mod_nine_one_or_seven_cert_ge7_251 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251)
    (h7 : 7 ∈ S → 4 ≤ N.factorization 7) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor
    improvedPrimeFloorTable_valid h_qpn hmod S hS_sub hS_range h7

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem head_product_bound_mod_nine_not_div_7_ge7_251 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h7 : ¬ (7 ∣ N))
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_not_div_7_ge7_251_of_floor
    improvedPrimeFloorTable_valid h_qpn hmod h7 S hS_sub hS_range

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem head_product_bound_mod_nine_div_19_ge7_251 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h19 : 19 ∣ N)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_div_19_ge7_251_of_floor
    improvedPrimeFloorTable_valid h_qpn hmod h19 S hS_sub hS_range

end UALBF.QPN.AbundancyBound

namespace UALBF.QPN.LjunggrenBridge

open UALBF NumberTheory.Arithmetic UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_card_odd_val_cattaneo_components_ge_six {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ S : Finset ℕ, S ⊆ N.primeFactors ∧ 6 ≤ S.card ∧
      ∀ p ∈ S, ∃ q : ℕ, q.Prime ∧
        q ∣ sigma (p ^ (N.factorization p)) ∧
        q ∣ 2 * N + 1 ∧
        Odd ((sigma (p ^ (N.factorization p))).factorization q) ∧
        (q % 8 = 1 ∨ q % 8 = 3) :=
  qpn_card_odd_val_cattaneo_components_ge_six_of_omega omegaBoundsHyp h_qpn

end UALBF.QPN.LjunggrenBridge

namespace UALBF.QPN.SigmaDiophantine

open UALBF NumberTheory.Arithmetic UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem qpn_sigma_prime_power_mod_48 {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_eq : sigma N = q ^ k) :
    ((q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3)) ∧ 7 ≤ k :=
  qpn_sigma_prime_power_mod_48_of_omega omegaBoundsHyp h_qpn hq h_eq

@[ualbf_core_theorem]
theorem qpn_sigma_prime_power_mod_1296 {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_eq : sigma N = q ^ k) :
    q ^ k % 1296 = 163 ∧
      (((q % 48 = 19 ∧ k % 4 = 1) ∨ (q % 48 = 43 ∧ k % 4 = 3)) ∧ 7 ≤ k) :=
  qpn_sigma_prime_power_mod_1296_of_omega omegaBoundsHyp h_qpn hq h_eq

end UALBF.QPN.SigmaDiophantine

namespace UALBF.Certificate.Soundness

open UALBF UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkCert_sound_of_omega omegaBoundsHyp tree bound h

@[ualbf_core_theorem]
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedCert_sound_of_omega omegaBoundsHyp root bound specs shards h

end UALBF.Certificate.Soundness

namespace UALBF.Kernel.PeriodicScreen

open UALBF UALBF.Certificate UALBF.Certificate.Soundness UALBF.QPN.PrasadSunitha

@[ualbf_core_theorem]
theorem checkCombinedScreenLeaf_sound (leaf : CombinedScreenLeaf) (ctx : BranchCtx) (bound N : ℕ)
    (hleaf : checkCombinedScreenLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False :=
  checkCombinedScreenLeaf_sound_of_cert omegaBoundsHyp leaf ctx bound N hleaf hctx hN_le h_qpn

@[ualbf_core_theorem]
theorem checkRefutationTree_combinedScreen_sound
    (tree : RefutationTree CombinedScreenLeaf) (bound : ℕ)
    (h : checkRefutationTree checkCombinedScreenLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_combinedScreen_sound_of_cert omegaBoundsHyp tree bound h

@[ualbf_core_theorem]
theorem checkShardedRefutationTree_combinedScreen_sound
    (root : RefutationTree CombinedScreenLeaf) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option (RefutationTree CombinedScreenLeaf))
    (h : checkShardedRefutationTree checkCombinedScreenLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_combinedScreen_sound_of_cert omegaBoundsHyp root bound specs shards h

end UALBF.Kernel.PeriodicScreen
