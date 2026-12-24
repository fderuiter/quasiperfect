import Quasiperfect.Kernel.Soundness.Tree
import Quasiperfect.Kernel.FarkasLP
import Quasiperfect.Kernel.LRATBridge
import Quasiperfect.Kernel.QuadFormNeg2CertVerifier
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.ValuationOrderCert
import Quasiperfect.Kernel.SigmaSmoothnessVerifier
import Quasiperfect.Kernel.Div15Omega20Verifier
/-!
# Unified RefutationTree and LeafPlugin Soundness

Exports the unified compositional soundness theorems for `UALBF.Kernel.RefutationTree`:
- `checkRefutationTree_sound`: monolithic tree soundness parameterized by any sound
  `LeafPlugin` verifier;
- `checkShardedRefutationTree_sound`: multi-level sharded soundness parameterized by
  any sound `LeafPlugin` verifier;
- Concrete soundness bridges for every standalone `LeafPlugin` variant
  (`schema`, `farkas`, `lrat`, `quadFormNeg2`, `primeFloorTable`, `sigmaSmoothnessRange`,
  `div15Omega20`).

The specialized tree verifiers (`HagisCohenVerifier`, `Div3Omega8Verifier`,
`SmoothnessStraddleVerifier`, `SecondLargestVerifier`) also operate directly on
`UALBF.Kernel.RefutationTree` with their corresponding `LeafPlugin` variants.
-/

namespace UALBF.Kernel

open UALBF UALBF.Certificate UALBF.Certificate.Soundness

/-! ## Unified Monolithic and Sharded RefutationTree Soundness -/

/-- **Unified Monolithic RefutationTree Soundness**:
    Given any sound `LeafPlugin` verifier `checkPlugin`, if `checkRefutationTree`
    accepts `tree` for `bound`, then no quasiperfect number `N ≤ bound` exists. -/
@[ualbf_core_theorem]
theorem checkRefutationTree_sound
    (checkPlugin : LeafPlugin → BranchCtx → Nat → Bool)
    (hplugin : ∀ plugin ctx bound N, checkPlugin plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (tree : RefutationTree) (bound : Nat)
    (h : checkRefutationTree checkPlugin tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound_gen checkPlugin hplugin tree bound h

/-- **Unified Sharded RefutationTree Soundness**:
    Given any sound `LeafPlugin` verifier `checkPlugin`, if `checkShardedRefutationTree`
    accepts a root skeleton and multi-level shard bundle for `bound`, then no
    quasiperfect number `N ≤ bound` exists. -/
@[ualbf_core_theorem]
theorem checkShardedRefutationTree_sound
    (checkPlugin : LeafPlugin → BranchCtx → Nat → Bool)
    (hplugin : ∀ plugin ctx bound N, checkPlugin plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (root : RefutationTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option RefutationTree)
    (h : checkShardedRefutationTree checkPlugin root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound_gen checkPlugin hplugin root bound specs shards h

/-! ## Concrete `LeafPlugin` Soundness Bridges -/

/-- Soundness bridge for the `.schema` leaf plugin (`UALBF.Certificate.LeafReason`). -/
theorem checkSchemaLeafPlugin_bridge (plugin : LeafPlugin) (ctx : BranchCtx) (bound N : Nat)
    (h : checkSchemaLeafPlugin plugin ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False :=
  checkSchemaLeafPlugin_sound plugin ctx bound N h hctx hN_le h_qpn

/-- Soundness bridge for the `.farkas` leaf plugin (`FarkasCert`). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_farkas_sound
    (cert : UALBF.Certificate.FarkasLP.FarkasCert)
    (h : checkStandaloneLeafPlugin (.farkas cert) = true)
    (x : Nat → ℝ)
    (hx_nonneg : ∀ j, 0 ≤ x j)
    (hsat : ∀ c ∈ cert.constraints, UALBF.Certificate.FarkasLP.ConstraintSatisfied c x) :
    False :=
  UALBF.Certificate.FarkasLP.checkFarkasCert_sound cert h x hx_nonneg hsat

/-- Soundness bridge for the `.lrat` leaf plugin (propositional unsatisfiability). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_lrat_sound
    (db : UALBF.Certificate.LRATBridge.CNF)
    (proof : UALBF.Certificate.LRATBridge.LRATProof)
    (h : checkStandaloneLeafPlugin (.lrat db proof) = true)
    (val : Nat → Bool) :
    UALBF.Certificate.LRATBridge.CNF.eval val db = false :=
  UALBF.Certificate.LRATBridge.checkLRAT_sound h val

/-- Soundness bridge for the `.lrat` leaf plugin specialized to QPN refutations. -/
theorem checkStandaloneLeafPlugin_lrat_qpn_sound {N : ℕ}
    (atoms : List UALBF.Certificate.LRATBridge.QPNAtom)
    (db : UALBF.Certificate.LRATBridge.CNF)
    (proof : UALBF.Certificate.LRATBridge.LRATProof)
    (h : checkStandaloneLeafPlugin (.lrat db proof) = true)
    (hsound : IsQuasiperfect N →
      ∀ entry ∈ db, UALBF.Certificate.LRATBridge.ClauseHolds N atoms entry.2) :
    ¬ IsQuasiperfect N :=
  UALBF.Certificate.LRATBridge.lrat_qpn_refutation_sound atoms db proof h hsound

/-- Soundness bridge for the `.quadFormNeg2` leaf plugin (local obstruction). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_quadFormNeg2_obstruction_sound
    {m0 D q : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    {qCert : UALBF.Certificate.QuadFormNeg2Cert.PrimeCert}
    (h : checkStandaloneLeafPlugin
      (.quadFormNeg2 (.mod8Obstruction m0 D m0Cert q qCert)) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) → False :=
  UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_obstruction_sound h

/-- Soundness bridge for the `.quadFormNeg2` leaf plugin (coprimality obstruction). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_quadFormNeg2_coprime_obstruction_sound
    {m0 D p : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    {pCert : UALBF.Certificate.QuadFormNeg2Cert.PrimeCert}
    (h : checkStandaloneLeafPlugin
      (.quadFormNeg2 (.coprimeObstruction m0 D m0Cert p pCert)) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) → False :=
  UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_coprime_obstruction_sound h

/-- Soundness bridge for the `.quadFormNeg2` leaf plugin (CRT lower bound). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_quadFormNeg2_lower_bound_sound
    {m0 D rMin m0Inv : ℕ} {m0Cert dCert : NumberTheory.PrimalityCert.FactorCert}
    {localRoots residues : List ℕ}
    (h : checkStandaloneLeafPlugin
      (.quadFormNeg2 (.crtLowerBound m0 D rMin m0Cert dCert localRoots m0Inv residues)) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) →
      m0 ^ 2 * rMin ^ 2 ≤ n :=
  UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_lower_bound_sound h

/-- Soundness bridge for the `.ellipticTail` leaf plugin (abundant prefix overflow). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_ellipticTail_onePrimeOverflow_sound
    {m0 D : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    (h : checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeOverflow m0 D m0Cert)) = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) :=
  UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeOverflow_sound h

/-- Soundness bridge for the `.ellipticTail` leaf plugin (sharded one-prime range sweep). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
    {m0 D lo depth : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    (h : checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeRange m0 D m0Cert lo depth)) = true) :
    ∀ p a : ℕ, p.Prime → lo ≤ p → p < lo + 2 * 2 ^ depth → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) :=
  UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeRange_sound h

/-- Soundness bridge for the `.ellipticTail` leaf plugin (full one-prime tail closure). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_ellipticTail_onePrimeFull_sound
    {m0 D depth : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    (h : checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeFull m0 D m0Cert depth)) = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) :=
  UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeFull_sound h

/-- Soundness bridge for the `.ellipticTail` leaf plugin (sub-critical two-prime closure). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_ellipticTail_twoPrimeSubcritical_sound
    {m0 D p qMin : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    {pCert : NumberTheory.PrimalityCert.PrimalityCert}
    (h : checkStandaloneLeafPlugin
      (.ellipticTail (.twoPrimeSubcritical m0 D p m0Cert pCert qMin)) = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → qMin ≤ q → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_twoPrimeSubcritical_sound h

/-- Soundness bridge for the `.primeFloorTable` leaf plugin (`ValuationOrder.PrimeFloorEntry`). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_primeFloorTable_sound
    (entries : List UALBF.QPN.ValuationOrder.PrimeFloorEntry)
    (h : checkStandaloneLeafPlugin (.primeFloorTable entries) = true) :
    ∀ e ∈ entries, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p :=
  UALBF.QPN.ValuationOrderCert.checkFloorTable_sound entries h

/-- Soundness bridge for the parameterized `.sigmaSmoothnessRange` leaf plugin
    (`checkOddTree rs lo depth`). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_sigmaSmoothnessRange_sound
    {rs : List ℕ} {lo depth : ℕ}
    (hrs_sub : ∀ r ∈ rs, r ∈ UALBF.QPN.SigmaSmoothness281.R281)
    (h_lo_ge3 : 3 ≤ lo)
    (h_lo_odd : lo % 2 = 1)
    (h : checkStandaloneLeafPlugin (.sigmaSmoothnessRange rs lo depth) = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : lo ≤ p) (hp_lt : p < lo + 2 * 2 ^ depth)
    (hr : r ∈ rs)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors,
      q ∈ UALBF.QPN.SigmaSmoothness281.DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  UALBF.QPN.SigmaSmoothness281Verifier.checkOddTree_range_sound
    hrs_sub h_lo_ge3 h_lo_odd h hp hp_ge hp_lt hr h_smooth

/-- Soundness bridge connecting the parameterized `.sigmaSmoothnessRange` leaf plugin
    certificates to the full `B = 281` small-prime classification below `P_cut_281 r`. -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_sigmaSmoothness281_sound
    (h_t1_small :
      (UALBF.QPN.SigmaSmoothness281.checkOddCandidate UALBF.QPN.SigmaSmoothness281.R281 3 &&
       UALBF.QPN.SigmaSmoothness281.checkOddCandidate UALBF.QPN.SigmaSmoothness281.R281 5 &&
       UALBF.QPN.SigmaSmoothness281.checkOddCandidate UALBF.QPN.SigmaSmoothness281.R281 7 &&
       UALBF.QPN.SigmaSmoothness281.checkOddCandidate UALBF.QPN.SigmaSmoothness281.R281 11 &&
       UALBF.QPN.SigmaSmoothness281.checkOddCandidate UALBF.QPN.SigmaSmoothness281.R281 13) = true)
    (h_t1_hi0 : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281 17 11) = true)
    (h_t1_rest1 : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281 4099 11) = true)
    (h_t1_rest2 : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281 8195 12) = true)
    (h_t1_rest3 : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281 16387 13) = true)
    (h_t1_rest4 : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281 32771 14) = true)
    (h_t2a : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281_mid 65539 15) = true)
    (h_t2b : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281_mid 131075 16) = true)
    (h_t3a : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281_high 262147 17) = true)
    (h_t3b : checkStandaloneLeafPlugin
      (.sigmaSmoothnessRange UALBF.QPN.SigmaSmoothness281.R281_high 524291 18) = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < UALBF.QPN.SigmaSmoothness281.P_cut_281 r)
    (hr : r ∈ UALBF.QPN.SigmaSmoothness281.R281)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors,
      q ∈ UALBF.QPN.SigmaSmoothness281.DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  UALBF.QPN.SigmaSmoothness281Verifier.sigma_smoothness_281_small_primes_of_cert
    h_t1_small h_t1_hi0 h_t1_rest1 h_t1_rest2 h_t1_rest3 h_t1_rest4
    h_t2a h_t2b h_t3a h_t3b hp hp_ge hp_lt hr h_smooth

/-- Soundness bridge for the `.div15Omega20` leaf plugin (`checkDiv15Omega20 .full`). -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_div15Omega20_sound
    (h : checkStandaloneLeafPlugin (.div15Omega20 .full) = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False :=
  UALBF.QPN.Div15Omega20.qpn_div15_omega20_refuted_of_cert
    h h_qpn h3 h5 hcard hv3 hv5 hv_rest

/-- Soundness bridge for the `.div15Omega20 (.omegaCeiling es rem)` leaf plugin. -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_div15Omega20_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h : checkStandaloneLeafPlugin (.div15Omega20 (.omegaCeiling es rem)) = true)
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem) :
    False :=
  UALBF.QPN.Div15Omega20.checkDiv15Omega20_omegaCeiling_sound h_qpn hv hrem h

/-- Soundness bridge for the `.div15Omega20 (.cofactorPowDvd es rem idx)` leaf plugin. -/
@[ualbf_core_theorem]
theorem checkStandaloneLeafPlugin_div15Omega20_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h : checkStandaloneLeafPlugin (.div15Omega20 (.cofactorPowDvd es rem idx)) = true)
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem) :
    False :=
  UALBF.QPN.Div15Omega20.checkDiv15Omega20_cofactorPowDvd_sound h_qpn hv hrem h

end UALBF.Kernel
