import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.CompressionCore
import Quasiperfect.Kernel.QuadFormNeg2CertCore
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Schema
/-!
# Unified Zero-Mathlib RefutationTree AST and LeafPlugin Dispatch

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`String`/`List`/`Option`)
certificate data types and executable dispatch helpers, with ZERO Mathlib imports
and ZERO `Lean.Data.Json` imports so kernel reduction via `rfl`/`decide` is fast
and deterministic.

Consolidates all ten formerly separate kernel certificate ASTs into one
`RefutationTree` inductive type with a modular `LeafPlugin` dispatch union:
1. `Schema.LeafReason` (bounded QPN proof-tree leaves),
2. `FarkasCert` (Farkas-dual LP refutation),
3. `LRATProof` (propositional RUP/LRAT refutation),
4. `QuadFormNeg2Cert` (quadratic form `x² + 2y²` refutation),
5. `StraddleTree` leaves (`straddleStarve`, `straddleOverflow`),
6. `SecondLargestTree` leaves (`secondLargestStarve`, `secondLargestOverflow`) + `pInterval`,
7. `HagisCohen` leaves (`hagisAbundant`, `hagisDeficient`, `hagisLastPrimeRange`,
   `hagisMultilinearResolve`, `hagisEulerCeiling`),
8. `Div3Omega8` leaves (`div3Leaf`, `div3LastPrimeRange`, `div3MultilinearResolve`,
   `div3AssumeNotFermatHighExp`),
9. `PrimeFloorEntry` tables (`primeFloorTable`),
10. Parameterized `SigmaSmoothness` range checks (`sigmaSmoothnessRange`),
11. `Div15Omega20` mod-24 quadratic bracket checks (`div15Omega20`).
-/

namespace UALBF.Kernel

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.QPN.ReflectiveCertCore

/-- Unified last-prime range witness covering both Hagis-Cohen (`P6Witness`)
    and `3 ∣ N ∧ ω(N) = 7` (`P7Witness`). -/
inductive LastPrimeWitness where
  | comp (d : Nat) : LastPrimeWitness
  | minExp : LastPrimeWitness
  | split2 : LastPrimeWitness
  | modM : LastPrimeWitness
  | disc (s : Nat) : LastPrimeWitness
  | oddSpecial : LastPrimeWitness
  deriving Repr, BEq

/-- Leaf refutation reasons for fixed-`ω(N)` prime-partition refutation trees
    (`Div3Omega8`). -/
inductive OmegaLeafReason where
  | abundant : OmegaLeafReason
  | abundancyStarvation (qs : List Nat) (T : Nat) : OmegaLeafReason
  | tailStarvation : OmegaLeafReason
  | mod8Exp (idx : Nat) : OmegaLeafReason
  | mod3Exp (idx : Nat) : OmegaLeafReason
  | minExpMod (idx : Nat) : OmegaLeafReason
  | cattaneoPrime (idx q : Nat) : OmegaLeafReason
  | coprime (idx q : Nat) : OmegaLeafReason
  | touchardMod24 : OmegaLeafReason
  | oddSpecialFactors : OmegaLeafReason
  | eulerCeiling : OmegaLeafReason
  | omegaCeiling : OmegaLeafReason
  | cofactorPowDvd (idx : Nat) : OmegaLeafReason
  deriving Repr, BEq

/-- Refutation candidate for a single odd integer `P ∈ [pLo, pHi]` inside a
    second-largest prime factor interval trap (`pInterval`). -/
inductive PCandidateNode (T : Type) where
  | composite (d : Nat) : PCandidateNode T
  | primeRefute (eP : Nat) (wits : List ExpWitness) (tree : T) : PCandidateNode T
  deriving Repr

/-- Modular leaf-plugin dispatch union integrating all ten refutation leaf families. -/
inductive LeafPlugin where
  /-- Bounded QPN proof-tree leaf (`UALBF.Certificate.LeafReason`). -/
  | schema (reason : UALBF.Certificate.LeafReason) : LeafPlugin
  /-- Farkas-dual LP refutation certificate (`UALBF.Certificate.FarkasLP.FarkasCert`). -/
  | farkas (cert : UALBF.Certificate.FarkasLP.FarkasCert) : LeafPlugin
  /-- Propositional LRAT refutation proof (`UALBF.Certificate.LRATBridge.LRATProof`). -/
  | lrat (db : UALBF.Certificate.LRATBridge.CNF)
      (proof : UALBF.Certificate.LRATBridge.LRATProof) : LeafPlugin
  /-- Quadratic form `x² + 2y²` refutation certificate (`QuadFormNeg2Cert`). -/
  | quadFormNeg2 (cert : UALBF.Certificate.QuadFormNeg2Cert.QuadFormNeg2Cert) : LeafPlugin
  /-- Elliptic / `ℤ[√(-2)]` infinite-tail refutation certificate (`EllipticTailCert`). -/
  | ellipticTail (cert : UALBF.Certificate.EllipticTailCert.EllipticTailCert) : LeafPlugin
  /-- Smoothness-straddle starvation leaf (`uNum / uDen ≤ 2`). -/
  | straddleStarve : LeafPlugin
  /-- Smoothness-straddle overflow leaf (`2 * lDen + 1 < lNum`). -/
  | straddleOverflow : LeafPlugin
  /-- Second-largest cofactor starvation leaf (`uNum / uDen ≤ 192 / 97`). -/
  | secondLargestStarve : LeafPlugin
  /-- Second-largest cofactor overflow leaf (`2 * lDen ≤ lNum`). -/
  | secondLargestOverflow : LeafPlugin
  /-- Hagis-Cohen abundancy overflow leaf. -/
  | hagisAbundant : LeafPlugin
  /-- Hagis-Cohen abundancy deficiency leaf. -/
  | hagisDeficient (qs : List Nat) (T : Nat) : LeafPlugin
  /-- Hagis-Cohen last-prime range check leaf. -/
  | hagisLastPrimeRange (lo hi : Nat) (wits : List (Nat × LastPrimeWitness)) : LeafPlugin
  /-- Hagis-Cohen multilinear lift resolution leaf. -/
  | hagisMultilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : LeafPlugin
  /-- Hagis-Cohen Euler-ceiling leaf. -/
  | hagisEulerCeiling (ceilNum ceilDen : Nat) : LeafPlugin
  /-- Fixed-omega (`3 ∣ N ∧ ω(N) = 7`) leaf reason. -/
  | div3Leaf (reason : OmegaLeafReason) : LeafPlugin
  /-- Fixed-omega last-prime range check leaf. -/
  | div3LastPrimeRange (lo hi : Nat) (wits : List (Nat × LastPrimeWitness)) : LeafPlugin
  /-- Fixed-omega multilinear lift resolution leaf. -/
  | div3MultilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : LeafPlugin
  /-- Fixed-omega Fermat high-exponent assumption leaf. -/
  | div3AssumeNotFermatHighExp : LeafPlugin
  /-- Certified prime-valuation floor table (`ValuationOrder.PrimeFloorEntry`). -/
  | primeFloorTable (entries : List UALBF.QPN.ValuationOrder.PrimeFloorEntry) : LeafPlugin
  /-- Parameterized `σ(p^(r - 1))` binary-tree odd range check (`SigmaSmoothness281.checkOddTree`). -/
  | sigmaSmoothnessRange (rs : List Nat) (lo depth : Nat) : LeafPlugin
  /-- `15 ∣ N, Ω(N) = 20` mod-24 quadratic bracket check (`Div15Omega20.checkDiv15Omega20`). -/
  | div15Omega20 (chk : UALBF.QPN.Div15Omega20.Div15Omega20Check) : LeafPlugin
  /-- Prefix-aware ω-ceiling leaf for entry-list `RefutationTree` verifiers. -/
  | omegaCeiling : LeafPlugin
  /-- Cofactor power-divisibility / partial-prefix quadratic leaf for entry-list `RefutationTree` verifiers. -/
  | cofactorPowDvd (idx : Nat) : LeafPlugin
  deriving Repr

/-- Unified zero-Mathlib refutation tree AST supporting exhaustive case splits,
    external shard references, and modular `LeafPlugin` dispatch. -/
inductive RefutationTree where
  /-- Terminal refutation leaf dispatched via `LeafPlugin`. -/
  | leaf (plugin : LeafPlugin) : RefutationTree
  /-- External shard reference resolved by sharded skeleton/bundle verifiers. -/
  | shardRef (shardId : String) : RefutationTree
  /-- Bounded QPN prime-power valuation split (`p ∤ N`, `p^(2e) ‖ N`, `p^(2e+2) ∣ N`). -/
  | splitPrimePower (p e : Nat) (notDiv exact higher : RefutationTree)
      (pCert : Option PrimalityCert := none) : RefutationTree
  /-- Bounded QPN minimum unassigned prime split. -/
  | splitMinPrime (pMax : Nat) (noMore : RefutationTree)
      (children : List (Nat × RefutationTree)) (tail : RefutationTree) : RefutationTree
  /-- Bounded QPN next-prime branch split. -/
  | branchNextPrime (pMax : Nat) (noMore : RefutationTree)
      (children : List (Nat × RefutationTree)) (tail : RefutationTree) : RefutationTree
  /-- Bounded QPN bipartition suffix split (`N_R = z^2`). -/
  | splitBipartition (zMax : Nat) (children : List (Nat × RefutationTree)) : RefutationTree
  /-- Exponent split with association-list gap witnesses (`v_p = e` vs `v_p ≥ eNext`). -/
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness))
      (cEq cGe : RefutationTree) : RefutationTree
  /-- Exponent split with positional gap witnesses (`SmoothnessStraddle` / `SecondLargest`). -/
  | splitExpGap (idx nextE : Nat) (gapWits : List ExpWitness)
      (loFixed hiGe : RefutationTree) : RefutationTree
  /-- Exponent floor lift without branching (`HagisCohen.liftExp`). -/
  | liftExp (idx eNext : Nat) (wits : List (Nat × ExpWitness))
      (c : RefutationTree) : RefutationTree
  /-- Next-prime enumeration branch with tail continuation (`HagisCohen` / `Div3Omega8`). -/
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × RefutationTree))
      (T : Nat) (cTail : RefutationTree) : RefutationTree
  /-- Wheel-sieve range sweep with BTree exception subtrees (`p5Sweep` / `twoPrimeSweep`). -/
  | sweepRange (ln ld un ud lo hi depth : Nat)
      (exceptions : BTree (Nat × List (Nat × ExpWitness) × RefutationTree)) : RefutationTree
  /-- Finite largest-prime interval trap (`SecondLargest.pInterval`). -/
  | pInterval (pCands : List (PCandidateNode RefutationTree)) : RefutationTree
  /-- Finite two-prime pair interval trap (`SecondLargest.p2Interval`). -/
  | p2Interval (p2Hi : Nat) (p2Cands : List (PCandidateNode RefutationTree)) : RefutationTree
  deriving Repr

instance : Inhabited RefutationTree :=
  ⟨.leaf (.schema (.unsound ""))⟩

/-- Pure-kernel checker for standalone context-free `LeafPlugin` variants. -/
def checkStandaloneLeafPlugin : LeafPlugin → Bool
  | .farkas cert =>
    UALBF.Certificate.FarkasLP.checkFarkasCert cert
  | .lrat db proof =>
    UALBF.Certificate.LRATBridge.checkLRAT db proof
  | .quadFormNeg2 cert =>
    UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert cert
  | .ellipticTail cert =>
    UALBF.Certificate.EllipticTailCert.checkEllipticTailCert cert
  | .primeFloorTable entries =>
    UALBF.QPN.ValuationOrder.checkFloorTable entries
  | .sigmaSmoothnessRange rs lo depth =>
    UALBF.QPN.SigmaSmoothness281.checkOddTree rs lo depth
  | .div15Omega20 chk =>
    UALBF.QPN.Div15Omega20.checkDiv15Omega20 chk
  | _ => false

/-- Convenience constructor wrapping any `UALBF.Certificate.LeafReason` as a `RefutationTree`. -/
abbrev RefutationTree.schemaLeaf (r : UALBF.Certificate.LeafReason) : RefutationTree :=
  .leaf (.schema r)

/-- Convenience constructor wrapping a `FarkasCert` as a `RefutationTree`. -/
abbrev RefutationTree.farkasLeaf (c : UALBF.Certificate.FarkasLP.FarkasCert) : RefutationTree :=
  .leaf (.farkas c)

/-- Convenience constructor wrapping an `LRATProof` as a `RefutationTree`. -/
abbrev RefutationTree.lratLeaf (db : UALBF.Certificate.LRATBridge.CNF)
    (proof : UALBF.Certificate.LRATBridge.LRATProof) : RefutationTree :=
  .leaf (.lrat db proof)

/-- Convenience constructor wrapping a `QuadFormNeg2Cert` as a `RefutationTree`. -/
abbrev RefutationTree.quadFormNeg2Leaf
    (c : UALBF.Certificate.QuadFormNeg2Cert.QuadFormNeg2Cert) : RefutationTree :=
  .leaf (.quadFormNeg2 c)

/-- Convenience constructor wrapping an `EllipticTailCert` as a `RefutationTree`. -/
abbrev RefutationTree.ellipticTailLeaf
    (c : UALBF.Certificate.EllipticTailCert.EllipticTailCert) : RefutationTree :=
  .leaf (.ellipticTail c)

/-- Convenience constructor wrapping a `PrimeFloorEntry` table as a `RefutationTree`. -/
abbrev RefutationTree.primeFloorTableLeaf
    (entries : List UALBF.QPN.ValuationOrder.PrimeFloorEntry) : RefutationTree :=
  .leaf (.primeFloorTable entries)

/-- Convenience constructor wrapping a parameterized `SigmaSmoothness` range check as a `RefutationTree`. -/
abbrev RefutationTree.sigmaSmoothnessLeaf (rs : List Nat) (lo depth : Nat) : RefutationTree :=
  .leaf (.sigmaSmoothnessRange rs lo depth)

/-- Convenience constructor wrapping a `Div15Omega20` check as a `RefutationTree`. -/
abbrev RefutationTree.div15Omega20Leaf
    (chk : UALBF.QPN.Div15Omega20.Div15Omega20Check) : RefutationTree :=
  .leaf (.div15Omega20 chk)

end UALBF.Kernel
