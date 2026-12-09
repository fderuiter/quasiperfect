/-!
# UALBF Proof-Tree Certificate Schema

Inductive schema for standalone, machine-checkable proof-tree certificates
ruling out all quasiperfect numbers `N ≤ B`.

Every internal node partitions the remaining search space exhaustively:
- `splitPrimePower p e notDiv exact higher`: partitions odd perfect squares by
  prime-power exact valuation (`¬ (p ∣ N)`, `p^(2e) || N`, or `p^(2e+2) ∣ N`).
- `splitBipartition zMax children`: partitions remaining coprime odd-square suffixes
  `N_R = z^2` with `N_L * z^2 ≤ B` into explicit `UALBF.Bipartition` cases.

Every leaf node names a formally verified refutation rule (or `unsound`, which
the checker unconditionally rejects).
-/

namespace UALBF.Certificate

/-- Leaf refutation witnesses backed by proven Lean theorems.
    Any unproven or unsound pruning rule (e.g. `cdg_forced_cascade`,
    `ruleB_pruning`) is represented by `unsound` and unconditionally rejected. -/
inductive LeafReason where
  | targetBound
  | sieveMod8 (p e q : Nat)
  | sieveMod3 (p e : Nat)
  | sieveMod5 (p e : Nat)
  | touchardMod24
  | prasadSunitha (primeLimit : Nat) (components : List Nat)
  | eulerCeiling
  | coprime3Omega8 (primeLimit : Nat) (components : List Nat)
  | div3Omega7 (primeLimit : Nat) (components : List Nat)
  | mod8ExpBound (p e : Nat)
  | suffixCongruence
  | directCheck
  | abundancyOverflow
  | abundancyTailBound (kMax : Nat)
  | singlePrimeQuadratic
  | twoPrimeTerminal (pMax : Nat)
  | unsound (reason : String)
  deriving Repr, BEq, Inhabited

/-- Inductive proof-tree encoding exhaustive case splits and leaf refutations. -/
inductive CertTree where
  | leaf (reason : LeafReason)
  | splitPrimePower (p e : Nat) (notDiv : CertTree) (exact : CertTree) (higher : CertTree)
  | splitMinPrime (pMax : Nat) (noMore : CertTree) (children : List (Nat × CertTree)) (tail : CertTree)
  | splitBipartition (zMax : Nat) (children : List (Nat × CertTree))
  deriving Repr, BEq, Inhabited

/-- Top-level certificate artifact certifying `∀ N ≤ bound, ¬ IsQuasiperfect N`. -/
structure CertFile where
  bound : Nat
  tree : CertTree
  deriving Repr, BEq, Inhabited

end UALBF.Certificate
