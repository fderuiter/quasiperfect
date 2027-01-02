import Quasiperfect.Kernel.EllipticTailCertCore
import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Zero-Mathlib Pure-Kernel Elliptic Infinite-Tail Branch Leaf Verifier

Re-exports the zero-Mathlib `EllipticTailCert` schema and checkers from
`Quasiperfect/Kernel/EllipticTailCertCore.lean` and provides polymorphic
`RefutationTree` branch leaf dispatch (`EllipticTailBranchLeaf`,
`checkEllipticTailBranchLeaf`) supporting:
- standard `LeafReason` leaves (`.core`)
- abundant prefix overflow (`.ellipticTailOverflow`)
- single-tree and sharded `.onePrimeRange` one-prime closures (`.ellipticTailOnePrime`,
  `.ellipticTailShardedOnePrime`)
- single-tree and sharded `.twoPrimePRange` / `.twoPrimeQRange` / `.twoPrimeSubcritical` /
  `.twoPrimeSupercritical` two-prime closures (`.ellipticTailTwoPrime`,
  `.ellipticTailShardedTwoPrime`, `.ellipticTailBundle`)
- both empty and non-empty `ctx.higherDivs` branch contexts.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate

/-! ### Part 4: Polymorphic `RefutationTree` Branch Leaf Dispatch -/

/-- Parameterized `RefutationTree` specialized to `EllipticTailCert` leaves. -/
abbrev EllipticTailTree := UALBF.Kernel.RefutationTree EllipticTailCert

/-- Polymorphic branch-tree leaf type combining standard `LeafReason` leaves with
    active-`BranchCtx` `EllipticTailCert` single-tree and sharded infinite-tail closures. -/
inductive EllipticTailBranchLeaf where
  | core (reason : LeafReason)
  | ellipticTailOverflow (cert : EllipticTailCert)
  | ellipticTailOnePrime (cert : EllipticTailCert)
  | ellipticTailTwoPrime (onePrimeCert twoPrimeCert : EllipticTailCert)
  | ellipticTailShardedOnePrime (m0 D : Nat) (m0Cert : FactorCert)
      (onePrimeCerts : List EllipticTailCert)
  | ellipticTailShardedTwoPrime (m0 D : Nat) (m0Cert : FactorCert)
      (onePrimeCerts twoPrimeCerts : List EllipticTailCert)
  | ellipticTailBundle (bundle : EllipticTailBundle)
  deriving Repr, BEq, Inhabited

/-- Polymorphic `RefutationTree` supporting both standard `LeafReason` leaves and
    active-`BranchCtx` elliptic tail closures. -/
abbrev EllipticTailBranchTree := UALBF.Kernel.RefutationTree EllipticTailBranchLeaf

/-- Construct an elliptic-tail one-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailLeaf (cert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailOnePrime cert)

/-- Construct an elliptic-tail overflow leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailOverflowLeaf (cert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailOverflow cert)

/-- Construct an elliptic-tail two-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailTwoPrimeLeaf (oneCert twoCert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailTwoPrime oneCert twoCert)

/-- Construct a sharded elliptic-tail one-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailShardedOnePrimeLeaf (m0 D : Nat) (m0Cert : FactorCert)
    (oneCerts : List EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailShardedOnePrime m0 D m0Cert oneCerts)

/-- Construct a sharded elliptic-tail two-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailShardedTwoPrimeLeaf (m0 D : Nat) (m0Cert : FactorCert)
    (oneCerts twoCerts : List EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailShardedTwoPrime m0 D m0Cert oneCerts twoCerts)

/-- Pure-kernel branch leaf verifier for `EllipticTailBranchLeaf` against `BranchCtx`,
    supporting both empty and non-empty `ctx.higherDivs` and sharded certificate lists. -/
def checkEllipticTailBranchLeaf : EllipticTailBranchLeaf → BranchCtx → Nat → Bool
  | .core reason, ctx, bound => checkLeaf reason ctx bound
  | .ellipticTailOverflow cert, ctx, _ =>
    match cert with
    | .onePrimeOverflow m0 D m0Cert =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq ctx.prefixProd m0sq)
        (cond (Nat.beq ctx.sigmaPrefix D)
          (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
            (checkEllipticTailCert (.onePrimeOverflow m0 D m0Cert))
            false)
          false)
        false
    | _ => false
  | .ellipticTailOnePrime cert, ctx, bound =>
    match cert with
    | .onePrimeFull m0 D m0Cert depth =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq ctx.prefixProd m0sq)
        (cond (Nat.beq ctx.sigmaPrefix D)
          (cond (Nat.ble ctx.higherDivs.length 1)
            (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
              (cond (Nat.blt bound (Nat.mul ctx.forcedDiv
                  (oddSqProd ctx.minPrime (Nat.sub 2 ctx.higherDivs.length))))
                (checkEllipticTailCert (.onePrimeFull m0 D m0Cert depth))
                false)
              false)
            false)
          false)
        false
    | _ => false
  | .ellipticTailTwoPrime oneCert twoCert, ctx, bound =>
    match oneCert, twoCert with
    | .onePrimeFull m0 D m0Cert depth1, .twoPrimeFull m0' D' m0Cert' pDepth qDepth =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq m0 m0')
        (cond (Nat.beq D D')
          (cond (Nat.beq ctx.prefixProd m0sq)
            (cond (Nat.beq ctx.sigmaPrefix D)
              (cond (Nat.ble ctx.higherDivs.length 2)
                (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
                  (cond (Nat.blt bound (Nat.mul ctx.forcedDiv
                      (oddSqProd ctx.minPrime (Nat.sub 3 ctx.higherDivs.length))))
                    (cond (checkEllipticTailCert (.onePrimeFull m0 D m0Cert depth1))
                      (checkEllipticTailCert (.twoPrimeFull m0' D' m0Cert' pDepth qDepth))
                      false)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false
    | _, _ => false
  | .ellipticTailShardedOnePrime m0 D m0Cert oneCerts, ctx, bound =>
    checkCtxEllipticTailBundle true ctx bound
      { m0 := m0, D := D, m0Cert := m0Cert, onePrimeCerts := oneCerts, twoPrimeCerts := [] }
  | .ellipticTailShardedTwoPrime m0 D m0Cert oneCerts twoCerts, ctx, bound =>
    !twoCerts.isEmpty &&
    checkCtxEllipticTailBundle true ctx bound
      { m0 := m0, D := D, m0Cert := m0Cert, onePrimeCerts := oneCerts, twoPrimeCerts := twoCerts }
  | .ellipticTailBundle b, ctx, bound =>
    checkCtxEllipticTailBundle true ctx bound b

end UALBF.Certificate.EllipticTailCert
