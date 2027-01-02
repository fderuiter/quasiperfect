import Quasiperfect.Kernel.Core.Context

/-!
# Zero-Mathlib `BranchCtx` Checkers for Shared Compression Leaves

Pure Lean 4 `Init` checkers bridging `BranchCtx` to `CompressionLeaf`:
- Typed `QPNLinearRow` justification (`checkCtxQPNRow`)
- `LRATCore` assumption clause justification (`checkCtxLit`, `checkCtxAssumptions`)
- Sharded `EllipticTailBundle` closure with optional non-empty `ctx.higherDivs`
  (`checkCtxEllipticTailBundle`)
- Combined `checkCtxCompressionLeaf` dispatched from `Core/Leaves.lean`
-/

namespace UALBF.Certificate

open NumberTheory.ReflectivePrimitives
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.Certificate.EllipticTailCert

/-- Check whether `ctx.exactVals` contains `(pa, e)` with `pb ∣ σ(pa^(2e))`. -/
def ctxHasCyclotomicExcl (ctx : BranchCtx) (pa pb : Nat) : Bool :=
  ctx.exactVals.any fun pe =>
    Nat.beq pe.1 pa && Nat.blt 1 pb &&
    Nat.beq (Nat.mod (sigmaPP pe.1 (Nat.mul 2 pe.2)) pb) 0

/-- Check whether `p` is guaranteed not to divide `N` under `ctx`. -/
def ctxPrimeExcluded (ctx : BranchCtx) (p : Nat) : Bool :=
  memNat p ctx.excluded ||
  (isPrimeSmall p && Nat.blt p ctx.minPrime &&
    !(ctx.hasExactPrime p) && !(ctx.hasAnyHigherPrime p))

/-- Pure-kernel justification checker for a `QPNLinearRow` under `BranchCtx` and `N ≤ bound`. -/
def checkCtxQPNRow (ctx : BranchCtx) (bound : Nat) (basis : List Nat) : QPNLinearRow → Bool
  | .abundancy tailPrime =>
    nodupNat basis &&
    basis.all (fun p => Nat.ble 2 p) &&
    Nat.ble 2 tailPrime &&
    ctx.exactVals.all (fun pe => memNat pe.1 basis) &&
    ctx.higherDivs.all (fun pk => memNat pk.1 basis) &&
    Nat.ble tailPrime ctx.minPrime
  | .cardinality k =>
    let assigned := Nat.add ctx.exactVals.length ctx.higherDivs.length
    nodupNat basis &&
    Nat.ble assigned k &&
    Nat.blt bound (Nat.mul ctx.forcedDiv
      (oddSqProd ctx.minPrime (Nat.add (Nat.sub k assigned) 1)))
  | .unitBound j =>
    Nat.blt j basis.length
  | .pairExclusion a b =>
    !(Nat.beq a b) &&
    match basis[a]?, basis[b]? with
    | some pa, some pb =>
      ctxPrimeExcluded ctx pa ||
      ctxPrimeExcluded ctx pb ||
      (isPrimeSmall pa && isPrimeSmall pb &&
        (ctxHasCyclotomicExcl ctx pa pb || ctxHasCyclotomicExcl ctx pb pa))
    | _, _ => false
  | .dischargingCut coeffs rhs =>
    checkDischargingCut basis coeffs rhs

/-- Pure-kernel literal justification checker under `BranchCtx`. -/
def checkCtxLit (ctx : BranchCtx) (atoms : List QPNAtom) (l : Lit) : Bool :=
  match atoms[l.var]? with
  | none => false
  | some atom =>
    if l.pos then
      match atom with
      | .primeDiv p => ctx.hasExactPrime p || ctx.hasAnyHigherPrime p
      | .exactVal p k =>
        ctx.exactVals.any (fun pe => Nat.beq pe.1 p && Nat.beq pe.2 k)
      | .valGe p k =>
        ctx.exactVals.any (fun pe => Nat.beq pe.1 p && Nat.ble k (Nat.mul 2 pe.2)) ||
        ctx.higherDivs.any (fun pk => Nat.beq pk.1 p && Nat.ble k pk.2)
      | .sigmaMod _ _ => false
      | .nMod _ _ => false
    else
      match atom with
      | .primeDiv p => ctxPrimeExcluded ctx p
      | .exactVal p k =>
        ctx.exactVals.any (fun pe => Nat.beq pe.1 p && !(Nat.beq pe.2 k)) ||
        ctx.higherDivs.any (fun pk => Nat.beq pk.1 p && Nat.blt (Nat.mul 2 k) pk.2)
      | .valGe p k =>
        ctx.exactVals.any (fun pe => Nat.beq pe.1 p && Nat.blt (Nat.mul 2 pe.2) k)
      | .sigmaMod _ _ => false
      | .nMod _ _ => false

/-- Check whether every assumption clause in `assumptions` has a literal forced true by `ctx`. -/
def checkCtxAssumptions (ctx : BranchCtx) (atoms : List QPNAtom)
    (assumptions : List Clause) : Bool :=
  assumptions.all (fun cl => cl.any (checkCtxLit ctx atoms))

/-- Pure-kernel sharded `EllipticTailBundle` checker under `BranchCtx` and `N ≤ bound`,
    supporting both empty and non-empty `ctx.higherDivs`. -/
def checkCtxEllipticTailBundle (useTable : Bool) (ctx : BranchCtx) (bound : Nat)
    (b : EllipticTailBundle) : Bool :=
  let m0sq := Nat.mul b.m0 b.m0
  let prefixOk :=
    Nat.beq ctx.prefixProd m0sq &&
    Nat.beq ctx.sigmaPrefix b.D &&
    checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
    !(Nat.beq b.D (Nat.add (Nat.mul 2 m0sq) 1))
  if !prefixOk then false
  else if b.twoPrimeCerts.isEmpty then
    match b.onePrimeCerts with
    | [.onePrimeOverflow m0' D' _] =>
      Nat.beq m0' b.m0 && Nat.beq D' b.D &&
      checkEllipticTailCert (.onePrimeOverflow m0' D' b.m0Cert)
    | _ =>
      Nat.ble ctx.higherDivs.length 1 &&
      Nat.blt bound (Nat.mul ctx.forcedDiv
        (oddSqProd ctx.minPrime (Nat.sub 2 ctx.higherDivs.length))) &&
      checkShardedOnePrimeClosure b.m0 b.D b.onePrimeCerts
  else
    Nat.ble ctx.higherDivs.length 2 &&
    Nat.blt bound (Nat.mul ctx.forcedDiv
      (oddSqProd ctx.minPrime (Nat.sub 3 ctx.higherDivs.length))) &&
    checkShardedOnePrimeClosure b.m0 b.D b.onePrimeCerts &&
    checkShardedTwoPrimeClosure useTable b.m0 b.D b.twoPrimeCerts

/-- Pure-kernel checker for `CompressionLeaf` against `BranchCtx` and `N ≤ bound`
    (pure Layer-2 modular floor for `LeafReason` so `checkLeaf_sound` needs no Layer-3 table). -/
def checkCtxCompressionLeaf (ctx : BranchCtx) (bound : Nat) : CompressionLeaf → Bool
  | .farkas fc =>
    checkQPNFarkasCert fc.basis fc.rows fc.multipliers &&
    fc.rows.all (checkCtxQPNRow ctx bound fc.basis)
  | .lrat lc =>
    checkQPNClauseRules lc.atoms lc.assumptions lc.cnf lc.rules &&
    checkLRAT lc.cnf lc.proof &&
    checkCtxAssumptions ctx lc.atoms lc.assumptions
  | .ellipticTail b =>
    checkCtxEllipticTailBundle false ctx bound b

end UALBF.Certificate
