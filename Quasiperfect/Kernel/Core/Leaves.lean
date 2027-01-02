import Quasiperfect.Kernel.Core.Context
import Quasiperfect.Kernel.Core.CompressionLeaves
import Quasiperfect.Kernel.ReflectiveCertCore
/-!
# UALBF Pure-Kernel Certificate Core — Leaf Refutation Verifier

Zero-Mathlib executable leaf checker `checkLeaf` for `UALBF.Certificate.LeafReason`
and supporting modular/abundancy helpers.
-/

namespace UALBF.Certificate

/-- Shared abundancy-starvation / tail-bound cross-multiplication check. -/
def checkAbundancyStarvation (ctx : BranchCtx) (bound kMax : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.forcedDiv (oddSqProd m (Nat.add kMax 1))) &&
  let aNum := Nat.mul (Nat.mul ctx.sigmaPrefix (higherDivNum ctx.higherDivs)) (oddTailNum m kMax)
  let aDen := Nat.mul (Nat.mul ctx.prefixProd (higherDivDen ctx.higherDivs)) (oddTailDen m kMax)
  Nat.ble aNum (Nat.mul 2 aDen)

/-- Shared single-prime quadratic discriminant check. -/
def checkLastPrimeDiscriminant (ctx : BranchCtx) (bound : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  let m2 := Nat.mul m m
  ctx.higherDivs.isEmpty &&
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul m2 m2)) &&
  !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
  noSinglePrimeSquareSolution ctx bound m

/-- Check whether a residue `r` mod 5 is admissible for `σ(N) % 5`
    (`{1}` when `5 ∣ N`, otherwise `{1, 3, 4}`). -/
def isTargetMod5 (div5 : Bool) (r : Nat) : Bool :=
  cond div5 (Nat.beq r 1) (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4)

/-- Count special factors `(p, e) ∈ exactVals` (`p ≡ 1 (mod 4)` and `e` odd,
    i.e., `2e ≡ 2 (mod 4)`). -/
def countSpecialExact (xs : List (Nat × Nat)) : Nat :=
  xs.foldl
    (fun acc pe =>
      cond (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1) (Nat.add acc 1) acc)
    0

/-- Smallest natural number `≥ m` congruent to `1 (mod 4)`. -/
def nextMod4Eq1 (m : Nat) : Nat :=
  let r := Nat.mod m 4
  cond (Nat.beq r 1) m
    (cond (Nat.beq r 0) (Nat.add m 1)
      (cond (Nat.beq r 2) (Nat.add m 3) (Nat.add m 2)))

/-- Bounded check verifying no undecided prime `q ≥ q0` with `q ≡ 1 (mod 4)`
    satisfies `forcedDiv * q^2 ≤ bound`. -/
def noMod4Eq1PrimeFitsAux (ctx : BranchCtx) (bound forcedDiv q : Nat) : Nat → Bool
  | 0 => Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))
  | fuel' + 1 =>
    cond (Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))) true
      (cond (isPrimeBool q && !ctx.hasExactPrime q && !(ctx.excluded.any (fun r => Nat.beq r q)))
        false
        (noMod4Eq1PrimeFitsAux ctx bound forcedDiv (Nat.add q 4) fuel'))

/-- Bounded check verifying no undecided odd prime `q ≥ q0`
    satisfies `forcedDiv * q^2 ≤ bound`. -/
def noOddPrimeFitsAux (ctx : BranchCtx) (bound forcedDiv q : Nat) : Nat → Bool
  | 0 => Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))
  | fuel' + 1 =>
    cond (Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))) true
      (cond (isPrimeBool q && !ctx.hasExactPrime q && !(ctx.excluded.any (fun r => Nat.beq r q)))
        false
        (noOddPrimeFitsAux ctx bound forcedDiv (Nat.add q 2) fuel'))

/-- Check whether a leaf refutation is valid in the given branch context and bound. -/
def checkLeaf (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match reason with
  | .targetBound =>
    Nat.blt bound ctx.forcedDiv
  | .sieveMod8 p e q qCert =>
    ctx.hasExactVal p e &&
    isPrimeWithWitness q qCert &&
    !(Nat.beq q 2) &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) q) 0
  | .sieveMod3 p e =>
    ctx.hasExactVal p e &&
    ctx.primeDivides 3 &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) 3) 0
  | .sieveMod5 p e =>
    ctx.hasExactVal p e &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) 5) 0
  | .touchardMod24 zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        let sTotal := Nat.mul ctx.sigmaPrefix sigZ2
        !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19)
      | none => false
    | none =>
      (List.range 24).all fun r =>
        let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
        !(Nat.beq m 3) && !(Nat.beq m 19)
  | .touchardMod72 zWitness =>
    cond (ctx.primeDivides 3)
      (match ctx.fixedSuffix with
       | some z =>
         match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 72) 19)
         | none => false
       | none =>
         (List.range 72).all fun r =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 72) 19))
      (cond (ctx.excluded.any (fun p => Nat.beq p 3))
        (match ctx.fixedSuffix with
         | some z =>
           match sigmaSquareWithWitness z zWitness with
           | some sigZ2 =>
             !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 24) 3)
           | none => false
         | none =>
           (List.range 24).all fun r =>
             !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 24) 3))
        (match ctx.fixedSuffix with
         | some z =>
           match sigmaSquareWithWitness z zWitness with
           | some sigZ2 =>
             let sTotal := Nat.mul ctx.sigmaPrefix sigZ2
             !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19)
           | none => false
         | none =>
           (List.range 24).all fun r =>
             let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
             !(Nat.beq m 3) && !(Nat.beq m 19)))
  | .mod5Reachability zWitness =>
    let div5 := ctx.primeDivides 5
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        !(isTargetMod5 div5 (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 5))
      | none => false
    | none =>
      (List.range 5).all fun r =>
        !(isTargetMod5 div5 (Nat.mod (Nat.mul ctx.sigmaPrefix r) 5))
  | .specialFactorParity zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0)
        (match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 4) 3)
         | none => false)
    | none =>
      let q1 := nextMod4Eq1 (max 5 ctx.minPrime)
      ctx.higherDivs.all (fun pk => !(Nat.beq (Nat.mod pk.1 4) 1)) &&
      noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q1 64 &&
      Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0
  | .mod16Conservation zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (!(Nat.beq (Nat.mod ctx.sigmaPrefix 16) 3))
        (match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 16) 3)
         | none => false)
    | none =>
      !(Nat.beq (Nat.mod ctx.sigmaPrefix 16) 3) &&
      ((ctx.higherDivs.isEmpty &&
        noOddPrimeFitsAux ctx bound ctx.forcedDiv (nextOdd (max 3 ctx.minPrime)) 64) ||
       (Nat.beq (Nat.mod ctx.sigmaPrefix 4) 1 &&
        ctx.higherDivs.all (fun pk => !(Nat.beq (Nat.mod pk.1 4) 1)) &&
        noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv (nextMod4Eq1 (max 5 ctx.minPrime)) 64))
  | .prasadSunitha primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.excluded.any (fun p => Nat.beq p 3) &&
    ctx.excluded.any (fun p => Nat.beq p 5) &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .eulerCeiling =>
    let ps := ctx.assignedPrimes
    let (cNum, cDen) := ctx.eulerCeilingRat
    Nat.ble (Nat.mul (eulerProdDen ps) cNum) (Nat.mul (eulerProdNum ps) cDen)
  | .coprime3Omega8 primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.excluded.any (fun p => Nat.beq p 3) &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .div3Omega7 primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.primeDivides 3 &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .mod8ExpBound p e =>
    ctx.hasExactVal p e &&
    UALBF.QPN.ReflectiveCertCore.checkMod8Invalid p (Nat.mul 2 e)
  | .suffixCongruence =>
    match ctx.fixedSuffix with
    | some z =>
      Nat.blt 0 ctx.sigmaPrefix &&
      !(Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.mul z z) (Nat.mul 2 ctx.prefixProd)) 1)
          ctx.sigmaPrefix) 0)
    | none => false
  | .directCheck zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        let zz := Nat.mul z z
        let nVal := Nat.mul ctx.prefixProd zz
        let sVal := Nat.mul ctx.sigmaPrefix sigZ2
        !(Nat.beq sVal (Nat.add (Nat.mul 2 nVal) 1))
      | none => false
    | none => false
  | .abundancyOverflow =>
    Nat.blt (Nat.add (Nat.mul 2 ctx.prefixProd) 1) ctx.sigmaPrefix ||
    (!ctx.higherDivs.isEmpty && Nat.blt (Nat.mul 2 ctx.prefixProd) ctx.sigmaPrefix)
  | .abundancyStarvation kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .abundancyTailBound kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .prefixSigmaCoprime d =>
    Nat.blt 1 d &&
    Nat.beq (Nat.mod ctx.prefixProd d) 0 &&
    Nat.beq (Nat.mod ctx.sigmaPrefix d) 0
  | .lastPrimeDiscriminant =>
    checkLastPrimeDiscriminant ctx bound
  | .singlePrimeQuadratic =>
    checkLastPrimeDiscriminant ctx bound
  | .twoPrimeTerminal pMax =>
    let m := nextOdd ctx.minPrime
    let m2 := Nat.mul m m
    let pNext := Nat.add pMax 1
    let pNext2 := Nat.mul pNext pNext
    ctx.higherDivs.isEmpty &&
    Nat.ble 3 m &&
    Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul (Nat.mul m2 m2) m2)) &&
    Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul pNext2 pNext2)) &&
    !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
    noSinglePrimeSquareSolution ctx bound m &&
    cond (Nat.blt pMax m) true
      (checkTwoPrimeLoop ctx bound m pMax (Nat.add (Nat.div (Nat.sub pMax m) 2) 1))
  | .omegaCeiling primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    let m := Nat.sub components.length ctx.exactVals.length
    let ceilOk :=
      cond (Nat.blt 0 m)
        (Nat.ble
          (UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore m ctx.prefixProd ctx.sigmaPrefix)
          ctx.forcedDiv)
        (Nat.ble (UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore components.length) ctx.forcedDiv)
    Nat.blt (Nat.div bound ctx.forcedDiv) (Nat.mul pl1 pl1) &&
    ceilOk &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    ctx.higherDivs.all (fun pk => components.any (fun c => Nat.beq c pk.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .cofactorPowDvd p e zWitness =>
    ctx.hasExactVal p e &&
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        let sigP := sigmaPrimePow p (Nat.mul 2 e)
        let pPow := Nat.pow p (Nat.mul 2 e)
        (Nat.blt 0 sigP &&
         Nat.beq (Nat.mod ctx.sigmaPrefix sigP) 0 &&
         !(Nat.beq (Nat.mod (Nat.sub (Nat.add (Nat.mul (Nat.div ctx.sigmaPrefix sigP) sigZ2) p) 1) pPow) 0)) ||
        UALBF.QPN.ReflectiveCertCore.checkCofactorSqExceeds p (Nat.mul 2 e) bound
      | none =>
        UALBF.QPN.ReflectiveCertCore.checkCofactorSqExceeds p (Nat.mul 2 e) bound
    | none =>
      UALBF.QPN.ReflectiveCertCore.checkCofactorSqExceeds p (Nat.mul 2 e) bound
  | .compression leaf =>
    checkCtxCompressionLeaf ctx bound leaf
  | .unsound _ => false

/-- Check that every admissible suffix root `z ≤ zMax` appears in `zs`. -/
def allAdmissiblePresent (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Bool :=
  (List.range (Nat.add zMax 1)).all fun z =>
    cond (isAdmissibleSuffixRoot ctx z)
      (zs.any (fun z' => Nat.beq z' z))
      true

end UALBF.Certificate
