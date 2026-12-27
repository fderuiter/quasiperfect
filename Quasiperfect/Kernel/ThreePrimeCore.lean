import Quasiperfect.Kernel.SecondLargestCore
/-!
# Zero-Mathlib Pure-Kernel Two-Prime Sweep & Three-Prime Reflective Core

Self-contained pure Lean 4 `Init` certificate AST and executable verifiers (zero Mathlib /
zero `Lean.Data.Json`) extending `SecondLargestCore` with:
1. Mod-30 wheel-sweep support (`.sweepRange`) for 2-prime cofactor trees (`checkTwoPrimeTree`),
2. 3-prime triple interval trapping (`ThreePrimeTree.p3Interval`, `checkP3Candidate`,
   `checkP3Interval`, `checkThreePrimeTree`), and
3. Generic multi-prime DFS drivers (`checkCustomMPDFS`, `checkTwoPrimeSweepBound`,
   `checkThreePrimeBound`) that avoid modifying upstream `RefutationTree` or `SecondLargestCore`.
-/

namespace UALBF.QPN.SecondLargest

open UALBF.QPN.SmoothnessStraddle

/-- Point checker for mod-30 wheel-sweep over `P2 ∈ [lo, hi]` inside `checkTwoPrimeTree`. -/
def checkP2SweepPt (lN lD uN uD : Nat) (has3 : Bool) (chosen : List Nat) (entries : List Entry)
    (fuel lo hi : Nat) (exceptions : BTree (Nat × List (Nat × ExpWitness) × SecondLargestTree))
    (x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (cond (NumberTheory.ReflectivePrimitives.isSmallComp x) true
        (let x2 := Nat.mul x x
         let s2 := Nat.add (Nat.add x2 x) 1
         let l5d := Nat.mul lD x2
         cond (UALBF.QPN.ReflectiveCertCore.checkRangeLU
           (Nat.mul lN s2) l5d (Nat.mul uN x) (Nat.mul uD (Nat.sub x 1)) (Nat.mul l5d x2) x) true
           (match lookupBTree x exceptions with
            | none => false
            | some (0, (d, _) :: _, _) => Nat.blt 1 d && Nat.blt d x && Nat.beq (Nat.mod x d) 0
            | some (eP2, wits, sub) =>
              checkP2Candidate has3 chosen entries fuel x (.primeRefute eP2 (wits.map Prod.snd) sub)))))

/-- Pure-kernel 2-prime checker (`strippedCount = 2`), supporting `.p2Interval` and `.sweepRange`. -/
def checkTwoPrimeTree (p2Min starveNum starveDen : Nat) (has3 : Bool)
    (chosen : List Nat) (entries : List Entry) : Nat → SecondLargestTree → Bool
  | 0, _ => false
  | _ + 1, .leaf .secondLargestStarve =>
    Nat.ble (Nat.mul starveDen (uNumOf entries)) (Nat.mul starveNum (uDenOf entries))
  | _ + 1, .leaf .secondLargestOverflow =>
    Nat.ble (Nat.mul 2 (lDenOf entries)) (lNumOf entries)
  | _ + 1, .leaf .omegaCeiling =>
    UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries entries 2
  | _ + 1, .leaf (.cofactorPowDvd idx) =>
    UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries entries 2 idx
  | fuel + 1, .p2Interval p2Hi p2Cands =>
    let uN := uNumOf entries; let uD := uDenOf entries
    let startOdd := cond (Nat.beq (Nat.mod p2Min 2) 0) (Nat.add p2Min 1) p2Min
    Nat.blt 0 p2Hi &&
    Nat.ble (Nat.mul uN (Nat.mul (Nat.add p2Hi 1) (Nat.add p2Hi 3)))
      (Nat.mul 2 (Nat.mul uD (Nat.mul p2Hi (Nat.add p2Hi 2)))) &&
    checkP2Interval has3 chosen entries fuel startOdd p2Hi p2Cands
  | fuel + 1, .sweepRange _ _ _ _ lo hi depth exceptions =>
    let lN := lNumOf entries; let lD := lDenOf entries
    let uN := uNumOf entries; let uD := uDenOf entries
    let base0 := Nat.mul 30 (Nat.div lo 30)
    let lo1 := Nat.sub lo 1
    let loOk := Nat.ble lo p2Min ||
      Nat.blt (Nat.mul (Nat.mul 2 lD) (Nat.mul lo1 lo1))
        (Nat.mul lN (Nat.add (Nat.add (Nat.mul lo1 lo1) lo1) 1))
    Nat.ble 7 lo && loOk && Nat.blt 0 hi &&
    Nat.ble (Nat.mul uN (Nat.mul (Nat.add hi 1) (Nat.add hi 3)))
      (Nat.mul 2 (Nat.mul uD (Nat.mul hi (Nat.add hi 2)))) &&
    Nat.blt hi (Nat.add base0 (Nat.mul 30 (Nat.shiftLeft 1 depth))) &&
    UALBF.QPN.ReflectiveCertCore.sweepWheel
      (checkP2SweepPt lN lD uN uD has3 chosen entries fuel lo hi exceptions) hi depth base0
  | fuel + 1, .splitExpGap idx nextE gapWits loFixed hiGe =>
    match getEntry? idx entries with
    | none => false
    | some ent =>
      cond ent.fixed false
        (Nat.blt ent.e nextE &&
         checkExpGap has3 chosen ent.p (Nat.add ent.e 2) nextE gapWits &&
         checkTwoPrimeTree p2Min starveNum starveDen has3 chosen (updateEntry idx ent.e true entries) fuel loFixed &&
         checkTwoPrimeTree p2Min starveNum starveDen has3 chosen (updateEntry idx nextE false entries) fuel hiGe)
  | _ + 1, _ => false

/-- Pure-`Init` refutation tree for three-prime stripped cofactors (`P3 < P2 < P1`),
    delegating `.p3Interval` prime candidates directly to `SecondLargestTree`. -/
inductive ThreePrimeTree where
  | starve : ThreePrimeTree
  | overflow : ThreePrimeTree
  | omegaCeiling : ThreePrimeTree
  | cofactorPowDvd (idx : Nat) : ThreePrimeTree
  | splitExpGap (idx nextE : Nat) (gapWits : List ExpWitness)
      (loFixed hiGe : ThreePrimeTree) : ThreePrimeTree
  | p3Interval (p3Hi : Nat) (p3Cands : List PCandidateCert) : ThreePrimeTree
  deriving Repr

/-- Leaf certificate for a three-prime stripped cofactor subset. -/
structure ThreePrimeSubsetCert where
  initExps : List (Nat × List ExpWitness)
  tree : ThreePrimeTree
  deriving Repr

/-- Verifies a refutation certificate for a single odd integer `P3` inside `.p3Interval`. -/
def checkP3Candidate (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat)
    (P3 : Nat) : PCandidateCert → Bool
  | .composite d => Nat.blt 1 d && Nat.blt d P3 && Nat.beq (Nat.mod P3 d) 0
  | .primeRefute eP3 wits subTree =>
    let baseE := minExpFor has3 P3; let allPrimes := P3 :: chosen
    let p2MinInner := Nat.add P3 2
    Nat.ble baseE eP3 && checkExpGap has3 allPrimes P3 baseE eP3 wits &&
    checkTwoPrimeTree p2MinInner (Nat.mul 2 (Nat.mul (Nat.add P3 1) (Nat.add P3 3)))
      (Nat.mul p2MinInner (Nat.add P3 4)) has3 allPrimes
      ({ p := P3, e := eP3, fixed := false } :: entries) fuel subTree

/-- Verifies odd integers `cur, cur + 2, ..., ≤ p3Hi` for a 3-prime triple interval trap. -/
def checkP3Interval (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    Nat → Nat → List PCandidateCert → Bool
  | cur, p3Hi, [] => Nat.blt p3Hi cur
  | cur, p3Hi, c :: cs =>
    Nat.ble cur p3Hi && checkP3Candidate has3 chosen entries fuel cur c &&
    checkP3Interval has3 chosen entries fuel (Nat.add cur 2) p3Hi cs

/-- Pure-kernel 3-prime checker (`strippedCount = 3`), supporting `.p3Interval`. -/
def checkThreePrimeTree (p3Min starveNum starveDen : Nat) (has3 : Bool)
    (chosen : List Nat) (entries : List Entry) : Nat → ThreePrimeTree → Bool
  | 0, _ => false
  | _ + 1, .starve =>
    Nat.ble (Nat.mul starveDen (uNumOf entries)) (Nat.mul starveNum (uDenOf entries))
  | _ + 1, .overflow =>
    Nat.ble (Nat.mul 2 (lDenOf entries)) (lNumOf entries)
  | _ + 1, .omegaCeiling =>
    UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries entries 3
  | _ + 1, .cofactorPowDvd idx =>
    UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries entries 3 idx
  | fuel + 1, .p3Interval p3Hi p3Cands =>
    let uN := uNumOf entries
    let uD := uDenOf entries
    let startOdd := cond (Nat.beq (Nat.mod p3Min 2) 0) (Nat.add p3Min 1) p3Min
    Nat.blt 0 p3Hi &&
    Nat.ble (Nat.mul uN (Nat.mul (Nat.add p3Hi 1) (Nat.mul (Nat.add p3Hi 3) (Nat.add p3Hi 5))))
      (Nat.mul 2 (Nat.mul uD (Nat.mul p3Hi (Nat.mul (Nat.add p3Hi 2) (Nat.add p3Hi 4))))) &&
    checkP3Interval has3 chosen entries fuel startOdd p3Hi p3Cands
  | fuel + 1, .splitExpGap idx nextE gapWits loFixed hiGe =>
    match getEntry? idx entries with
    | none => false
    | some ent =>
      cond ent.fixed false
        (Nat.blt ent.e nextE &&
         checkExpGap has3 chosen ent.p (Nat.add ent.e 2) nextE gapWits &&
         checkThreePrimeTree p3Min starveNum starveDen has3 chosen (updateEntry idx ent.e true entries) fuel loFixed &&
         checkThreePrimeTree p3Min starveNum starveDen has3 chosen (updateEntry idx nextE false entries) fuel hiGe)

/-- Verifies a leaf certificate with custom initial exponents and tree checker. -/
def checkCustomSubset {α : Type} (getInitExps : α → List (Nat × List ExpWitness))
    (checkTree : Bool → List Nat → List Entry → Nat → α → Bool)
    (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat) (sc : α) : Bool :=
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen (getInitExps sc) with
  | none => false
  | some entries => checkTree has3 chosen entries fuel sc

/-- Generic pure-kernel multi-prime subset DFS parameterized by the leaf certificate type. -/
def checkCustomMPDFS {α : Type} (getInitExps : α → List (Nat × List ExpWitness))
    (checkTree : Bool → List Nat → List Entry → Nat → α → Bool)
    (strippedCount p1Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (certs : BTree α) (fuel : Nat) :
    List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
      count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && Nat.blt 3 p1Min && (match rest with | [] => true | p :: _ => Nat.blt 3 p)
    let no5 := !has5 && Nat.blt 5 p1Min && (match rest with | [] => true | p :: _ => Nat.blt 5 p)
    let no7 := !has7 && Nat.blt 7 p1Min && (match rest with | [] => true | p :: _ => Nat.blt 7 p)
    cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
      (cond (Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
               (Nat.mul starveNum (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add (Nat.add count remLen) strippedCount
         let omegaPruned :=
           cond has3
             (cond (useDiv3No5Omega8 && no5) (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (cond (isSmallCofactorOverflow lNum lDen) true
             (match rest with
              | [] =>
                match lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
                | none => false
                | some sc =>
                  checkCustomSubset getInitExps checkTree has3 v3Fixed4 v7Fixed2 chosen fuel sc
              | p :: ps =>
                let pm1 := Nat.sub p 1
                let nextSufNum := Nat.div sufNum p
                let nextSufDen := Nat.div sufDen pm1
                let nextRemLen := Nat.sub remLen 1
                let nextBit := Nat.mul bit 2
                let nextMask := Nat.add mask bit
                let nextCount := Nat.add count 1
                let nextENum := Nat.mul eNum p
                let nextEDen := Nat.mul eDen pm1
                cond (Nat.beq p 3)
                  (checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                     useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 true false
                     nextCount nextENum nextEDen (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
                   checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                     useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 false false
                     nextCount nextENum nextEDen (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
                   checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                     useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen chosen false has5 has7 has11 has19 false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && !has3)
                    (checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                       useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 true
                       nextCount nextENum nextEDen (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                       (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
                     checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                       useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 false
                       nextCount nextENum nextEDen (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
                     checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                       useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen chosen false has5 false has11 has19 v3Fixed4 false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                     let incOk :=
                       cond forbidden true
                         (let e0 := minExpFor has3 p
                          let powP := Nat.pow p e0
                          let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                          checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                            useDiv3No5Omega8 certs fuel
                            ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3
                            (has5 || Nat.beq p 5) (has7 || Nat.beq p 7)
                            (has11 || Nat.beq p 11) (has19 || Nat.beq p 19)
                            v3Fixed4 v7Fixed2 nextCount nextENum nextEDen
                            (Nat.mul uNum p) (Nat.mul uDen pm1)
                            (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
                     incOk &&
                     checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                       useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                       count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Unsharded 2-prime sweep-enabled verifier entry point (`strippedCount = 2`). -/
def checkTwoPrimeSweepBound (p2Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (fuel : Nat) (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkCustomMPDFS (·.initExps)
    (fun has3 chosen entries f sc => checkTwoPrimeTree p2Min starveNum starveDen has3 chosen entries f sc.tree)
    2 p2Min starveNum starveDen useDiv3No5Omega8 certs fuel
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false false false false 0 1 1 1 1 1 1 0 1

/-- Unsharded 3-prime verifier entry point (`strippedCount = 3`). -/
def checkThreePrimeBound (p3Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (fuel : Nat) (certs : BTree ThreePrimeSubsetCert) : Bool :=
  checkCustomMPDFS (·.initExps)
    (fun has3 chosen entries f sc => checkThreePrimeTree p3Min starveNum starveDen has3 chosen entries f sc.tree)
    3 p3Min starveNum starveDen useDiv3No5Omega8 certs fuel
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false false false false 0 1 1 1 1 1 1 0 1

end UALBF.QPN.SecondLargest
