import Quasiperfect.Constants
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.Kernel.ValuationOrderCore
/-!
# Zero-Mathlib Pure-Kernel Second-Largest Prime Factor Reflective Core
Pure Lean 4 `Init` certificate AST and executable verifiers (zero Mathlib / `Lean.Data.Json`):
five-partition Euler-ceiling pruning, 1-, 2-, and 3-prime interval trapping (`.pInterval`,
`.p2Interval`, `.p3Interval`), mod-30 wheel-sweep (`.sweepRange`), and sharded DFS verification.
-/

namespace UALBF.QPN.SecondLargest

open UALBF.QPN.SmoothnessStraddle

/-! ### Part 1: Five-Partition Euler Ceiling & Finite `P`-Interval Trees -/

/-- Full five-partition Euler ceiling check dispatching all five proven ceilings from
    `Quasiperfect/Constants.lean` (`DIV_33`, `DIV_3`, `COPRIME_105`, `COPRIME_3_DIV_19`, base). -/
def isEulerCeilingExceeded5 (has3 no3 no5 no7 has11 has19 : Bool) (eNum eDen : Nat) : Bool :=
  cond has3
    (cond has11
      (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_33_NUM eDen)
        (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_33_DEN eNum))
      (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_NUM eDen)
        (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_DEN eNum)))
    (cond no3
      (cond (no5 && no7)
        (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM eDen)
          (Nat.mul UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN eNum))
        (cond has19
          (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM eDen)
            (Nat.mul UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN eNum))
          (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_NUM eDen)
            (Nat.mul UALBF.Manifest.EULER_CEILING_DEN eNum))))
      false)

/-- Unified `PCandidateNode StraddleTree` alias for finite `P`-interval candidates. -/
abbrev PCandidateCert := UALBF.Kernel.PCandidateNode StraddleTree
abbrev PCandidateCert.composite : Nat → PCandidateCert := UALBF.Kernel.PCandidateNode.composite
abbrev PCandidateCert.primeRefute : Nat → List ExpWitness → StraddleTree → PCandidateCert :=
  UALBF.Kernel.PCandidateNode.primeRefute

/-- Verifies a refutation certificate for a single odd integer `P ≥ p1Min`. -/
def checkPCandidate (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat)
    (P : Nat) : PCandidateCert → Bool
  | .composite d =>
    Nat.blt 1 d && Nat.blt d P && Nat.beq (Nat.mod P d) 0
  | .primeRefute eP wits tree =>
    let baseE := minExpFor has3 P
    let allPrimes := P :: chosen
    Nat.ble baseE eP &&
    checkExpGap has3 allPrimes P baseE eP wits &&
    checkStraddle has3 allPrimes ({ p := P, e := eP, fixed := false } :: entries) fuel tree

/-- Verifies every odd integer `cur, cur + 2, ..., ≤ pHi` against the corresponding
    `PCandidateCert` in the list. -/
def checkPInterval (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    Nat → Nat → List PCandidateCert → Bool
  | cur, pHi, [] => Nat.blt pHi cur
  | cur, pHi, c :: cs =>
    Nat.ble cur pHi &&
    checkPCandidate has3 chosen entries fuel cur c &&
    checkPInterval has3 chosen entries fuel (Nat.add cur 2) pHi cs

/-- Unified `RefutationTree` alias for second-largest cofactor refutation trees. -/
abbrev SecondLargestTree := UALBF.Kernel.RefutationTree SmoothnessLeaf

abbrev SecondLargestTree.starve : SecondLargestTree := .leaf .secondLargestStarve
abbrev SecondLargestTree.overflow : SecondLargestTree := .leaf .secondLargestOverflow
abbrev SecondLargestTree.omegaCeiling : SecondLargestTree := .leaf .omegaCeiling
abbrev SecondLargestTree.cofactorPowDvd (idx : Nat) : SecondLargestTree := .leaf (.cofactorPowDvd idx)
abbrev SecondLargestTree.pInterval (pCands : List PCandidateCert) : SecondLargestTree :=
  UALBF.Kernel.RefutationTree.pInterval pCands
abbrev SecondLargestTree.p2Interval (p2Hi : Nat) (p2Cands : List PCandidateCert) : SecondLargestTree :=
  UALBF.Kernel.RefutationTree.p2Interval p2Hi p2Cands
abbrev SecondLargestTree.p3Interval (p3Hi : Nat) (p3Cands : List PCandidateCert) : SecondLargestTree :=
  UALBF.Kernel.RefutationTree.p3Interval p3Hi p3Cands
abbrev SecondLargestTree.split (idx nextE : Nat) (gapWits : List ExpWitness)
    (loFixed hiGe : SecondLargestTree) : SecondLargestTree := .splitExpGap idx nextE gapWits loFixed hiGe

/-- Pure-kernel 1-prime checker for `SecondLargestTree` over `entries` (`rem = 1`). -/
def checkSecondLargestTree (p1Min starveNum starveDen : Nat) (has3 : Bool) (chosen : List Nat)
    (entries : List Entry) : Nat → SecondLargestTree → Bool
  | 0, _ => false
  | _ + 1, .leaf .secondLargestStarve =>
    Nat.ble (Nat.mul starveDen (uNumOf entries)) (Nat.mul starveNum (uDenOf entries))
  | _ + 1, .leaf .secondLargestOverflow =>
    Nat.ble (Nat.mul 2 (lDenOf entries)) (lNumOf entries)
  | _ + 1, .leaf .omegaCeiling =>
    UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries entries 1
  | _ + 1, .leaf (.cofactorPowDvd idx) =>
    UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries entries 1 idx
  | fuel + 1, .pInterval pCands =>
    let lN := lNumOf entries
    let lD := lDenOf entries
    let uN := uNumOf entries
    let uD := uDenOf entries
    let twoLD := Nat.mul 2 lD
    let twoUD := Nat.mul 2 uD
    Nat.blt lD lN &&
    Nat.blt lN twoLD &&
    Nat.blt uN twoUD &&
    (let pLoRaw := Nat.add (Nat.div lN (Nat.sub twoLD lN)) 1
     let pLo := cond (Nat.ble p1Min pLoRaw) pLoRaw p1Min
     let pHi := Nat.div (Nat.sub twoUD 1) (Nat.sub twoUD uN)
     let startOdd := cond (Nat.beq (Nat.mod pLo 2) 0) (Nat.add pLo 1) pLo
     checkPInterval has3 chosen entries fuel startOdd pHi pCands)
  | fuel + 1, .splitExpGap idx nextE gapWits loFixed hiGe =>
    match getEntry? idx entries with
    | none => false
    | some ent =>
      cond ent.fixed false
        (Nat.blt ent.e nextE &&
         checkExpGap has3 chosen ent.p (Nat.add ent.e 2) nextE gapWits &&
         checkSecondLargestTree p1Min starveNum starveDen has3 chosen (updateEntry idx ent.e true entries) fuel loFixed &&
         checkSecondLargestTree p1Min starveNum starveDen has3 chosen (updateEntry idx nextE false entries) fuel hiGe)
  | _ + 1, _ => false

/-- Verifies a refutation certificate for a single odd integer `P2` inside `.p2Interval` / `.sweepRange`. -/
def checkP2Candidate (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat)
    (P2 : Nat) : PCandidateCert → Bool
  | .composite d => Nat.blt 1 d && Nat.blt d P2 && Nat.beq (Nat.mod P2 d) 0
  | .primeRefute eP2 wits subTree =>
    let baseE := minExpFor has3 P2; let allPrimes := P2 :: chosen
    let p1MinInner := Nat.add P2 2
    Nat.ble baseE eP2 && checkExpGap has3 allPrimes P2 baseE eP2 wits &&
    checkSecondLargestTree p1MinInner (Nat.mul 2 (Nat.add P2 1)) p1MinInner has3 allPrimes
      ({ p := P2, e := eP2, fixed := false } :: entries) fuel subTree

/-- Verifies odd integers `cur, cur + 2, ..., ≤ p2Hi` for a 2-prime interval trap. -/
def checkP2Interval (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    Nat → Nat → List PCandidateCert → Bool
  | cur, p2Hi, [] => Nat.blt p2Hi cur
  | cur, p2Hi, c :: cs =>
    Nat.ble cur p2Hi && checkP2Candidate has3 chosen entries fuel cur c &&
    checkP2Interval has3 chosen entries fuel (Nat.add cur 2) p2Hi cs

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

/-- Pure-kernel multi-prime checker (`strippedCount = 1, 2, 3`). -/
def checkMultiPrimeTree (strippedCount p1Min starveNum starveDen : Nat) (has3 : Bool)
    (chosen : List Nat) (entries : List Entry) (fuel : Nat) (t : SecondLargestTree) : Bool :=
  match strippedCount with
  | 1 => checkSecondLargestTree p1Min starveNum starveDen has3 chosen entries fuel t
  | 2 => checkTwoPrimeTree p1Min starveNum starveDen has3 chosen entries fuel t
  | _ =>
    match fuel, t with
    | 0, _ => false
    | _ + 1, .leaf .secondLargestStarve =>
      Nat.ble (Nat.mul starveDen (uNumOf entries)) (Nat.mul starveNum (uDenOf entries))
    | _ + 1, .leaf .secondLargestOverflow =>
      Nat.ble (Nat.mul 2 (lDenOf entries)) (lNumOf entries)
    | _ + 1, .leaf .omegaCeiling =>
      UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries entries strippedCount
    | _ + 1, .leaf (.cofactorPowDvd idx) =>
      UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries entries strippedCount idx
    | fuel + 1, .p3Interval p3Hi p3Cands =>
      let uN := uNumOf entries
      let uD := uDenOf entries
      let startOdd := cond (Nat.beq (Nat.mod p1Min 2) 0) (Nat.add p1Min 1) p1Min
      Nat.beq strippedCount 3 &&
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
           checkMultiPrimeTree strippedCount p1Min starveNum starveDen has3 chosen
             (updateEntry idx ent.e true entries) fuel loFixed &&
           checkMultiPrimeTree strippedCount p1Min starveNum starveDen has3 chosen
             (updateEntry idx nextE false entries) fuel hiGe)
    | _ + 1, _ => false

/-! ### Part 2: Subset Certificate and Reflective DFS Verifier -/

/-- Leaf certificate for a surviving small-prime subset `S ⊆ primes`. -/
structure SecondLargestSubsetCert where
  initExps : List (Nat × List ExpWitness)
  tree : SecondLargestTree
deriving Repr

/-- Verifies a surviving small-prime subset leaf `chosen` against parameterized
    `(strippedCount, p1Min, starveNum, starveDen)`. -/
def checkMultiPrimeSubset (strippedCount p1Min starveNum starveDen : Nat)
    (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat)
    (sc : SecondLargestSubsetCert) : Bool :=
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps with
  | none => false
  | some entries =>
    checkMultiPrimeTree strippedCount p1Min starveNum starveDen has3 chosen entries fuel sc.tree

/-- Parameterized 1-prime wrapper for `checkMultiPrimeSubset`. -/
def checkSecondLargestSubset (p1Min starveNum starveDen : Nat) (has3 v3Fixed4 v7Fixed2 : Bool)
    (chosen : List Nat) (fuel : Nat) (sc : SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeSubset 1 p1Min starveNum starveDen has3 v3Fixed4 v7Fixed2 chosen fuel sc

/-- Early overflow check for `N_small`: `2 * lDen ≤ lNum`, contradicting `σ(N_small) < 2 * N_small`. -/
def isSmallCofactorOverflow (lNum lDen : Nat) : Bool :=
  Nat.ble (Nat.mul 2 lDen) lNum

/-- Generalized reflective DFS over all subsets of `rest` (covering `S = N.primeFactors \ stripped`
    with `stripped.card = strippedCount` and `∀ q ∈ stripped, p1Min ≤ q`), pruning by:
    (1) five-partition Euler ceiling (`isEulerCeilingExceeded5`),
    (2) incremental `starveNum / starveDen` starvation floor,
    (3) proven `ω(N)` lower bounds (`maxCount = count + remLen + strippedCount`),
    (4) early cofactor overflow (`2 * lDen ≤ lNum`), with 1-step straddling on `p = 3, 7`. -/
def checkMultiPrimeDFS (strippedCount p1Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (certs : BTree SecondLargestSubsetCert) (fuel : Nat) :
    List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && Nat.blt 3 p1Min && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && Nat.blt 5 p1Min && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && Nat.blt 7 p1Min && match rest with | [] => true | p :: _ => Nat.blt 7 p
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
                  checkMultiPrimeSubset strippedCount p1Min starveNum starveDen has3 v3Fixed4 v7Fixed2 chosen fuel sc
              | p :: ps =>
                let pm1 := Nat.sub p 1
                let nextSufNum := Nat.div sufNum p; let nextSufDen := Nat.div sufDen pm1
                let nextRemLen := Nat.sub remLen 1; let nextBit := Nat.mul bit 2
                let nextMask := Nat.add mask bit; let nextCount := Nat.add count 1
                let nextENum := Nat.mul eNum p; let nextEDen := Nat.mul eDen pm1
                cond (Nat.beq p 3)
                  (checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 true false
                     nextCount nextENum nextEDen (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
                   checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 false false
                     nextCount nextENum nextEDen (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
                   checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen chosen false has5 has7 has11 has19 false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && !has3)
                    (checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 true
                       nextCount nextENum nextEDen (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                       (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
                     checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 false
                       nextCount nextENum nextEDen (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
                     checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen chosen false has5 false has11 has19 v3Fixed4 false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                     let incOk :=
                       cond forbidden true
                         (let e0 := minExpFor has3 p; let powP := Nat.pow p e0
                          let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                          checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                            ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3 (has5 || Nat.beq p 5)
                            (has7 || Nat.beq p 7) (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) v3Fixed4 v7Fixed2
                            nextCount nextENum nextEDen (Nat.mul uNum p) (Nat.mul uDen pm1)
                            (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
                     incOk &&
                     checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                       count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Parameterized 1-prime wrapper for `checkMultiPrimeDFS` with `ω ≥ 8` pruning enabled. -/
def checkSecondLargestDFS (p1Min starveNum starveDen : Nat) (certs : BTree SecondLargestSubsetCert)
    (fuel : Nat) (rest : List Nat) (sufNum sufDen remLen : Nat) (chosen : List Nat)
    (has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen mask bit : Nat) : Bool :=
  checkMultiPrimeDFS 1 p1Min starveNum starveDen true certs fuel rest sufNum sufDen remLen chosen
    has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit

/-- Unsharded pure-kernel verifier running `checkMultiPrimeDFS` from the root state. -/
def checkMultiPrimeBound (strippedCount p1Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (fuel : Nat) (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false false false false 0 1 1 1 1 1 1 0 1

/-! ### Part 3: Prefix-Sharded Pure-Kernel Verification -/

/-- Walks the prefix DFS down to `splitDepth`, checking every unpruned branch matches `specs`. -/
def checkMultiPrimeSkeletonAux (strippedCount p1Min starveNum starveDen : Nat)
    (useDiv3No5Omega8 : Bool) (specs : List SmoothnessShardSpec) :
    Nat → List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | depth, rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && Nat.blt 3 p1Min && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && Nat.blt 5 p1Min && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && Nat.blt 7 p1Min && match rest with | [] => true | p :: _ => Nat.blt 7 p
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
             (match depth with
              | 0 => memShardSpec
                  { restPrimes := rest, chosen := chosen, has3 := has3, has5 := has5,
                    v3Fixed4 := v3Fixed4, v7Fixed2 := v7Fixed2, count := count, eNum := eNum,
                    eDen := eDen, uNum := uNum, uDen := uDen, lNum := lNum, lDen := lDen,
                    mask := mask, bit := bit } specs
              | d + 1 =>
                match rest with
                | [] => false
                | p :: ps =>
                  let pm1 := Nat.sub p 1
                  let nextSufNum := Nat.div sufNum p; let nextSufDen := Nat.div sufDen pm1
                  let nextRemLen := Nat.sub remLen 1; let nextBit := Nat.mul bit 2
                  let nextMask := Nat.add mask bit; let nextCount := Nat.add count 1
                  let nextENum := Nat.mul eNum p; let nextEDen := Nat.mul eDen pm1
                  cond (Nat.beq p 3)
                    (checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 true false
                       nextCount nextENum nextEDen (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                       (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
                     checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 false false
                       nextCount nextENum nextEDen (Nat.mul uNum 3) (Nat.mul uDen 2)
                       (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
                     checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen chosen false has5 has7 has11 has19 false false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (cond (Nat.beq p 7 && !has3)
                      (checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 true
                         nextCount nextENum nextEDen (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                         (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
                       checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 false
                         nextCount nextENum nextEDen (Nat.mul uNum 7) (Nat.mul uDen 6)
                         (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
                       checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen chosen false has5 false has11 has19 v3Fixed4 false
                         count eNum eDen uNum uDen lNum lDen mask nextBit)
                      (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                       let incOk :=
                         cond forbidden true
                           (let e0 := minExpFor has3 p; let powP := Nat.pow p e0
                            let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                            checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                              ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3 (has5 || Nat.beq p 5)
                              (has7 || Nat.beq p 7) (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) v3Fixed4 v7Fixed2
                              nextCount nextENum nextEDen (Nat.mul uNum p) (Nat.mul uDen pm1)
                              (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
                       incOk &&
                       checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                         count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Generalized pure-kernel skeleton verifier checking prefix shards down to `splitDepth`. -/
def checkMultiPrimeSkeleton (strippedCount p1Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (splitDepth : Nat) (specs : List SmoothnessShardSpec) : Bool :=
  checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs splitDepth
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false false false false 0 1 1 1 1 1 1 0 1

/-- Generalized pure-kernel shard verifier invoked by each independent shard module via `rfl`. -/
def checkMultiPrimeShard (strippedCount p1Min starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (fuel : Nat) (st : ShardState) (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
    st.restPrimes (prodList st.restPrimes) (prodPredList st.restPrimes)
    st.restPrimes.length st.chosen st.has3 st.has5
    (memNat 7 st.chosen) (memNat 11 st.chosen) (memNat 19 st.chosen)
    st.v3Fixed4 st.v7Fixed2 st.count
    st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit

/-- Parameterized 1-prime wrapper for `checkMultiPrimeSkeletonAux` with `ω ≥ 8` pruning enabled. -/
def checkSecondLargestSkeletonAux (p1Min starveNum starveDen : Nat) (specs : List SmoothnessShardSpec)
    (depth : Nat) (rest : List Nat) (sufNum sufDen remLen : Nat) (chosen : List Nat)
    (has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen mask bit : Nat) : Bool :=
  checkMultiPrimeSkeletonAux 1 p1Min starveNum starveDen true specs depth rest sufNum sufDen remLen chosen
    has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit
/-- Parameterized pure-kernel skeleton verifier checking prefix shards down to `splitDepth`. -/
def checkSecondLargestSkeleton (p1Min starveNum starveDen : Nat) (primes : List Nat)
    (splitDepth : Nat) (specs : List SmoothnessShardSpec) : Bool :=
  checkMultiPrimeSkeleton 1 p1Min starveNum starveDen true primes splitDepth specs
/-- Parameterized pure-kernel shard verifier invoked by each independent shard module via `rfl`. -/
def checkSecondLargestShard (p1Min starveNum starveDen : Nat) (fuel : Nat) (st : ShardState)
    (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeShard 1 p1Min starveNum starveDen true fuel st certs

end UALBF.QPN.SecondLargest
