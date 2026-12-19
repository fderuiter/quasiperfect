import Quasiperfect.Constants
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.Kernel.ValuationOrderCore
/-!
# Zero-Mathlib Pure-Kernel Second-Largest Prime Factor Reflective Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) certificate data types
and executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so kernel reduction via `rfl`/`decide` is fast and deterministic.

Reuses the reflective primitives from `SmoothnessStraddleCore` (`checkOddPrimePool`,
`minExpFor`, `sigmaPPFast`, `isEulerCeilingExceeded`, `Entry`, `ExpWitness`, `StraddleTree`,
`checkStraddle`, `buildInitEntries`, `BTree`, `leafKey`, `ShardState`, `SmoothnessShardSpec`)
and adds:
1. The `(192 / 97, 2)` two-sided abundancy trap for the small-prime cofactor `N_small`
   obtained by stripping `P = P^+(N) ≥ 97` from `N`,
2. Exact finite `P`-interval trapping (`pLo ≤ P ≤ pHi`) and odd-candidate closure via
   `PCandidateCert` (either an `O(1)` compositeness divisor witness or full `checkStraddle`
   refutation on `S ∪ {P}`),
3. Prefix-sharded pure-kernel verification (`checkSecondLargestSkeleton` /
   `checkSecondLargestShard`) for parallel `rfl` compilation.
-/

namespace UALBF.QPN.SecondLargest

open UALBF.QPN.SmoothnessStraddle

/-! ### Part 1: Finite `P`-Interval Candidate & Straddle Trees -/

/-- Unified `PCandidateNode RefutationTree` alias for finite `P`-interval candidates. -/
abbrev PCandidateCert := UALBF.Kernel.PCandidateNode UALBF.Kernel.RefutationTree
abbrev PCandidateCert.composite : Nat → PCandidateCert := UALBF.Kernel.PCandidateNode.composite
abbrev PCandidateCert.primeRefute : Nat → List ExpWitness → StraddleTree → PCandidateCert :=
  UALBF.Kernel.PCandidateNode.primeRefute

/-- Verifies a refutation certificate for a single odd integer `P ≥ 97`. -/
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
abbrev SecondLargestTree := UALBF.Kernel.RefutationTree

abbrev SecondLargestTree.starve : SecondLargestTree := .leaf .secondLargestStarve
abbrev SecondLargestTree.overflow : SecondLargestTree := .leaf .secondLargestOverflow
abbrev SecondLargestTree.pInterval (pCands : List PCandidateCert) : SecondLargestTree :=
  UALBF.Kernel.RefutationTree.pInterval pCands
abbrev SecondLargestTree.split (idx nextE : Nat) (gapWits : List ExpWitness)
    (loFixed hiGe : SecondLargestTree) : SecondLargestTree :=
  .splitExpGap idx nextE gapWits loFixed hiGe

/-- Pure-kernel checker for `SecondLargestTree` over `entries` representing a cofactor subset `S`
    with generic `(starveNum / starveDen)` starvation floor. -/
def checkMultiPrimeTree (starveNum starveDen : Nat) (has3 : Bool) (chosen : List Nat)
    (entries : List Entry) : Nat → SecondLargestTree → Bool
  | 0, _ => false
  | _ + 1, .leaf .secondLargestStarve =>
    Nat.ble (Nat.mul starveDen (uNumOf entries)) (Nat.mul starveNum (uDenOf entries))
  | _ + 1, .leaf .secondLargestOverflow =>
    Nat.ble (Nat.mul 2 (lDenOf entries)) (lNumOf entries)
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
     let pLo := cond (Nat.ble 97 pLoRaw) pLoRaw 97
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
         checkMultiPrimeTree starveNum starveDen has3 chosen (updateEntry idx ent.e true entries) fuel loFixed &&
         checkMultiPrimeTree starveNum starveDen has3 chosen (updateEntry idx nextE false entries) fuel hiGe)
  | _ + 1, _ => false

/-- Backward-compatible 1-prime `(192/97)` wrapper for `checkMultiPrimeTree`. -/
def checkSecondLargestTree (has3 : Bool) (chosen : List Nat) (entries : List Entry)
    (fuel : Nat) (t : SecondLargestTree) : Bool :=
  checkMultiPrimeTree 192 97 has3 chosen entries fuel t

/-! ### Part 2: Subset Certificate and Reflective DFS Verifier -/

/-- Leaf certificate for a surviving small-prime subset `S ⊆ primes`. -/
structure SecondLargestSubsetCert where
  initExps : List (Nat × List ExpWitness)
  tree : SecondLargestTree
deriving Repr

/-- Verifies a surviving small-prime subset leaf `chosen` against generic `(starveNum / starveDen)`. -/
def checkMultiPrimeSubset (starveNum starveDen : Nat) (has3 v3Fixed4 v7Fixed2 : Bool)
    (chosen : List Nat) (fuel : Nat) (sc : SecondLargestSubsetCert) : Bool :=
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps with
  | none => false
  | some entries => checkMultiPrimeTree starveNum starveDen has3 chosen entries fuel sc.tree

/-- Backward-compatible 1-prime `(192/97)` wrapper for `checkMultiPrimeSubset`. -/
def checkSecondLargestSubset (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat)
    (sc : SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeSubset 192 97 has3 v3Fixed4 v7Fixed2 chosen fuel sc

/-- Early overflow check for `N_small`: `2 * lDen ≤ lNum`, contradicting `σ(N_small) < 2 * N_small`. -/
def isSmallCofactorOverflow (lNum lDen : Nat) : Bool :=
  Nat.ble (Nat.mul 2 lDen) lNum

/-- Generalized reflective DFS over all subsets of `rest` (covering `S = N.primeFactors \ stripped`
    with `stripped.card = strippedCount`), pruning by:
    1. Partitioned Euler ceiling (`20092/10000` for `3 ∈ S`, `20067/10000` for `3 ∉ S`),
    2. Incremental `(starveNum / starveDen)` starvation floor
       (`starveDen * uNum * sufNum ≤ starveNum * uDen * sufDen`),
    3. Proven `ω(N)` lower bounds using `maxCount = count + remLen + strippedCount`,
       optionally including the `3 ∣ N ∧ ¬(5 ∣ N) → ω(N) ≥ 8` branch when `useDiv3No5Omega8 = true`,
    4. Early cofactor overflow (`2 * lDen ≤ lNum`),
    with internal 1-step straddling on `p = 3` and `p = 7` (when `3 ∉ S`),
    dispatching surviving leaves to `checkMultiPrimeSubset` via `leafKey` lookup in `certs`. -/
def checkMultiPrimeDFS (strippedCount starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (certs : BTree SecondLargestSubsetCert) (fuel : Nat) :
    List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    -- 1. Partitioned Euler ceiling check
    cond (cond has3 (isEulerCeilingExceeded true eNum eDen)
           (cond no3 (isEulerCeilingExceeded false eNum eDen) false)) true
      -- 2. Incremental (starveNum / starveDen) starvation check
      (cond (Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
              (Nat.mul starveNum (Nat.mul uDen sufDen))) true
        -- 3. Proven omega lower bounds (accounting for `strippedCount` stripped primes outside the pool)
        (let maxCount := Nat.add (Nat.add count remLen) strippedCount
         let omegaPruned :=
           cond has3
             (cond (useDiv3No5Omega8 && no5)
               (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           -- 4. Early small-cofactor overflow check
           (cond (isSmallCofactorOverflow lNum lDen) true
             (match rest with
              | [] =>
                match lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
                | none => false
                | some sc =>
                  checkMultiPrimeSubset starveNum starveDen has3 v3Fixed4 v7Fixed2 chosen fuel sc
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
                  (checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 true false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4)
                     nextMask nextBit &&
                   checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 false false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12)
                     nextMask nextBit &&
                   checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                     ps nextSufNum nextSufDen nextRemLen
                     chosen false has5 false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && !has3)
                    (checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) false has5 v3Fixed4 true
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                       (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                       nextMask nextBit &&
                     checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) false has5 v3Fixed4 false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                       nextMask nextBit &&
                     checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen
                       chosen false has5 v3Fixed4 false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                     let incOk :=
                       cond forbidden true
                         (let e0 := minExpFor has3 p
                          let powP := Nat.pow p e0
                          let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                          checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                            ps nextSufNum nextSufDen nextRemLen
                            (p :: chosen) has3 (has5 || Nat.beq p 5) v3Fixed4 v7Fixed2
                            nextCount nextENum nextEDen
                            (Nat.mul uNum p) (Nat.mul uDen pm1)
                            (Nat.mul lNum sigP) (Nat.mul lDen powP)
                            nextMask nextBit)
                     incOk &&
                     checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
                       ps nextSufNum nextSufDen nextRemLen
                       chosen has3 has5 v3Fixed4 v7Fixed2
                       count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Backward-compatible 1-prime `(192/97)` wrapper for `checkMultiPrimeDFS`. -/
def checkSecondLargestDFS (certs : BTree SecondLargestSubsetCert) (fuel : Nat)
    (rest : List Nat) (sufNum sufDen remLen : Nat) (chosen : List Nat)
    (has3 has5 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen mask bit : Nat) : Bool :=
  checkMultiPrimeDFS 1 192 97 false certs fuel rest sufNum sufDen remLen chosen
    has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit

/-- Unsharded pure-kernel verifier running `checkMultiPrimeDFS` from the root state
    (for 0-leaf certificates pass `certs := BTree.empty` and `fuel := 0`). -/
def checkMultiPrimeBound (strippedCount starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (fuel : Nat) (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false 0 1 1 1 1 1 1 0 1

/-! ### Part 3: Prefix-Sharded Pure-Kernel Verification -/

/-- Walks the prefix DFS down to `splitDepth`, checking that every unpruned branch
    at depth 0 matches a declared `SmoothnessShardSpec` in `specs`. -/
def checkMultiPrimeSkeletonAux (strippedCount starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (specs : List SmoothnessShardSpec) :
    Nat → List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | depth, rest, sufNum, sufDen, remLen, chosen, has3, has5, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    cond (cond has3 (isEulerCeilingExceeded true eNum eDen)
           (cond no3 (isEulerCeilingExceeded false eNum eDen) false)) true
      (cond (Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
              (Nat.mul starveNum (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add (Nat.add count remLen) strippedCount
         let omegaPruned :=
           cond has3
             (cond (useDiv3No5Omega8 && no5)
               (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (cond (isSmallCofactorOverflow lNum lDen) true
             (match depth with
              | 0 =>
                memShardSpec
                  { restPrimes := rest, chosen := chosen,
                    has3 := has3, has5 := has5, v3Fixed4 := v3Fixed4, v7Fixed2 := v7Fixed2,
                    count := count, eNum := eNum, eDen := eDen, uNum := uNum, uDen := uDen,
                    lNum := lNum, lDen := lDen, mask := mask, bit := bit }
                  specs
              | d + 1 =>
                match rest with
                | [] => false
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
                    (checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 true false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                       (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4)
                       nextMask nextBit &&
                     checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 false false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 3) (Nat.mul uDen 2)
                       (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12)
                       nextMask nextBit &&
                     checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                       ps nextSufNum nextSufDen nextRemLen
                       chosen false has5 false false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (cond (Nat.beq p 7 && !has3)
                      (checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 v3Fixed4 true
                         nextCount nextENum nextEDen
                         (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                         (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                         nextMask nextBit &&
                       checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 v3Fixed4 false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum 7) (Nat.mul uDen 6)
                         (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                         nextMask nextBit &&
                       checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen
                         chosen false has5 v3Fixed4 false
                         count eNum eDen uNum uDen lNum lDen mask nextBit)
                      (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                       let incOk :=
                         cond forbidden true
                           (let e0 := minExpFor has3 p
                            let powP := Nat.pow p e0
                            let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                            checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                              ps nextSufNum nextSufDen nextRemLen
                              (p :: chosen) has3 (has5 || Nat.beq p 5) v3Fixed4 v7Fixed2
                              nextCount nextENum nextEDen
                              (Nat.mul uNum p) (Nat.mul uDen pm1)
                              (Nat.mul lNum sigP) (Nat.mul lDen powP)
                              nextMask nextBit)
                       incOk &&
                       checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d
                         ps nextSufNum nextSufDen nextRemLen
                         chosen has3 has5 v3Fixed4 v7Fixed2
                         count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Generalized pure-kernel skeleton verifier checking prefix shards down to `splitDepth`. -/
def checkMultiPrimeSkeleton (strippedCount starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (primes : List Nat) (splitDepth : Nat) (specs : List SmoothnessShardSpec) : Bool :=
  checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs splitDepth
    primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false 0 1 1 1 1 1 1 0 1

/-- Generalized pure-kernel shard verifier invoked by each independent shard module via `rfl`. -/
def checkMultiPrimeShard (strippedCount starveNum starveDen : Nat) (useDiv3No5Omega8 : Bool)
    (fuel : Nat) (st : ShardState) (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeDFS strippedCount starveNum starveDen useDiv3No5Omega8 certs fuel
    st.restPrimes (prodList st.restPrimes) (prodPredList st.restPrimes)
    st.restPrimes.length st.chosen st.has3 st.has5 st.v3Fixed4 st.v7Fixed2 st.count
    st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit

/-- Backward-compatible 1-prime `(192/97)` wrapper for `checkMultiPrimeSkeletonAux`. -/
def checkSecondLargestSkeletonAux (specs : List SmoothnessShardSpec)
    (depth : Nat) (rest : List Nat) (sufNum sufDen remLen : Nat) (chosen : List Nat)
    (has3 has5 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen mask bit : Nat) : Bool :=
  checkMultiPrimeSkeletonAux 1 192 97 false specs depth rest sufNum sufDen remLen chosen
    has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit

/-- Pure-kernel skeleton verifier checking prefix shards down to `splitDepth`. -/
def checkSecondLargestSkeleton (primes : List Nat) (splitDepth : Nat)
    (specs : List SmoothnessShardSpec) : Bool :=
  checkMultiPrimeSkeleton 1 192 97 false primes splitDepth specs

/-- Pure-kernel shard verifier invoked by each independent shard module via `rfl`. -/
def checkSecondLargestShard (fuel : Nat) (st : ShardState)
    (certs : BTree SecondLargestSubsetCert) : Bool :=
  checkMultiPrimeShard 1 192 97 false fuel st certs

end UALBF.QPN.SecondLargest
