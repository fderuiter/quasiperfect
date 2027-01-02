import Quasiperfect.Kernel.SecondLargestCore
/-!
# Zero-Mathlib Incremental Fixed-Max-Prime Smoothness Reflective Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) executable
verifier functions for incremental fixed-max-prime refutation (`P^+(N) = pTarget`
given `P^+(N) ≥ pTarget` and `P_2^+(N) ≥ p2Min`), with ZERO Mathlib imports and
ZERO `Lean.Data.Json` imports so kernel reduction via `rfl` is fast and
deterministic.

Reuses `SmoothnessStraddleCore` primitives (`checkOddPrimePool`, `minExpFor`,
`checkSubsetStraddle`, `SubsetStraddleCert`, `BTree`, `leafKey`, `ShardState`,
`SmoothnessShardSpec`, `memShardSpec`, `isEarlyOverflow`) and
`SecondLargestCore.isEulerCeilingExceeded5` (all five proven Euler ceilings from
`Quasiperfect/Constants.lean`), plus exact `ω(N)` lower-bound pruners including
`3 ∣ N ∧ 5 ∤ N → ω(N) ≥ 8` and `gcd(N, 21) = 1 → ω(N) ≥ 12`, and `P_2^+(N) ≥ p2Min`
leaf enforcement.
-/

namespace UALBF.QPN.SmoothnessStraddle

open UALBF.QPN.SecondLargest (isEulerCeilingExceeded5)

/-! ### Part 1: Composite Gap & Second-Largest Prime Helpers -/

/-- Checks that `steps` consecutive integers `x, x + 1, ..., x + steps - 1` are all composite. -/
def allCompositeBetweenAux : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (isComposite x) (allCompositeBetweenAux steps (Nat.add x 1)) false

/-- Verifies `pTarget < pNext` and that every integer strictly between `pTarget` and `pNext`
    is composite (so no prime lies in `(pTarget, pNext)`). -/
def checkNoPrimesBetween (pTarget pNext : Nat) : Bool :=
  Nat.blt pTarget pNext &&
  allCompositeBetweenAux (Nat.sub (Nat.sub pNext pTarget) 1) (Nat.add pTarget 1)

/-- Checks whether `chosen` contains at least one prime `q ≠ pTarget` with `p2Min ≤ q`. -/
def hasPrimeBelowGe (p2Min pTarget : Nat) : List Nat → Bool
  | [] => false
  | q :: qs =>
    cond (!(Nat.beq q pTarget) && Nat.ble p2Min q) true (hasPrimeBelowGe p2Min pTarget qs)

/-- Initial lower-bound numerator `σ(pTarget ^ minExpFor has3 pTarget)` for the fixed
    largest prime `pTarget`. -/
def fixedMaxPrimeInitLNum (has3 : Bool) (pTarget : Nat) : Nat :=
  let e0 := minExpFor has3 pTarget
  let powP := Nat.pow pTarget e0
  Nat.div (Nat.sub (Nat.mul powP pTarget) 1) (Nat.sub pTarget 1)

/-- Initial lower-bound denominator `pTarget ^ minExpFor has3 pTarget` for the fixed
    largest prime `pTarget`. -/
def fixedMaxPrimeInitLDen (has3 : Bool) (pTarget : Nat) : Nat :=
  Nat.pow pTarget (minExpFor has3 pTarget)

/-! ### Part 2: Incremental Fixed-Max-Prime Reflective DFS -/

/-- Pure-kernel reflective DFS refuting `P^+(N) = pTarget` with `pTarget` forced into
    `chosen` and all remaining prime factors restricted to `rest` (odd primes `< pTarget`).
    Prunes by:
    1. All five proven Euler ceilings (`isEulerCeilingExceeded5`),
    2. Euler floor starvation (`uNum * sufNum ≤ 2 * uDen * sufDen`),
    3. Exact `ω(N)` lower bounds:
       - `3 ∣ N ∧ 5 ∤ N`: `ω(N) ≥ 8` (`Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8`),
       - `3 ∣ N`: `ω(N) ≥ 7` (`BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND`),
       - `3 ∤ N ∧ 5 ∤ N`: `ω(N) ≥ 16` (`PRASAD_SUNITHA_PROOF_BOUND`),
       - `3 ∤ N ∧ 7 ∤ N`: `ω(N) ≥ 12` (`HagisCohen.qpn_coprime_21_omega_ge_12`),
       - `3 ∤ N`: `ω(N) ≥ 10` (`DIV_5_COPRIME_3_PROOF_BOUND`),
    4. Early lower-bound overflow (`2 * lDen + 1 < lNum`),
    5. Leaf `p2Min` enforcement (at least one chosen prime `< pTarget` satisfies `p ≥ p2Min`),
    dispatching surviving leaves to `checkSubsetStraddle` via `leafKey` lookup in `certs`. -/
def checkFixedMaxPrimeDFS (pTarget p2Min : Nat) (certs : BTree SubsetStraddleCert) (fuel : Nat)
    (split17 : Bool := false) (split7 : Bool := false) :
    List Nat → Nat → Nat → Nat → List Nat →
    Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen,
    has3, has5, has7, has11, has19, hasP2, v3Fixed4, v7Fixed2, v7Fixed4, v17Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && match rest with | [] => true | p :: _ => Nat.blt 7 p
    -- 1. Five-partition Euler ceiling check
    cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
      -- 2. Euler floor starvation check
      (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
        -- 3. Exact omega(N) lower bounds
        (let maxCount := Nat.add count remLen
         let omegaPruned :=
           cond has3
             (cond no5
               (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5
                 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (cond no7
                   (Nat.blt maxCount 12)
                   (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND)))
               false)
         cond omegaPruned true
           -- 4. Early lower-bound overflow check
           (cond (isEarlyOverflow lNum lDen) true
             (match rest with
              | [] =>
                -- 5. Enforce P_2^+(N) >= p2Min at leaf
                cond (!hasP2) true
                  (match lookupBTree
                      (leafKey mask v3Fixed4 v7Fixed2 split17 v17Fixed2 split7 v7Fixed4) certs with
                   | none => false
                   | some sc =>
                     checkSubsetStraddle has3 v3Fixed4 v7Fixed2 chosen fuel sc
                       split17 v17Fixed2 split7 v7Fixed4)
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
                let nextHasP2 := hasP2 || Nat.ble p2Min p
                cond (Nat.beq p 3)
                  (let lN3 := fixedMaxPrimeInitLNum true pTarget
                   let lD3 := fixedMaxPrimeInitLDen true pTarget
                   checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                     ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 has7 has11 has19 nextHasP2 true false false false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lN3 SIGMA_3_4) (Nat.mul lD3 POW_3_4)
                     nextMask nextBit &&
                   checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                     ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 has7 has11 has19 nextHasP2 false false false false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lN3 SIGMA_3_12) (Nat.mul lD3 POW_3_12)
                     nextMask nextBit &&
                   checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                     ps nextSufNum nextSufDen nextRemLen
                     chosen false has5 has7 has11 has19 hasP2 false false false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && split7)
                    (cond (!has3)
                       (checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                          ps nextSufNum nextSufDen nextRemLen
                          (7 :: chosen) false has5 true has11 has19 nextHasP2
                          v3Fixed4 true false false
                          nextCount nextENum nextEDen
                          (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                          (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                          nextMask nextBit)
                       true &&
                     checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                       ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) has3 has5 true has11 has19 nextHasP2
                       v3Fixed4 false true false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_7_4) (Nat.mul uDen POW_7_4)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                       nextMask nextBit &&
                     checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                       ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) has3 has5 true has11 has19 nextHasP2
                       v3Fixed4 false false false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_8) (Nat.mul lDen POW_7_8)
                       nextMask nextBit &&
                     checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                       ps nextSufNum nextSufDen nextRemLen
                       chosen has3 has5 false has11 has19 hasP2
                       v3Fixed4 false false false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (cond (Nat.beq p 7 && !has3)
                      (checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 true has11 has19 nextHasP2
                         v3Fixed4 true false false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                         (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                         nextMask nextBit &&
                       checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 true has11 has19 nextHasP2
                         v3Fixed4 false false false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum 7) (Nat.mul uDen 6)
                         (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                         nextMask nextBit &&
                       checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                         ps nextSufNum nextSufDen nextRemLen
                         chosen false has5 false has11 has19 hasP2
                         v3Fixed4 false false false
                         count eNum eDen uNum uDen lNum lDen mask nextBit)
                      (cond (Nat.beq p 17 && split17)
                        (checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                           ps nextSufNum nextSufDen nextRemLen
                           (17 :: chosen) has3 has5 has7 has11 has19 nextHasP2
                           v3Fixed4 v7Fixed2 v7Fixed4 true
                           nextCount nextENum nextEDen
                           (Nat.mul uNum SIGMA_17_2) (Nat.mul uDen POW_17_2)
                           (Nat.mul lNum SIGMA_17_2) (Nat.mul lDen POW_17_2)
                           nextMask nextBit &&
                         checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                           ps nextSufNum nextSufDen nextRemLen
                           (17 :: chosen) has3 has5 has7 has11 has19 nextHasP2
                           v3Fixed4 v7Fixed2 v7Fixed4 false
                           nextCount nextENum nextEDen
                           (Nat.mul uNum 17) (Nat.mul uDen 16)
                           (Nat.mul lNum SIGMA_17_8) (Nat.mul lDen POW_17_8)
                           nextMask nextBit &&
                         checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                           ps nextSufNum nextSufDen nextRemLen
                           chosen has3 has5 has7 has11 has19 hasP2
                           v3Fixed4 v7Fixed2 v7Fixed4 false
                           count eNum eDen uNum uDen lNum lDen mask nextBit)
                        (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                         let incOk :=
                           cond forbidden true
                             (let e0 := minExpFor has3 p
                              let powP := Nat.pow p e0
                              let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                              checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                                ps nextSufNum nextSufDen nextRemLen
                                (p :: chosen) has3 (has5 || Nat.beq p 5) (has7 || Nat.beq p 7)
                                (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) nextHasP2
                                v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                                nextCount nextENum nextEDen
                                (Nat.mul uNum p) (Nat.mul uDen pm1)
                                (Nat.mul lNum sigP) (Nat.mul lDen powP)
                                nextMask nextBit)
                         incOk &&
                         checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                           ps nextSufNum nextSufDen nextRemLen
                           chosen has3 has5 has7 has11 has19 hasP2
                           v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                           count eNum eDen uNum uDen lNum lDen mask nextBit))))))))

/-! ### Part 3: Prefix-Sharded Fixed-Max-Prime Skeleton & Shard Verifiers -/

/-- Walks the fixed-max-prime prefix DFS down to `splitDepth`, checking that every unpruned
    branch at depth 0 matches a declared `SmoothnessShardSpec` in `specs`. -/
def checkFixedMaxPrimeSkeletonAux (pTarget p2Min : Nat) (specs : List SmoothnessShardSpec)
    (split17 : Bool := false) (split7 : Bool := false) :
    Nat → List Nat → Nat → Nat → Nat → List Nat →
    Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | depth, rest, sufNum, sufDen, remLen, chosen,
    has3, has5, has7, has11, has19, hasP2, v3Fixed4, v7Fixed2, v7Fixed4, v17Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && match rest with | [] => true | p :: _ => Nat.blt 7 p
    cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
      (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add count remLen
         let omegaPruned :=
           cond has3
             (cond no5
               (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5
                 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (cond no7
                   (Nat.blt maxCount 12)
                   (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND)))
               false)
         cond omegaPruned true
           (cond (isEarlyOverflow lNum lDen) true
             (match depth with
              | 0 =>
                memShardSpec
                  { restPrimes := rest, chosen := chosen,
                    has3 := has3, has5 := has5, v3Fixed4 := v3Fixed4,
                    v7Fixed2 := v7Fixed2, v7Fixed4 := v7Fixed4, v17Fixed2 := v17Fixed2,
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
                  let nextHasP2 := hasP2 || Nat.ble p2Min p
                  cond (Nat.beq p 3)
                    (let lN3 := fixedMaxPrimeInitLNum true pTarget
                     let lD3 := fixedMaxPrimeInitLDen true pTarget
                     checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                       ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 has7 has11 has19 nextHasP2 true false false false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                       (Nat.mul lN3 SIGMA_3_4) (Nat.mul lD3 POW_3_4)
                       nextMask nextBit &&
                     checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                       ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 has7 has11 has19 nextHasP2 false false false false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 3) (Nat.mul uDen 2)
                       (Nat.mul lN3 SIGMA_3_12) (Nat.mul lD3 POW_3_12)
                       nextMask nextBit &&
                     checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                       ps nextSufNum nextSufDen nextRemLen
                       chosen false has5 has7 has11 has19 hasP2 false false false false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (cond (Nat.beq p 7 && split7)
                      (cond (!has3)
                         (checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                            ps nextSufNum nextSufDen nextRemLen
                            (7 :: chosen) false has5 true has11 has19 nextHasP2
                            v3Fixed4 true false false
                            nextCount nextENum nextEDen
                            (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                            (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                            nextMask nextBit)
                         true &&
                       checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) has3 has5 true has11 has19 nextHasP2
                         v3Fixed4 false true false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum SIGMA_7_4) (Nat.mul uDen POW_7_4)
                         (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                         nextMask nextBit &&
                       checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                         ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) has3 has5 true has11 has19 nextHasP2
                         v3Fixed4 false false false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum 7) (Nat.mul uDen 6)
                         (Nat.mul lNum SIGMA_7_8) (Nat.mul lDen POW_7_8)
                         nextMask nextBit &&
                       checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                         ps nextSufNum nextSufDen nextRemLen
                         chosen has3 has5 false has11 has19 hasP2
                         v3Fixed4 false false false
                         count eNum eDen uNum uDen lNum lDen mask nextBit)
                      (cond (Nat.beq p 7 && !has3)
                        (checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                           ps nextSufNum nextSufDen nextRemLen
                           (7 :: chosen) false has5 true has11 has19 nextHasP2
                           v3Fixed4 true false false
                           nextCount nextENum nextEDen
                           (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                           (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                           nextMask nextBit &&
                         checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                           ps nextSufNum nextSufDen nextRemLen
                           (7 :: chosen) false has5 true has11 has19 nextHasP2
                           v3Fixed4 false false false
                           nextCount nextENum nextEDen
                           (Nat.mul uNum 7) (Nat.mul uDen 6)
                           (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                           nextMask nextBit &&
                         checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                           ps nextSufNum nextSufDen nextRemLen
                           chosen false has5 false has11 has19 hasP2
                           v3Fixed4 false false false
                           count eNum eDen uNum uDen lNum lDen mask nextBit)
                        (cond (Nat.beq p 17 && split17)
                          (checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                             ps nextSufNum nextSufDen nextRemLen
                             (17 :: chosen) has3 has5 has7 has11 has19 nextHasP2
                             v3Fixed4 v7Fixed2 v7Fixed4 true
                             nextCount nextENum nextEDen
                             (Nat.mul uNum SIGMA_17_2) (Nat.mul uDen POW_17_2)
                             (Nat.mul lNum SIGMA_17_2) (Nat.mul lDen POW_17_2)
                             nextMask nextBit &&
                           checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                             ps nextSufNum nextSufDen nextRemLen
                             (17 :: chosen) has3 has5 has7 has11 has19 nextHasP2
                             v3Fixed4 v7Fixed2 v7Fixed4 false
                             nextCount nextENum nextEDen
                             (Nat.mul uNum 17) (Nat.mul uDen 16)
                             (Nat.mul lNum SIGMA_17_8) (Nat.mul lDen POW_17_8)
                             nextMask nextBit &&
                           checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                             ps nextSufNum nextSufDen nextRemLen
                             chosen has3 has5 has7 has11 has19 hasP2
                             v3Fixed4 v7Fixed2 v7Fixed4 false
                             count eNum eDen uNum uDen lNum lDen mask nextBit)
                          (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                           let incOk :=
                             cond forbidden true
                               (let e0 := minExpFor has3 p
                                let powP := Nat.pow p e0
                                let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                                checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                                  ps nextSufNum nextSufDen nextRemLen
                                  (p :: chosen) has3 (has5 || Nat.beq p 5) (has7 || Nat.beq p 7)
                                  (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) nextHasP2
                                  v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                                  nextCount nextENum nextEDen
                                  (Nat.mul uNum p) (Nat.mul uDen pm1)
                                  (Nat.mul lNum sigP) (Nat.mul lDen powP)
                                  nextMask nextBit)
                           incOk &&
                           checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d
                             ps nextSufNum nextSufDen nextRemLen
                             chosen has3 has5 has7 has11 has19 hasP2
                             v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                             count eNum eDen uNum uDen lNum lDen mask nextBit))))))))

/-- Pure-kernel skeleton verifier for fixed-max-prime refutation of `P^+(N) = pTarget`
    with `P_2^+(N) ≥ p2Min`, starting with `pTarget` forced into `chosen`. -/
def checkFixedMaxPrimeSkeleton (pTarget p2Min : Nat) (primes : List Nat) (splitDepth : Nat)
    (specs : List SmoothnessShardSpec) (split17 : Bool := false) (split7 : Bool := false) : Bool :=
  Nat.blt 19 pTarget &&
  isPrimeBool pTarget &&
  Nat.beq (Nat.mod pTarget 2) 1 &&
  checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 splitDepth primes
    (prodList primes) (prodPredList primes) primes.length
    [pTarget] false false false false false false false false false false
    1 pTarget (Nat.sub pTarget 1) pTarget (Nat.sub pTarget 1)
    (fixedMaxPrimeInitLNum false pTarget) (fixedMaxPrimeInitLDen false pTarget) 0 1

/-- Pure-kernel shard verifier invoked by each independent incremental shard module via `rfl`. -/
def checkFixedMaxPrimeShard (pTarget p2Min fuel : Nat) (st : ShardState)
    (certs : BTree SubsetStraddleCert) (split17 : Bool := false) (split7 : Bool := false) : Bool :=
  checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
    st.restPrimes (prodList st.restPrimes) (prodPredList st.restPrimes)
    st.restPrimes.length st.chosen st.has3 st.has5
    (memNat 7 st.chosen) (memNat 11 st.chosen) (memNat 19 st.chosen)
    (hasPrimeBelowGe p2Min pTarget st.chosen)
    st.v3Fixed4 st.v7Fixed2 st.v7Fixed4 st.v17Fixed2 st.count
    st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit

end UALBF.QPN.SmoothnessStraddle
