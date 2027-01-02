import Quasiperfect.Kernel.Div3Omega8Core.Leaves
/-!
# Pure-Kernel 7-Prime Reflective Verifier Core (`3 ∣ N ∧ ω(N) = 7`)

Zero-Mathlib wheel-sweep and unified fuel-indexed tree checkers over
`UALBF.Kernel.RefutationTree`, re-exporting `Quasiperfect.Kernel.Div3Omega8Core.Leaves`.
-/

namespace UALBF.QPN.Div3Omega8

/-! ### Part 4b: Generalized `rem = 2` Wheel-Sweep Helpers (`twoPrimeSweep`) -/

abbrev checkHiLoop := UALBF.QPN.ReflectiveCertCore.checkHiLoop
abbrev checkRangeLU := UALBF.QPN.ReflectiveCertCore.checkRangeLU

def isSmallCompWheel (n : Nat) : Bool :=
  cond (Nat.ble n 23) false
    (cond (Nat.beq (Nat.mod n 7) 0) true
      (cond (Nat.beq (Nat.mod n 11) 0) true
        (cond (Nat.beq (Nat.mod n 13) 0) true
          (cond (Nat.beq (Nat.mod n 17) 0) true
            (cond (Nat.beq (Nat.mod n 19) 0) true
              (Nat.beq (Nat.mod n 23) 0))))))

def checkTwoPrimeFast (useEuler : Bool) (eNum eDen ln ld un ud pMin x : Nat) : Bool :=
  cond (isSmallCompWheel x) true
    (cond (cond useEuler (isEulerCeilingExceeded (Nat.mul eNum x) (Nat.mul eDen (Nat.sub x 1))) false) true
      (let x2 := Nat.mul x x
       let s2 := Nat.add (Nat.add x2 x) 1
       cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
         (let m8 := Nat.mod x 8
          let m3 := Nat.mod x 3
          cond (Nat.beq m8 5)
            (let x4 := Nat.mul x2 x2
             let x6 := Nat.mul x4 x2
             let s6 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add x6 (Nat.mul x4 x)) x4) (Nat.mul x2 x)) x2) x) 1
             cond (checkRangeLU (Nat.mul ln s6) (Nat.mul ld x6) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
               (isComposite x))
            (cond (Nat.beq m8 3 || Nat.beq m3 1)
              (let x4 := Nat.mul x2 x2
               let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
               cond (checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
                 (isComposite x))
              (cond (isComposite x) true
                (cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un s2) (Nat.mul ud x2) pMin x)
                  (let x4 := Nat.mul x2 x2
                   let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
                   checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x)
                  false))))))

def checkTwoPrimeWheel {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (cond (checkTwoPrimeFast useEuler eNum eDen ln ld un ud pMin x) true
        (memBTree x exceptions)))

abbrev checkWheelBlock {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi base : Nat) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkWheelBlock
    (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi) base

abbrev sweepWheel {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi : Nat) : Nat → Nat → Bool :=
  UALBF.QPN.ReflectiveCertCore.sweepWheel
    (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi) hi

def checkTwoPrimeSweepHeader {α : Type} (st : PartitionState)
    (ln ld un ud lo hi depth : Nat) (exceptions : BTree α) : Bool :=
  let lN := lNumOf st.entries
  let lD := lDenOf st.entries
  let uN := uNumOf st.entries
  let uD := uDenOf st.entries
  let eN := eNumOf st.entries
  let eD := eDenOf st.entries
  let lm := Nat.sub lo 1
  let lm2 := Nat.mul lm lm
  let base0 := Nat.mul 30 (Nat.div lo 30)
  let useEuler := isEulerCeilingExceeded (Nat.mul eN lo) (Nat.mul eD (Nat.sub lo 1))
  Nat.beq st.rem 2 &&
  Nat.ble 7 lo &&
  Nat.blt 0 ld && Nat.blt 0 ud &&
  Nat.ble (Nat.mul ln lD) (Nat.mul lN ld) &&
  Nat.ble (Nat.mul uN ud) (Nat.mul un uD) &&
  Nat.ble uN (Nat.mul 2 uD) &&
  Nat.blt st.lastP lo &&
  Nat.ble lo hi &&
  (Nat.ble lm st.lastP ||
   isAbundantNat (Nat.mul ln (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul ld lm2) lD) &&
  Nat.ble (Nat.mul (Nat.mul un (Nat.add hi 1)) (Nat.add hi 1))
    (Nat.mul (Nat.mul (Nat.mul 2 ud) hi) hi) &&
  Nat.blt hi (Nat.add base0 (Nat.mul 30 (Nat.shiftLeft 1 depth))) &&
  cond (Nat.blt 1000000000000000000 lD)
    (sweepWheel useEuler eN eD ln ld un ud 1000000000000000000 exceptions lo hi depth base0)
    (cond (Nat.blt 1000000000000 lD)
      (sweepWheel useEuler eN eD ln ld un ud 1000000000000 exceptions lo hi depth base0)
      (cond (Nat.blt 2000000 lD)
        (sweepWheel useEuler eN eD ln ld un ud 2000000 exceptions lo hi depth base0)
        (sweepWheel useEuler eN eD ln ld un ud 1 exceptions lo hi depth base0)))

def checkLastPrimeRange (st : PartitionState) (lo hi : Nat) (wits : List (Nat × P7Witness)) : Bool :=
  Nat.beq st.rem 1 &&
  Nat.blt st.lastP lo &&
  Nat.ble (Nat.mul (uNumOf st.entries) (Nat.add hi 1)) (Nat.mul (Nat.mul 2 (uDenOf st.entries)) hi) &&
  (cond (Nat.blt hi lo)
    (let h2 := Nat.mul hi hi
     Nat.ble hi st.lastP ||
     isAbundantNat
       (Nat.mul (lNumOf st.entries) (Nat.add (Nat.add h2 hi) 1))
       (Nat.mul (lDenOf st.entries) h2)
       (lDenOf st.entries))
    (let lm := Nat.sub lo 1
     let lm2 := Nat.mul lm lm
     (Nat.ble lm st.lastP ||
      isAbundantNat
        (Nat.mul (lNumOf st.entries) (Nat.add (Nat.add lm2 lm) 1))
        (Nat.mul (lDenOf st.entries) lm2)
        (lDenOf st.entries)) &&
     checkP7Range st.entries (lNumOf st.entries) (lDenOf st.entries)
       (uNumOf st.entries) (uDenOf st.entries) (lDenOf st.entries)
       wits (Nat.add (Nat.sub hi lo) 1) lo))

def checkBranchesFuel (checkChild : Div3Cert → PartitionState → Bool) :
    List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert) → PartitionState → Nat → Bool
  | [], _, _ => true
  | (p, eInit, wits, child) :: rest, st, T =>
    let eMin := minExpForDiv3 p
    Nat.blt st.lastP p && Nat.blt p T &&
    Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
    checkEvenRange st.entries p wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
    checkChild child
      { entries := { p := p, e := eInit, fixed := false } :: st.entries
        lastP := p
        rem := Nat.sub st.rem 1 } &&
    checkBranchesFuel checkChild rest st T

def checkSweepExceptionsFuel (checkChild : Div3Cert → PartitionState → Bool) :
    BTree (Nat × List (Nat × ExpWitness) × Div3Cert) → PartitionState → Bool
  | .empty, _ => true
  | .node k (eInit, wits, child) l r, st =>
    let eMin := minExpForDiv3 k
    Nat.blt st.lastP k &&
    Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
    checkEvenRange st.entries k wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
    checkChild child
      { entries := { p := k, e := eInit, fixed := false } :: st.entries
        lastP := k
        rem := Nat.sub st.rem 1 } &&
    checkSweepExceptionsFuel checkChild l st &&
    checkSweepExceptionsFuel checkChild r st

def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Pure-kernel guard for the isolated conditional leaf `.div3AssumeNotFermatHighExp`. -/
def checkFermatHighExpState (st : PartitionState) : Bool :=
  let card7 := Nat.beq (Nat.add st.entries.length st.rem) 7
  let has35 := hasEntryGe 3 12 st.entries && hasEntryGe 5 16 st.entries
  let lN := lNumOf st.entries
  let lD := lDenOf st.entries
  let uN := uNumOf st.entries
  let uD := uDenOf st.entries
  let twoLD := Nat.mul 2 lD
  let fermat5 :=
    Nat.beq st.rem 2 &&
    Nat.ble 65537 st.lastP &&
    has35 &&
    hasEntryGe 17 8 st.entries &&
    hasEntryGe 257 16 st.entries &&
    hasEntryGe 65537 10 st.entries
  let nearTwoTail4 :=
    Nat.beq st.rem 3 &&
    hasPrime 3 st.entries &&
    hasPrime 5 st.entries &&
    Nat.blt uN (Nat.mul 2 uD) &&
    Nat.blt lN twoLD &&
    Nat.ble (Nat.mul (Nat.sub twoLD lN) 100) lD
  let nearTwoTail5 :=
    Nat.beq st.rem 2 &&
    hasPrime 3 st.entries &&
    hasPrime 5 st.entries &&
    Nat.blt uN (Nat.mul 2 uD) &&
    Nat.blt lN twoLD &&
    Nat.ble (Nat.mul (Nat.sub twoLD lN) 50000) (Nat.mul 4 lD)
  card7 && (fermat5 || nearTwoTail4 || nearTwoTail5)

/-! ### Part 5: Unified Fuel-Indexed Tree Checker -/

/-- Unified pure-kernel fuel-indexed checker for `Div3Cert` (`RefutationTree`),
    parameterized by `allowFermat` and optional shard specifications `specsOpt`. -/
def checkTreeFuel (allowFermat : Bool) (specsOpt : Option (List ShardSpec)) :
    Nat → Div3Cert → PartitionState → Bool
  | 0, _, _ => false
  | fuel + 1, tree, st =>
    match tree with
    | UALBF.Kernel.RefutationTree.leaf (.div3Leaf reason) => checkLeaf reason st
    | UALBF.Kernel.RefutationTree.shardRef shardId =>
      match specsOpt with
      | none => false
      | some specs =>
        match findShardSpec specs shardId with
        | some spec => beqState spec.expectedState st
        | none => false
    | UALBF.Kernel.RefutationTree.leaf .assumeNotFermatHighExp =>
      cond allowFermat (checkFermatHighExpState st) false
    | UALBF.Kernel.RefutationTree.leaf (.compression leaf) =>
      UALBF.Certificate.checkEntriesCompressionLeaf false st.entries (Nat.add st.lastP 1)
        (some st.rem) leaf
    | UALBF.Kernel.RefutationTree.splitExp idx eNext wits cEq cGe =>
      match st.entries[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange st.entries x.p wits
          (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        checkTreeFuel allowFermat specsOpt fuel cEq
          { st with entries := updateEntry idx x.e true st.entries } &&
        checkTreeFuel allowFermat specsOpt fuel cGe
          { st with entries := updateEntry idx eNext false st.entries }
    | UALBF.Kernel.RefutationTree.branchNext ps T cTail =>
      Nat.ble 1 st.rem &&
      Nat.blt st.lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
      checkBranchesFuel (checkTreeFuel allowFermat specsOpt fuel) ps st T &&
      checkTreeFuel allowFermat specsOpt fuel cTail { st with lastP := Nat.sub T 1 }
    | UALBF.Kernel.RefutationTree.leaf (.lastPrimeRange lo hi wits) =>
      checkLastPrimeRange st lo hi wits
    | UALBF.Kernel.RefutationTree.sweepRange ln ld un ud lo hi depth exceptions =>
      checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions &&
      checkSweepExceptionsFuel (checkTreeFuel allowFermat specsOpt fuel) exceptions st
    | UALBF.Kernel.RefutationTree.leaf (.multilinearResolve lifts) =>
      match applyMultilinearLifts lifts st.entries with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')
    | _ => false

def checkNodeFuel (fuel : Nat) (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkTreeFuel false none fuel tree st

def checkNode (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkNodeFuel 64 tree st

def checkSkeletonNodeFuel (fuel : Nat) (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) : Bool :=
  checkTreeFuel false (some specs) fuel tree st

def checkSkeletonNode (tree : Div3Cert) (st : PartitionState) (specs : List ShardSpec) : Bool :=
  checkSkeletonNodeFuel 64 tree st specs

def checkShardTree (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkNode tree st

def checkDiv3Omega8 (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert) : Bool :=
  checkSkeletonNode root PartitionState.root specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedState
    | none => false

def checkConditionalNodeFuel (fuel : Nat) (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkTreeFuel true none fuel tree st

def checkConditionalNode (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkConditionalNodeFuel 64 tree st

def checkConditionalSkeletonNodeFuel (fuel : Nat) (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) : Bool :=
  checkTreeFuel true (some specs) fuel tree st

def checkConditionalSkeletonNode (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) : Bool :=
  checkConditionalSkeletonNodeFuel 64 tree st specs

def checkConditionalShardTree (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkConditionalNode tree st

def checkDiv3Omega8Conditional (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert) : Bool :=
  checkConditionalSkeletonNode root PartitionState.root specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkConditionalShardTree shardTree spec.expectedState
    | none => false

end UALBF.QPN.Div3Omega8
