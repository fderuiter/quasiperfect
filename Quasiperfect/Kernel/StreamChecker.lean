import Quasiperfect.Kernel.Core
import NumberTheory.Attributes
/-!
# UALBF Formally Verified Streaming Shard Checker

Pure, total, Mathlib-free Lean 4 streaming state machine for verifying sharded
`CertTree` JSON streams in a single pass with `O(depth)` stack memory.

Key security guarantees proved in this module:
1. **Unique object keys**: every known field of every `CertTree` node (`leaf`,
   `shard_ref`, `split_prime_power`, `split_min_prime`, `branch_next_prime`,
   `split_bipartition`) and every child object (`{p, tree}`, `{z, tree}`) can be
   supplied at most once; duplicate keys are rejected immediately.
2. **Canonical parameter finalization**: node parameters (`p`, `e`, `p_cert`,
   `p_max`, `z_max`, and child keys `p` or `z`) must be finalized and locked
   before any child subtree begins; late or duplicate parameter updates are
   unconditionally rejected.
3. **Machine-checked soundness (`runStream_sound`)**: acceptance by
   `runStreamCheck` implies that the event stream parses to a `CertTree`
   satisfying `UALBF.Certificate.checkShardTreeWithSpecs tree rootCtx bound sortedSpecs level = true`.
-/

namespace UALBF.Certificate.StreamChecker

open UALBF.Certificate

/-! ### Part 1: Typed Shard Stream Events -/

/-- Distinguishes the two next-prime branching node variants. -/
inductive MinPrimeKind where
  | splitMinPrime
  | branchNextPrime
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Typed event stream produced by a minimal JSON byte-stream tokenizer for a `CertTree`. -/
inductive ShardEvent where
  -- Node openings (emitted once `"node": "<kind>"` is read)
  | startLeaf
  | startShardRef
  | startSplitPrimePower
  | startMinPrime (kind : MinPrimeKind)
  | startSplitBipartition
  -- Leaf and shard_ref fields
  | setLeafReason (reason : LeafReason)
  | setShardId (shardId : String)
  -- split_prime_power parameters and child-field transitions
  | setPrimeP (p : Nat)
  | setPrimeE (e : Nat)
  | setPrimeCert (pCert : Option PrimalityCert)
  | beginNotDiv
  | skipNotDiv
  | beginExact
  | beginHigher
  -- split_min_prime / branch_next_prime parameters and child-field transitions
  | setPMax (pMax : Nat)
  | beginNoMore
  | beginMinPrimeChildren
  | startMinPrimeChild
  | setChildP (p : Nat)
  | beginMinPrimeChildTree
  | endMinPrimeChild
  | endMinPrimeChildren
  | beginTail
  -- split_bipartition parameters and child-field transitions
  | setZMax (zMax : Nat)
  | beginBipartitionChildren
  | startBipartitionChild
  | setChildZ (z : Nat)
  | beginBipartitionChildTree
  | endBipartitionChild
  | endBipartitionChildren
  -- Closing the current CertTree node object
  | endNode
  deriving Repr, BEq

/-! ### Part 2: Explicit-Stack Streaming Checker (`O(depth)` Frame Memory) -/

/-- Immutable verification parameters shared across an entire shard stream. -/
structure StreamConfig where
  bound : Nat
  sortedSpecs : Array ShardSpec
  level : Nat
  deriving Repr, Inhabited

/-- Lifecycle of the `"children"` array inside `split_min_prime`, `branch_next_prime`,
    or `split_bipartition`. -/
inductive ChildrenPhase where
  | notStarted
  | inArray
  | inChild (key : Option Nat) (hasTree : Bool)
  | finished
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Per-depth frame stored on the streaming checker stack (no child `CertTree` ASTs retained). -/
inductive StreamFrame where
  | leaf (ctx : BranchCtx) (reason : Option LeafReason)
  | shardRef (ctx : BranchCtx) (shardId : Option String)
  | splitPrimePower
      (ctx : BranchCtx)
      (p : Option Nat)
      (e : Option Nat)
      (pCert : Option (Option PrimalityCert))
      (locked : Bool)
      (hasNotDiv : Bool)
      (hasExact : Bool)
      (hasHigher : Bool)
  | minPrime
      (kind : MinPrimeKind)
      (ctx : BranchCtx)
      (pMax : Option Nat)
      (locked : Bool)
      (hasNoMore : Bool)
      (childrenPhase : ChildrenPhase)
      (hasTail : Bool)
      (childPrimes : List Nat)
  | splitBipartition
      (ctx : BranchCtx)
      (zMax : Option Nat)
      (locked : Bool)
      (childrenPhase : ChildrenPhase)
      (childZs : List Nat)
  deriving Repr, BEq, Inhabited

/-- Top-level mode of the streaming state machine. -/
inductive StreamMode where
  | expectNode (ctx : BranchCtx)
  | active
  | done
  deriving Repr, BEq, Inhabited

/-- Complete streaming checker state (`O(depth)` stack frames). -/
structure StreamState where
  mode : StreamMode
  stack : List StreamFrame
  deriving Repr, BEq, Inhabited

/-- Initial streaming checker state expecting a root `CertTree` under `rootCtx`. -/
def StreamState.init (rootCtx : BranchCtx) : StreamState :=
  { mode := .expectNode rootCtx, stack := [] }

/-- Extract the branch context owned by a streaming frame. -/
def StreamFrame.ctx : StreamFrame → BranchCtx
  | .leaf c _ => c
  | .shardRef c _ => c
  | .splitPrimePower c _ _ _ _ _ _ _ => c
  | .minPrime _ c _ _ _ _ _ _ => c
  | .splitBipartition c _ _ _ _ => c

/-- Header validity predicate for `split_prime_power`, matching `checkShardTreeWithSpecs`. -/
def validPrimePowerHeader (ctx : BranchCtx) (p e : Nat) (pCert : Option PrimalityCert) : Bool :=
  isPrimeWithWitness p pCert &&
  Nat.beq (Nat.mod p 2) 1 &&
  Nat.ble 1 e &&
  !ctx.hasExactPrime p &&
  !(ctx.excluded.any (fun q => Nat.beq q p))

/-- Branch-shape precondition for `split_prime_power` (either `hasHigherDiv p (2*e)` or `e = 1`
    with no prior higher divisibility constraint on `p`). -/
def validPrimePowerMode (ctx : BranchCtx) (p e : Nat) : Bool :=
  cond (ctx.hasHigherDiv p (Nat.mul 2 e)) true
    (Nat.beq e 1 && !ctx.hasAnyHigherPrime p)

/-- Context precondition for `split_min_prime` / `branch_next_prime`. -/
def validMinPrimeCtx (ctx : BranchCtx) : Bool :=
  let m := nextOdd ctx.minPrime
  ctx.higherDivs.isEmpty &&
  ctx.fixedSuffix.isNone &&
  Nat.blt 0 ctx.prefixProd &&
  Nat.ble 3 m

/-- Child prime validity predicate for `split_min_prime` / `branch_next_prime`. -/
def validMinPrimeChild (ctx : BranchCtx) (pMax cp : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  isPrimeBool cp &&
  Nat.beq (Nat.mod cp 2) 1 &&
  Nat.ble m cp &&
  Nat.ble cp pMax &&
  !ctx.hasExactPrime cp &&
  !(ctx.excluded.any (fun q => Nat.beq q cp))

/-- Context + `z_max` precondition for `split_bipartition`. -/
def validBipartitionBound (ctx : BranchCtx) (bound zMax : Nat) : Bool :=
  let zm1 := Nat.add zMax 1
  !(Nat.beq ctx.prefixProd 0) &&
  Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1)

/-- Query used by the IO tokenizer to determine whether a `not_div` JSON field in the
    current `split_prime_power` frame is dead (`ctx.hasHigherDiv p (2*e) = true`) and
    may be skipped via `.skipNotDiv` without descending into its JSON subtree. -/
def StreamState.shouldSkipNotDiv (st : StreamState) : Bool :=
  match st.mode, st.stack with
  | .active, .splitPrimePower ctx (some pv) (some ev) _ _ false _ _ :: _ =>
    ctx.hasHigherDiv pv (Nat.mul 2 ev)
  | _, _ => false

/-- Pop the completed top frame and transition to `.done` (if root) or `.active` (if parent exists). -/
private def popCompletedFrame : List StreamFrame → StreamState
  | [] => { mode := .done, stack := [] }
  | parent :: rest => { mode := .active, stack := parent :: rest }

/-- Lock and validate `(p, e, p_cert)` on a `split_prime_power` frame before any child runs. -/
private def lockPrimePowerParams (ctx : BranchCtx) (pOpt eOpt : Option Nat)
    (pCertOpt : Option (Option PrimalityCert)) : Except String (Nat × Nat) :=
  match pOpt, eOpt with
  | some pv, some ev =>
    let cert := pCertOpt.getD none
    if !validPrimePowerHeader ctx pv ev cert then
      Except.error s!"split_prime_power invalid parameters or primality witness (p={pv}, e={ev})"
    else if !validPrimePowerMode ctx pv ev then
      Except.error s!"split_prime_power(p={pv}, e={ev}) invalid higherDivs/exponent precondition"
    else
      Except.ok (pv, ev)
  | _, _ =>
    Except.error "split_prime_power child appeared before 'p' and 'e' were finalized"

/-- Single total transition step of the streaming shard checker. -/
def stepStream (cfg : StreamConfig) (st : StreamState) (ev : ShardEvent) :
    Except String StreamState :=
  match st.mode, ev, st.stack with
  -- Opening a new CertTree node when expecting one
  | .expectNode ctx, .startLeaf, rest =>
    Except.ok { mode := .active, stack := .leaf ctx none :: rest }
  | .expectNode ctx, .startShardRef, rest =>
    Except.ok { mode := .active, stack := .shardRef ctx none :: rest }
  | .expectNode ctx, .startSplitPrimePower, rest =>
    Except.ok {
      mode := .active
      stack := .splitPrimePower ctx none none none false false false false :: rest
    }
  | .expectNode ctx, .startMinPrime kind, rest =>
    if !validMinPrimeCtx ctx then
      Except.error "split_min_prime/branch_next_prime requires empty higherDivs, no fixedSuffix, prefixProd > 0, and nextOdd(minPrime) >= 3"
    else
      Except.ok {
        mode := .active
        stack := .minPrime kind ctx none false false .notStarted false [] :: rest
      }
  | .expectNode ctx, .startSplitBipartition, rest =>
    if Nat.beq ctx.prefixProd 0 then
      Except.error "split_bipartition requires prefixProd > 0"
    else
      Except.ok {
        mode := .active
        stack := .splitBipartition ctx none false .notStarted [] :: rest
      }
  | .expectNode _, _, _ =>
    Except.error "Expected start of CertTree node"

  -- Active leaf frame
  | .active, .setLeafReason r, .leaf ctx none :: rest =>
    Except.ok { mode := .active, stack := .leaf ctx (some r) :: rest }
  | .active, .setLeafReason _, .leaf _ (some _) :: _ =>
    Except.error "Duplicate 'reason' key in leaf node"
  | .active, .endNode, .leaf ctx (some r) :: rest =>
    if checkLeaf r ctx cfg.bound then
      Except.ok (popCompletedFrame rest)
    else
      Except.error "Leaf refutation check failed"
  | .active, .endNode, .leaf _ none :: _ =>
    Except.error "Missing 'reason' field in leaf node"

  -- Active shard_ref frame
  | .active, .setShardId sid, .shardRef ctx none :: rest =>
    Except.ok { mode := .active, stack := .shardRef ctx (some sid) :: rest }
  | .active, .setShardId _, .shardRef _ (some _) :: _ =>
    Except.error "Duplicate 'shard_id' key in shard_ref node"
  | .active, .endNode, .shardRef ctx (some sid) :: rest =>
    if Nat.beq cfg.level 0 then
      Except.error s!"shard_ref '{sid}' is not permitted at shard level 0"
    else
      match findShardSpecSorted cfg.sortedSpecs sid with
      | none =>
        Except.error s!"shard_ref '{sid}' not found in manifest shard specs"
      | some spec =>
        if spec.expectedCtx == ctx && Nat.blt spec.level cfg.level then
          Except.ok (popCompletedFrame rest)
        else
          Except.error s!"shard_ref '{sid}' expected_ctx or level mismatch"
  | .active, .endNode, .shardRef _ none :: _ =>
    Except.error "Missing 'shard_id' field in shard_ref node"

  -- Active split_prime_power frame
  | .active, .setPrimeP v, .splitPrimePower ctx pOpt eOpt certOpt locked hasND hasEx hasHi :: rest =>
    if locked then
      Except.error "Parameter 'p' in split_prime_power appeared after parameters were locked"
    else if pOpt.isSome then
      Except.error "Duplicate 'p' key in split_prime_power"
    else
      Except.ok {
        mode := .active
        stack := .splitPrimePower ctx (some v) eOpt certOpt false hasND hasEx hasHi :: rest
      }
  | .active, .setPrimeE v, .splitPrimePower ctx pOpt eOpt certOpt locked hasND hasEx hasHi :: rest =>
    if locked then
      Except.error "Parameter 'e' in split_prime_power appeared after parameters were locked"
    else if eOpt.isSome then
      Except.error "Duplicate 'e' key in split_prime_power"
    else
      Except.ok {
        mode := .active
        stack := .splitPrimePower ctx pOpt (some v) certOpt false hasND hasEx hasHi :: rest
      }
  | .active, .setPrimeCert c, .splitPrimePower ctx pOpt eOpt certOpt locked hasND hasEx hasHi :: rest =>
    if locked then
      Except.error "Parameter 'p_cert' in split_prime_power appeared after parameters were locked"
    else if certOpt.isSome then
      Except.error "Duplicate 'p_cert' key in split_prime_power"
    else
      Except.ok {
        mode := .active
        stack := .splitPrimePower ctx pOpt eOpt (some c) false hasND hasEx hasHi :: rest
      }
  | .active, .skipNotDiv, .splitPrimePower ctx pOpt eOpt certOpt _ hasND hasEx hasHi :: rest =>
    if hasND then
      Except.error "Duplicate 'not_div' key in split_prime_power"
    else
      match lockPrimePowerParams ctx pOpt eOpt certOpt with
      | .error err => Except.error err
      | .ok (pv, ev) =>
        if ctx.hasHigherDiv pv (Nat.mul 2 ev) then
          Except.ok {
            mode := .active
            stack := .splitPrimePower ctx (some pv) (some ev) certOpt true true hasEx hasHi :: rest
          }
        else
          Except.error "Cannot skip 'not_div' when higherDivs does not contain (p, 2*e)"
  | .active, .beginNotDiv, .splitPrimePower ctx pOpt eOpt certOpt _ hasND hasEx hasHi :: rest =>
    if hasND then
      Except.error "Duplicate 'not_div' key in split_prime_power"
    else
      match lockPrimePowerParams ctx pOpt eOpt certOpt with
      | .error err => Except.error err
      | .ok (pv, ev) =>
        if ctx.hasHigherDiv pv (Nat.mul 2 ev) then
          Except.error "Unexpected 'not_div' traversal when higherDivs already contains (p, 2*e)"
        else
          Except.ok {
            mode := .expectNode (ctx.withExcluded pv)
            stack := .splitPrimePower ctx (some pv) (some ev) certOpt true true hasEx hasHi :: rest
          }
  | .active, .beginExact, .splitPrimePower ctx pOpt eOpt certOpt _ hasND hasEx hasHi :: rest =>
    if hasEx then
      Except.error "Duplicate 'exact' key in split_prime_power"
    else
      match lockPrimePowerParams ctx pOpt eOpt certOpt with
      | .error err => Except.error err
      | .ok (pv, ev) =>
        Except.ok {
          mode := .expectNode (ctx.withExact pv ev)
          stack := .splitPrimePower ctx (some pv) (some ev) certOpt true hasND true hasHi :: rest
        }
  | .active, .beginHigher, .splitPrimePower ctx pOpt eOpt certOpt _ hasND hasEx hasHi :: rest =>
    if hasHi then
      Except.error "Duplicate 'higher' key in split_prime_power"
    else
      match lockPrimePowerParams ctx pOpt eOpt certOpt with
      | .error err => Except.error err
      | .ok (pv, ev) =>
        Except.ok {
          mode := .expectNode (ctx.withHigher pv ev)
          stack := .splitPrimePower ctx (some pv) (some ev) certOpt true hasND hasEx true :: rest
        }
  | .active, .endNode, .splitPrimePower ctx (some pv) (some ev) _ true hasND hasEx hasHi :: rest =>
    if !hasEx then
      Except.error "Missing 'exact' child in split_prime_power"
    else if !hasHi then
      Except.error "Missing 'higher' child in split_prime_power"
    else if !ctx.hasHigherDiv pv (Nat.mul 2 ev) && !hasND then
      Except.error "Missing 'not_div' child in split_prime_power"
    else
      Except.ok (popCompletedFrame rest)
  | .active, .endNode, .splitPrimePower _ _ _ _ _ _ _ _ :: _ =>
    Except.error "Incomplete split_prime_power node"

  -- Active split_min_prime / branch_next_prime frame
  | .active, .setPMax v, .minPrime kind ctx pMaxOpt locked hasNM phase hasTail cps :: rest =>
    if locked || phase != .notStarted then
      Except.error "Parameter 'p_max' in split_min_prime/branch_next_prime appeared after parameters were locked"
    else if pMaxOpt.isSome then
      Except.error "Duplicate 'p_max' key in split_min_prime/branch_next_prime"
    else
      Except.ok {
        mode := .active
        stack := .minPrime kind ctx (some v) false hasNM .notStarted hasTail cps :: rest
      }
  | .active, .beginNoMore, .minPrime kind ctx (some pm) _ hasNM phase hasTail cps :: rest =>
    if hasNM then
      Except.error "Duplicate 'no_more' key in split_min_prime/branch_next_prime"
    else if phase != .notStarted && phase != .finished then
      Except.error "Unexpected 'no_more' while inside 'children' array"
    else
      Except.ok {
        mode := .expectNode (ctx.withFixedSuffix 1)
        stack := .minPrime kind ctx (some pm) true true phase hasTail cps :: rest
      }
  | .active, .beginNoMore, .minPrime _ _ none _ _ _ _ _ :: _ =>
    Except.error "Child 'no_more' appeared before 'p_max' was finalized"
  | .active, .beginMinPrimeChildren, .minPrime kind ctx (some pm) _ hasNM phase hasTail cps :: rest =>
    match phase with
    | .notStarted =>
      Except.ok {
        mode := .active
        stack := .minPrime kind ctx (some pm) true hasNM .inArray hasTail cps :: rest
      }
    | _ =>
      Except.error "Duplicate or misplaced 'children' key in split_min_prime/branch_next_prime"
  | .active, .beginMinPrimeChildren, .minPrime _ _ none _ _ _ _ _ :: _ =>
    Except.error "Field 'children' appeared before 'p_max' was finalized"
  | .active, .startMinPrimeChild, .minPrime kind ctx (some pm) true hasNM .inArray hasTail cps :: rest =>
    Except.ok {
      mode := .active
      stack := .minPrime kind ctx (some pm) true hasNM (.inChild none false) hasTail cps :: rest
    }
  | .active, .setChildP cp, .minPrime kind ctx (some pm) true hasNM (.inChild none false) hasTail cps :: rest =>
    if !validMinPrimeChild ctx pm cp then
      Except.error s!"Invalid child prime p={cp} in split_min_prime/branch_next_prime (p_max={pm})"
    else
      Except.ok {
        mode := .active
        stack := .minPrime kind ctx (some pm) true hasNM (.inChild (some cp) false) hasTail cps :: rest
      }
  | .active, .setChildP _, .minPrime _ _ _ _ _ (.inChild (some _) _) _ _ :: _ =>
    Except.error "Duplicate 'p' key in split_min_prime/branch_next_prime child object"
  | .active, .beginMinPrimeChildTree,
      .minPrime kind ctx (some pm) true hasNM (.inChild (some cp) false) hasTail cps :: rest =>
    Except.ok {
      mode := .expectNode (ctx.withMinPrimeChoice cp)
      stack := .minPrime kind ctx (some pm) true hasNM (.inChild (some cp) true) hasTail cps :: rest
    }
  | .active, .beginMinPrimeChildTree, .minPrime _ _ _ _ _ (.inChild none _) _ _ :: _ =>
    Except.error "Child 'tree' appeared before 'p' was finalized in split_min_prime/branch_next_prime child"
  | .active, .beginMinPrimeChildTree, .minPrime _ _ _ _ _ (.inChild (some _) true) _ _ :: _ =>
    Except.error "Duplicate 'tree' key in split_min_prime/branch_next_prime child object"
  | .active, .endMinPrimeChild,
      .minPrime kind ctx (some pm) true hasNM (.inChild (some cp) true) hasTail cps :: rest =>
    Except.ok {
      mode := .active
      stack := .minPrime kind ctx (some pm) true hasNM .inArray hasTail (cp :: cps) :: rest
    }
  | .active, .endMinPrimeChildren, .minPrime kind ctx (some pm) true hasNM .inArray hasTail cps :: rest =>
    Except.ok {
      mode := .active
      stack := .minPrime kind ctx (some pm) true hasNM .finished hasTail cps :: rest
    }
  | .active, .beginTail, .minPrime kind ctx (some pm) _ hasNM phase hasTail cps :: rest =>
    if hasTail then
      Except.error "Duplicate 'tail' key in split_min_prime/branch_next_prime"
    else if phase != .notStarted && phase != .finished then
      Except.error "Unexpected 'tail' while inside 'children' array"
    else
      Except.ok {
        mode := .expectNode (ctx.withMinPrime (Nat.add pm 1))
        stack := .minPrime kind ctx (some pm) true hasNM phase true cps :: rest
      }
  | .active, .beginTail, .minPrime _ _ none _ _ _ _ _ :: _ =>
    Except.error "Child 'tail' appeared before 'p_max' was finalized"
  | .active, .endNode, .minPrime _ ctx (some pm) true hasNM phase hasTail cps :: rest =>
    if !hasNM then
      Except.error "Missing 'no_more' in split_min_prime/branch_next_prime"
    else if phase != .finished then
      Except.error "Missing or unclosed 'children' in split_min_prime/branch_next_prime"
    else if !hasTail then
      Except.error "Missing 'tail' in split_min_prime/branch_next_prime"
    else if !allUnassignedPrimesPresent cps.reverse ctx (nextOdd ctx.minPrime) pm then
      Except.error s!"Missing unassigned odd prime child in [{nextOdd ctx.minPrime}, {pm}]"
    else
      Except.ok (popCompletedFrame rest)
  | .active, .endNode, .minPrime _ _ _ _ _ _ _ _ :: _ =>
    Except.error "Incomplete split_min_prime/branch_next_prime node"

  -- Active split_bipartition frame
  | .active, .setZMax v, .splitBipartition ctx zMaxOpt locked phase czs :: rest =>
    if locked || phase != .notStarted then
      Except.error "Parameter 'z_max' in split_bipartition appeared after parameters were locked"
    else if zMaxOpt.isSome then
      Except.error "Duplicate 'z_max' key in split_bipartition"
    else if !validBipartitionBound ctx cfg.bound v then
      Except.error s!"split_bipartition z_max={v} does not cover bound/prefixProd"
    else
      Except.ok {
        mode := .active
        stack := .splitBipartition ctx (some v) false .notStarted czs :: rest
      }
  | .active, .beginBipartitionChildren, .splitBipartition ctx (some zm) _ phase czs :: rest =>
    match phase with
    | .notStarted =>
      Except.ok {
        mode := .active
        stack := .splitBipartition ctx (some zm) true .inArray czs :: rest
      }
    | _ =>
      Except.error "Duplicate or misplaced 'children' key in split_bipartition"
  | .active, .beginBipartitionChildren, .splitBipartition _ none _ _ _ :: _ =>
    Except.error "Field 'children' appeared before 'z_max' was finalized in split_bipartition"
  | .active, .startBipartitionChild, .splitBipartition ctx (some zm) true .inArray czs :: rest =>
    Except.ok {
      mode := .active
      stack := .splitBipartition ctx (some zm) true (.inChild none false) czs :: rest
    }
  | .active, .setChildZ cz, .splitBipartition ctx (some zm) true (.inChild none false) czs :: rest =>
    Except.ok {
      mode := .active
      stack := .splitBipartition ctx (some zm) true (.inChild (some cz) false) czs :: rest
    }
  | .active, .setChildZ _, .splitBipartition _ _ _ (.inChild (some _) _) _ :: _ =>
    Except.error "Duplicate 'z' key in split_bipartition child object"
  | .active, .beginBipartitionChildTree,
      .splitBipartition ctx (some zm) true (.inChild (some cz) false) czs :: rest =>
    Except.ok {
      mode := .expectNode (ctx.withFixedSuffix cz)
      stack := .splitBipartition ctx (some zm) true (.inChild (some cz) true) czs :: rest
    }
  | .active, .beginBipartitionChildTree, .splitBipartition _ _ _ (.inChild none _) _ :: _ =>
    Except.error "Child 'tree' appeared before 'z' was finalized in split_bipartition child"
  | .active, .beginBipartitionChildTree, .splitBipartition _ _ _ (.inChild (some _) true) _ :: _ =>
    Except.error "Duplicate 'tree' key in split_bipartition child object"
  | .active, .endBipartitionChild,
      .splitBipartition ctx (some zm) true (.inChild (some cz) true) czs :: rest =>
    Except.ok {
      mode := .active
      stack := .splitBipartition ctx (some zm) true .inArray (cz :: czs) :: rest
    }
  | .active, .endBipartitionChildren, .splitBipartition ctx (some zm) true .inArray czs :: rest =>
    Except.ok {
      mode := .active
      stack := .splitBipartition ctx (some zm) true .finished czs :: rest
    }
  | .active, .endNode, .splitBipartition ctx (some zm) true phase czs :: rest =>
    if phase != .finished then
      Except.error "Missing or unclosed 'children' in split_bipartition"
    else if !allAdmissiblePresent czs.reverse ctx zm then
      Except.error s!"split_bipartition missing admissible odd suffix root z <= {zm}"
    else
      Except.ok (popCompletedFrame rest)
  | .active, .endNode, .splitBipartition _ _ _ _ _ :: _ =>
    Except.error "Incomplete split_bipartition node"

  -- All other transitions are invalid
  | .done, _, _ =>
    Except.error "Unexpected event after completed CertTree stream"
  | .active, _, _ =>
    Except.error "Unexpected event for current CertTree frame"

/-- Finalize a streaming checker state, confirming the root node completed cleanly. -/
def StreamState.finish (st : StreamState) : Except String Unit :=
  match st.mode, st.stack with
  | .done, [] => Except.ok ()
  | _, _ => Except.error "Incomplete CertTree stream (unclosed nodes)"

/-- Run the total streaming checker over a full list of typed `ShardEvent`s. -/
def runStreamCheck (rootCtx : BranchCtx) (bound : Nat) (sortedSpecs : Array ShardSpec)
    (level : Nat) (evs : List ShardEvent) : Except String Unit := do
  let cfg : StreamConfig := { bound := bound, sortedSpecs := sortedSpecs, level := level }
  let finalSt ← evs.foldlM (stepStream cfg) (StreamState.init rootCtx)
  finalSt.finish

/-! ### Part 3: Companion Pure `CertTree` Event-Stream Parser (Specification Only) -/

/-- Which child slot is currently open in a `split_prime_power` specification frame. -/
inductive SplitPPSlot where
  | notDiv
  | exact
  | higher
  deriving Repr, BEq, DecidableEq

/-- Which child slot is currently open in a `minPrime` specification frame. -/
inductive MinPrimeSlot where
  | noMore
  | childTree
  | tail
  deriving Repr, BEq, DecidableEq

/-- Ghost specification frame reconstructing the exact `CertTree` from `List ShardEvent`. -/
inductive SpecFrame where
  | leaf (reason : Option LeafReason)
  | shardRef (shardId : Option String)
  | splitPrimePower
      (p : Option Nat)
      (e : Option Nat)
      (pCert : Option (Option PrimalityCert))
      (notDiv : Option CertTree)
      (exact : Option CertTree)
      (higher : Option CertTree)
      (pending : Option SplitPPSlot)
  | minPrime
      (kind : MinPrimeKind)
      (pMax : Option Nat)
      (noMore : Option CertTree)
      (children : List (Nat × CertTree))
      (curKey : Option Nat)
      (curTree : Option CertTree)
      (tail : Option CertTree)
      (pending : Option MinPrimeSlot)
  | splitBipartition
      (zMax : Option Nat)
      (children : List (Nat × CertTree))
      (curKey : Option Nat)
      (curTree : Option CertTree)
      (pendingChild : Bool)
  deriving Repr, BEq

/-- Mode of the companion `CertTree` event-stream parser. -/
inductive SpecMode where
  | expectNode
  | active
  | done (tree : CertTree)
  deriving Repr, BEq

/-- Companion `CertTree` event-stream parser state. -/
structure SpecState where
  mode : SpecMode
  stack : List SpecFrame
  deriving Repr, BEq

/-- Initial companion parser state. -/
def SpecState.init : SpecState :=
  { mode := .expectNode, stack := [] }

/-- Deliver a completed child `CertTree` into the parent specification frame's pending slot. -/
def deliverSpecChild (child : CertTree) : List SpecFrame → Option SpecState
  | [] => some { mode := .done child, stack := [] }
  | .splitPrimePower p e cert _ ex hi (some .notDiv) :: rest =>
    some { mode := .active, stack := .splitPrimePower p e cert (some child) ex hi none :: rest }
  | .splitPrimePower p e cert nd _ hi (some .exact) :: rest =>
    some { mode := .active, stack := .splitPrimePower p e cert nd (some child) hi none :: rest }
  | .splitPrimePower p e cert nd ex _ (some .higher) :: rest =>
    some { mode := .active, stack := .splitPrimePower p e cert nd ex (some child) none :: rest }
  | .minPrime k pm _ ch ck ct tl (some .noMore) :: rest =>
    some { mode := .active, stack := .minPrime k pm (some child) ch ck ct tl none :: rest }
  | .minPrime k pm nm ch ck _ tl (some .childTree) :: rest =>
    some { mode := .active, stack := .minPrime k pm nm ch ck (some child) tl none :: rest }
  | .minPrime k pm nm ch ck ct _ (some .tail) :: rest =>
    some { mode := .active, stack := .minPrime k pm nm ch ck ct (some child) none :: rest }
  | .splitBipartition zm ch ck _ true :: rest =>
    some { mode := .active, stack := .splitBipartition zm ch ck (some child) false :: rest }
  | _ => none

/-- Single total transition step of the companion `CertTree` parser. -/
def stepSpec (st : SpecState) (ev : ShardEvent) : Option SpecState :=
  match st.mode, ev, st.stack with
  | .expectNode, .startLeaf, rest =>
    some { mode := .active, stack := .leaf none :: rest }
  | .expectNode, .startShardRef, rest =>
    some { mode := .active, stack := .shardRef none :: rest }
  | .expectNode, .startSplitPrimePower, rest =>
    some { mode := .active, stack := .splitPrimePower none none none none none none none :: rest }
  | .expectNode, .startMinPrime k, rest =>
    some { mode := .active, stack := .minPrime k none none [] none none none none :: rest }
  | .expectNode, .startSplitBipartition, rest =>
    some { mode := .active, stack := .splitBipartition none [] none none false :: rest }

  -- Leaf
  | .active, .setLeafReason r, .leaf none :: rest =>
    some { mode := .active, stack := .leaf (some r) :: rest }
  | .active, .endNode, .leaf (some r) :: rest =>
    deliverSpecChild (.leaf r) rest

  -- ShardRef
  | .active, .setShardId sid, .shardRef none :: rest =>
    some { mode := .active, stack := .shardRef (some sid) :: rest }
  | .active, .endNode, .shardRef (some sid) :: rest =>
    deliverSpecChild (.shardRef sid) rest

  -- SplitPrimePower
  | .active, .setPrimeP v, .splitPrimePower none e cert nd ex hi none :: rest =>
    some { mode := .active, stack := .splitPrimePower (some v) e cert nd ex hi none :: rest }
  | .active, .setPrimeE v, .splitPrimePower p none cert nd ex hi none :: rest =>
    some { mode := .active, stack := .splitPrimePower p (some v) cert nd ex hi none :: rest }
  | .active, .setPrimeCert c, .splitPrimePower p e none nd ex hi none :: rest =>
    some { mode := .active, stack := .splitPrimePower p e (some c) nd ex hi none :: rest }
  | .active, .skipNotDiv, .splitPrimePower (some pv) (some ev') cert none ex hi none :: rest =>
    some {
      mode := .active
      stack := .splitPrimePower (some pv) (some ev') cert (some (.leaf .targetBound)) ex hi none :: rest
    }
  | .active, .beginNotDiv, .splitPrimePower (some pv) (some ev') cert none ex hi none :: rest =>
    some {
      mode := .expectNode
      stack := .splitPrimePower (some pv) (some ev') cert none ex hi (some .notDiv) :: rest
    }
  | .active, .beginExact, .splitPrimePower (some pv) (some ev') cert nd none hi none :: rest =>
    some {
      mode := .expectNode
      stack := .splitPrimePower (some pv) (some ev') cert nd none hi (some .exact) :: rest
    }
  | .active, .beginHigher, .splitPrimePower (some pv) (some ev') cert nd ex none none :: rest =>
    some {
      mode := .expectNode
      stack := .splitPrimePower (some pv) (some ev') cert nd ex none (some .higher) :: rest
    }
  | .active, .endNode, .splitPrimePower (some pv) (some ev') cert nd (some ex) (some hi) none :: rest =>
    let ndTree := nd.getD (.leaf .targetBound)
    deliverSpecChild (.splitPrimePower pv ev' ndTree ex hi (cert.getD none)) rest

  -- MinPrime
  | .active, .setPMax v, .minPrime k none nm ch ck ct tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some v) nm ch ck ct tl none :: rest }
  | .active, .beginNoMore, .minPrime k (some pm) none ch ck ct tl none :: rest =>
    some { mode := .expectNode, stack := .minPrime k (some pm) none ch ck ct tl (some .noMore) :: rest }
  | .active, .beginMinPrimeChildren, .minPrime k (some pm) nm ch none none tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some pm) nm ch none none tl none :: rest }
  | .active, .startMinPrimeChild, .minPrime k (some pm) nm ch none none tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some pm) nm ch none none tl none :: rest }
  | .active, .setChildP cp, .minPrime k (some pm) nm ch none none tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some pm) nm ch (some cp) none tl none :: rest }
  | .active, .beginMinPrimeChildTree, .minPrime k (some pm) nm ch (some cp) none tl none :: rest =>
    some {
      mode := .expectNode
      stack := .minPrime k (some pm) nm ch (some cp) none tl (some .childTree) :: rest
    }
  | .active, .endMinPrimeChild, .minPrime k (some pm) nm ch (some cp) (some t) tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some pm) nm ((cp, t) :: ch) none none tl none :: rest }
  | .active, .endMinPrimeChildren, .minPrime k (some pm) nm ch none none tl none :: rest =>
    some { mode := .active, stack := .minPrime k (some pm) nm ch none none tl none :: rest }
  | .active, .beginTail, .minPrime k (some pm) nm ch ck ct none none :: rest =>
    some { mode := .expectNode, stack := .minPrime k (some pm) nm ch ck ct none (some .tail) :: rest }
  | .active, .endNode, .minPrime k (some pm) (some nm) ch none none (some tl) none :: rest =>
    let node :=
      match k with
      | .splitMinPrime => CertTree.splitMinPrime pm nm ch.reverse tl
      | .branchNextPrime => CertTree.branchNextPrime pm nm ch.reverse tl
    deliverSpecChild node rest

  -- SplitBipartition
  | .active, .setZMax v, .splitBipartition none ch ck ct false :: rest =>
    some { mode := .active, stack := .splitBipartition (some v) ch ck ct false :: rest }
  | .active, .beginBipartitionChildren, .splitBipartition (some zm) ch none none false :: rest =>
    some { mode := .active, stack := .splitBipartition (some zm) ch none none false :: rest }
  | .active, .startBipartitionChild, .splitBipartition (some zm) ch none none false :: rest =>
    some { mode := .active, stack := .splitBipartition (some zm) ch none none false :: rest }
  | .active, .setChildZ cz, .splitBipartition (some zm) ch none none false :: rest =>
    some { mode := .active, stack := .splitBipartition (some zm) ch (some cz) none false :: rest }
  | .active, .beginBipartitionChildTree, .splitBipartition (some zm) ch (some cz) none false :: rest =>
    some { mode := .expectNode, stack := .splitBipartition (some zm) ch (some cz) none true :: rest }
  | .active, .endBipartitionChild, .splitBipartition (some zm) ch (some cz) (some t) false :: rest =>
    some { mode := .active, stack := .splitBipartition (some zm) ((cz, t) :: ch) none none false :: rest }
  | .active, .endBipartitionChildren, .splitBipartition (some zm) ch none none false :: rest =>
    some { mode := .active, stack := .splitBipartition (some zm) ch none none false :: rest }
  | .active, .endNode, .splitBipartition (some zm) ch none none false :: rest =>
    deliverSpecChild (.splitBipartition zm ch.reverse) rest

  | _, _, _ => none

/-- Pure event-stream parser reconstructing the `CertTree` represented by `evs`. -/
def parseTreeEvents (evs : List ShardEvent) : Option CertTree := do
  let finalSt ← evs.foldlM stepSpec SpecState.init
  match finalSt.mode, finalSt.stack with
  | .done tree, [] => some tree
  | _, _ => none

/-! ### Part 4: Simulation Invariant & Machine-Checked Soundness Proof -/

/-- Helper lemma: `checkMinPrimeChildren` succeeds when every entry satisfies `validMinPrimeChild`
    and its subtree passes `checkShardTreeWithSpecs`. -/
private theorem checkMinPrimeChildren_of_forall
    (children : List (Nat × CertTree)) (ctx : BranchCtx) (cfg : StreamConfig) (pMax : Nat)
    (h_all : ∀ entry ∈ children,
      validMinPrimeChild ctx pMax entry.1 = true ∧
      checkShardTreeWithSpecs entry.2 (ctx.withMinPrimeChoice entry.1)
        cfg.bound cfg.sortedSpecs cfg.level = true) :
    checkShardTreeWithSpecs.checkMinPrimeChildren
      children ctx cfg.bound cfg.sortedSpecs cfg.level (nextOdd ctx.minPrime) pMax = true := by
  induction children with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, child⟩
    have h_hd := h_all (p, child) (List.mem_cons_self ..)
    have h_tl : ∀ entry ∈ tl,
        validMinPrimeChild ctx pMax entry.1 = true ∧
        checkShardTreeWithSpecs entry.2 (ctx.withMinPrimeChoice entry.1)
          cfg.bound cfg.sortedSpecs cfg.level = true :=
      fun e he => h_all e (List.mem_cons_of_mem _ he)
    have h_rec := ih h_tl
    rcases h_hd with ⟨h_valid, h_tree⟩
    unfold validMinPrimeChild at h_valid
    unfold checkShardTreeWithSpecs.checkMinPrimeChildren
    simp only [Bool.and_eq_true] at h_valid ⊢
    rcases h_valid with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h_tree⟩, h_rec⟩

/-- Helper lemma: `checkChildren` succeeds when every bipartition child subtree passes
    `checkShardTreeWithSpecs`. -/
private theorem checkBipartitionChildren_of_forall
    (children : List (Nat × CertTree)) (ctx : BranchCtx) (cfg : StreamConfig)
    (h_all : ∀ entry ∈ children,
      checkShardTreeWithSpecs entry.2 (ctx.withFixedSuffix entry.1)
        cfg.bound cfg.sortedSpecs cfg.level = true) :
    checkShardTreeWithSpecs.checkChildren
      children ctx cfg.bound cfg.sortedSpecs cfg.level = true := by
  induction children with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨z, child⟩
    have h_hd := h_all (z, child) (List.mem_cons_self ..)
    have h_tl : ∀ entry ∈ tl,
        checkShardTreeWithSpecs entry.2 (ctx.withFixedSuffix entry.1)
          cfg.bound cfg.sortedSpecs cfg.level = true :=
      fun e he => h_all e (List.mem_cons_of_mem _ he)
    unfold checkShardTreeWithSpecs.checkChildren
    simp only [Bool.and_eq_true]
    exact ⟨h_hd, ih h_tl⟩

/-- Frame-level simulation invariant relating a runtime `StreamFrame` and a ghost `SpecFrame`.
    `aboveCtx = none` means this frame is currently active (no child in flight);
    `aboveCtx = some childCtx` means a child subtree under `childCtx` is currently in flight
    above this frame on the stack. -/
private def FrameInv (cfg : StreamConfig) (sf : StreamFrame) (pf : SpecFrame)
    (aboveCtx : Option BranchCtx) : Prop :=
  match sf, pf with
  | .leaf _ r1, .leaf r2 =>
    r1 = r2 ∧ aboveCtx = none
  | .shardRef _ s1, .shardRef s2 =>
    s1 = s2 ∧ aboveCtx = none
  | .splitPrimePower ctx p1 e1 cert1 locked hasND hasEx hasHi,
    .splitPrimePower p2 e2 cert2 nd ex hi pend =>
    p1 = p2 ∧
    e1 = e2 ∧
    cert1 = cert2 ∧
    (locked = true →
      ∃ pv ev, p1 = some pv ∧ e1 = some ev ∧
        validPrimePowerHeader ctx pv ev (cert1.getD none) = true ∧
        validPrimePowerMode ctx pv ev = true) ∧
    (hasND = true → locked = true) ∧
    (hasEx = true → locked = true) ∧
    (hasHi = true → locked = true) ∧
    (hasND = false → nd = none ∧ pend ≠ some .notDiv) ∧
    (hasEx = false → ex = none ∧ pend ≠ some .exact) ∧
    (hasHi = false → hi = none ∧ pend ≠ some .higher) ∧
    (hasND = true → pend ≠ some .notDiv → nd.isSome = true) ∧
    (hasEx = true → pend ≠ some .exact → ex.isSome = true) ∧
    (hasHi = true → pend ≠ some .higher → hi.isSome = true) ∧
    (∀ pv ev t, p1 = some pv → e1 = some ev → nd = some t →
      ctx.hasHigherDiv pv (Nat.mul 2 ev) = false →
      checkShardTreeWithSpecs t (ctx.withExcluded pv) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (∀ pv ev t, p1 = some pv → e1 = some ev → ex = some t →
      checkShardTreeWithSpecs t (ctx.withExact pv ev) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (∀ pv ev t, p1 = some pv → e1 = some ev → hi = some t →
      checkShardTreeWithSpecs t (ctx.withHigher pv ev) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (match aboveCtx, pend with
     | none, none => True
     | some cCtx, some .notDiv =>
       ∃ pv ev, p1 = some pv ∧ e1 = some ev ∧ locked = true ∧
         hasND = true ∧ nd = none ∧
         ctx.hasHigherDiv pv (Nat.mul 2 ev) = false ∧
         cCtx = ctx.withExcluded pv
     | some cCtx, some .exact =>
       ∃ pv ev, p1 = some pv ∧ e1 = some ev ∧ locked = true ∧
         hasEx = true ∧ ex = none ∧
         cCtx = ctx.withExact pv ev
     | some cCtx, some .higher =>
       ∃ pv ev, p1 = some pv ∧ e1 = some ev ∧ locked = true ∧
         hasHi = true ∧ hi = none ∧
         cCtx = ctx.withHigher pv ev
     | _, _ => False)
  | .minPrime k1 ctx pm1 locked hasNM phase hasTail cps,
    .minPrime k2 pm2 nm ch ck ct tl pend =>
    k1 = k2 ∧
    pm1 = pm2 ∧
    validMinPrimeCtx ctx = true ∧
    (locked = true → pm1.isSome = true) ∧
    (hasNM = true → locked = true) ∧
    (hasTail = true → locked = true) ∧
    (phase ≠ .notStarted → locked = true) ∧
    (hasNM = false → nm = none ∧ pend ≠ some .noMore) ∧
    (hasTail = false → tl = none ∧ pend ≠ some .tail) ∧
    (hasNM = true → pend ≠ some .noMore → nm.isSome = true) ∧
    (hasTail = true → pend ≠ some .tail → tl.isSome = true) ∧
    (∀ t, nm = some t →
      checkShardTreeWithSpecs t (ctx.withFixedSuffix 1) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (∀ pm t, pm1 = some pm → tl = some t →
      checkShardTreeWithSpecs t (ctx.withMinPrime (Nat.add pm 1)) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    cps = ch.map Prod.fst ∧
    (∀ pm, pm1 = some pm → ∀ entry ∈ ch,
      validMinPrimeChild ctx pm entry.1 = true ∧
      checkShardTreeWithSpecs entry.2 (ctx.withMinPrimeChoice entry.1) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (match phase with
     | .notStarted => ch = [] ∧ ck = none ∧ ct = none ∧ pend ≠ some .childTree
     | .inArray | .finished => ck = none ∧ ct = none ∧ pend ≠ some .childTree
     | .inChild none false => ck = none ∧ ct = none ∧ pend ≠ some .childTree
     | .inChild (some cp) false =>
       ck = some cp ∧ ct = none ∧ pend ≠ some .childTree ∧
       (∀ pm, pm1 = some pm → validMinPrimeChild ctx pm cp = true)
     | .inChild (some cp) true =>
       ck = some cp ∧
       (∀ pm, pm1 = some pm → validMinPrimeChild ctx pm cp = true) ∧
       (pend ≠ some .childTree → ct.isSome = true) ∧
       (∀ t, ct = some t →
         checkShardTreeWithSpecs t (ctx.withMinPrimeChoice cp) cfg.bound cfg.sortedSpecs cfg.level = true)
     | .inChild none true => False) ∧
    (match aboveCtx, pend with
     | none, none => True
     | some cCtx, some .noMore =>
       pm1.isSome = true ∧ locked = true ∧ hasNM = true ∧ nm = none ∧
       cCtx = ctx.withFixedSuffix 1
     | some cCtx, some .childTree =>
       ∃ pm cp, pm1 = some pm ∧ locked = true ∧
         phase = .inChild (some cp) true ∧ ck = some cp ∧ ct = none ∧
         validMinPrimeChild ctx pm cp = true ∧
         cCtx = ctx.withMinPrimeChoice cp
     | some cCtx, some .tail =>
       ∃ pm, pm1 = some pm ∧ locked = true ∧ hasTail = true ∧ tl = none ∧
         cCtx = ctx.withMinPrime (Nat.add pm 1)
     | _, _ => False)
  | .splitBipartition ctx zm1 locked phase czs,
    .splitBipartition zm2 ch ck ct pendChild =>
    zm1 = zm2 ∧
    Nat.beq ctx.prefixProd 0 = false ∧
    (∀ zm, zm1 = some zm → validBipartitionBound ctx cfg.bound zm = true) ∧
    (locked = true → zm1.isSome = true) ∧
    (phase ≠ .notStarted → locked = true) ∧
    czs = ch.map Prod.fst ∧
    (∀ entry ∈ ch,
      checkShardTreeWithSpecs entry.2 (ctx.withFixedSuffix entry.1) cfg.bound cfg.sortedSpecs cfg.level = true) ∧
    (match phase with
     | .notStarted | .inArray | .finished => ck = none ∧ ct = none ∧ pendChild = false
     | .inChild none false => ck = none ∧ ct = none ∧ pendChild = false
     | .inChild (some cz) false => ck = some cz ∧ ct = none ∧ pendChild = false
     | .inChild (some cz) true =>
       ck = some cz ∧
       (pendChild = false → ct.isSome = true) ∧
       (∀ t, ct = some t →
         checkShardTreeWithSpecs t (ctx.withFixedSuffix cz) cfg.bound cfg.sortedSpecs cfg.level = true)
     | .inChild none true => False) ∧
    (match aboveCtx, pendChild with
     | none, false => True
     | some cCtx, true =>
       ∃ zm cz, zm1 = some zm ∧ locked = true ∧
         phase = .inChild (some cz) true ∧ ck = some cz ∧ ct = none ∧
         cCtx = ctx.withFixedSuffix cz
     | _, _ => False)
  | _, _ => False

/-- Stack invariant: every ancestor frame is waiting for the context of the frame directly above it,
    and the bottom of the stack expects `rootCtx`. -/
private def StackInv (cfg : StreamConfig) (rootCtx : BranchCtx) :
    BranchCtx → List StreamFrame → List SpecFrame → Prop
  | expectedCtx, [], [] => expectedCtx = rootCtx
  | expectedCtx, sf :: srest, pf :: prest =>
    FrameInv cfg sf pf (some expectedCtx) ∧ StackInv cfg rootCtx sf.ctx srest prest
  | _, _, _ => False

/-- Global simulation invariant relating `StreamState` and `SpecState`. -/
private def StateInv (cfg : StreamConfig) (rootCtx : BranchCtx)
    (st : StreamState) (pt : SpecState) : Prop :=
  match st.mode, pt.mode with
  | .expectNode ctx, .expectNode =>
    StackInv cfg rootCtx ctx st.stack pt.stack
  | .active, .active =>
    match st.stack, pt.stack with
    | sf :: srest, pf :: prest =>
      FrameInv cfg sf pf none ∧ StackInv cfg rootCtx sf.ctx srest prest
    | _, _ => False
  | .done, .done tree =>
    st.stack = [] ∧ pt.stack = [] ∧
    checkShardTreeWithSpecs tree rootCtx cfg.bound cfg.sortedSpecs cfg.level = true
  | _, _ => False

/-- Delivering a verified child `CertTree` to the ancestor stack preserves `StateInv`. -/
private theorem deliverSpecChild_preserves_inv
    (cfg : StreamConfig) (rootCtx childCtx : BranchCtx)
    (child : CertTree) (srest : List StreamFrame) (prest : List SpecFrame)
    (h_child : checkShardTreeWithSpecs child childCtx cfg.bound cfg.sortedSpecs cfg.level = true)
    (h_stack : StackInv cfg rootCtx childCtx srest prest) :
    ∃ pt', deliverSpecChild child prest = some pt' ∧
      StateInv cfg rootCtx (popCompletedFrame srest) pt' := by
  cases srest with
  | nil =>
    cases prest with
    | nil =>
      simp only [StackInv] at h_stack
      subst h_stack
      exact ⟨{ mode := .done child, stack := [] }, rfl, rfl, rfl, h_child⟩
    | cons _ _ => exact False.elim h_stack
  | cons sf srest' =>
    cases prest with
    | nil => exact False.elim h_stack
    | cons pf prest' =>
      rcases h_stack with ⟨h_frame, h_rest⟩
      cases sf <;> cases pf
      all_goals try exact False.elim h_frame
      -- leaf / shardRef cannot have aboveCtx = some _
      case leaf.leaf => cases h_frame.2
      case shardRef.shardRef => cases h_frame.2
      case splitPrimePower.splitPrimePower ctx p1 e1 cert1 locked hasND hasEx hasHi p2 e2 cert2 nd ex hi pend =>
        rcases h_frame with ⟨hp, he, hcert, hlock, hndL, hexL, hhiL, hndF, hexF, hhiF,
          hndS, hexS, hhiS, hndOk, hexOk, hhiOk, hpend⟩
        cases pend with
        | none => exact False.elim hpend
        | some slot =>
          cases slot with
          | notDiv =>
            rcases hpend with ⟨pv, ev, hp1, he1, hlk, hndT, _, hnoHi, hctxEq⟩
            subst hctxEq
            refine ⟨{ mode := .active, stack := .splitPrimePower p2 e2 cert2 (some child) ex hi none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hp, he, hcert, hlock, hndL, hexL, hhiL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexOk, hhiOk, trivial⟩
            · intro h; simp [hndT] at h
            · intro h; exact ⟨(hexF h).1, by decide⟩
            · intro h; exact ⟨(hhiF h).1, by decide⟩
            · intro _ _; rfl
            · intro h _; exact hexS h (by decide)
            · intro h _; exact hhiS h (by decide)
            · intro pv' ev' t hp' he' ht _
              rw [hp1] at hp'; rw [he1] at he'
              injection hp' with hpv; injection he' with hev
              injection ht with hct
              subst hpv; subst hev; subst hct
              exact h_child
          | exact =>
            rcases hpend with ⟨pv, ev, hp1, he1, hlk, hexT, _, hctxEq⟩
            subst hctxEq
            refine ⟨{ mode := .active, stack := .splitPrimePower p2 e2 cert2 nd (some child) hi none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hp, he, hcert, hlock, hndL, hexL, hhiL, ?_, ?_, ?_, ?_, ?_, ?_, hndOk, ?_, hhiOk, trivial⟩
            · intro h; exact ⟨(hndF h).1, by decide⟩
            · intro h; simp [hexT] at h
            · intro h; exact ⟨(hhiF h).1, by decide⟩
            · intro h _; exact hndS h (by decide)
            · intro _ _; rfl
            · intro h _; exact hhiS h (by decide)
            · intro pv' ev' t hp' he' ht
              rw [hp1] at hp'; rw [he1] at he'
              injection hp' with hpv; injection he' with hev
              injection ht with hct
              subst hpv; subst hev; subst hct
              exact h_child
          | higher =>
            rcases hpend with ⟨pv, ev, hp1, he1, hlk, hhiT, _, hctxEq⟩
            subst hctxEq
            refine ⟨{ mode := .active, stack := .splitPrimePower p2 e2 cert2 nd ex (some child) none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hp, he, hcert, hlock, hndL, hexL, hhiL, ?_, ?_, ?_, ?_, ?_, ?_, hndOk, hexOk, ?_, trivial⟩
            · intro h; exact ⟨(hndF h).1, by decide⟩
            · intro h; exact ⟨(hexF h).1, by decide⟩
            · intro h; simp [hhiT] at h
            · intro h _; exact hndS h (by decide)
            · intro h _; exact hexS h (by decide)
            · intro _ _; rfl
            · intro pv' ev' t hp' he' ht
              rw [hp1] at hp'; rw [he1] at he'
              injection hp' with hpv; injection he' with hev
              injection ht with hct
              subst hpv; subst hev; subst hct
              exact h_child
      case minPrime.minPrime k1 ctx pm1 locked hasNM phase hasTail cps k2 pm2 nm ch ck ct tl pend =>
        rcases h_frame with ⟨hk, hpm, hctxOk, hlock, hnmL, htlL, hphL, hnmF, htlF,
          hnmS, htlS, hnmOk, htlOk, hcps, hchOk, hphInv, hpend⟩
        cases pend with
        | none => exact False.elim hpend
        | some slot =>
          cases slot with
          | noMore =>
            rcases hpend with ⟨_, _, hnmT, _, hctxEq⟩
            subst hctxEq
            refine ⟨{ mode := .active, stack := .minPrime k2 pm2 (some child) ch ck ct tl none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hk, hpm, hctxOk, hlock, hnmL, htlL, hphL, ?_, ?_, ?_, ?_, ?_, htlOk, hcps, hchOk, ?_, trivial⟩
            · intro h; simp [hnmT] at h
            · intro h; exact ⟨(htlF h).1, by decide⟩
            · intro _ _; rfl
            · intro h _; exact htlS h (by decide)
            · intro t ht; injection ht with hct; subst hct; exact h_child
            · cases phase with
              | notStarted => exact ⟨hphInv.1, hphInv.2.1, hphInv.2.2.1, by decide⟩
              | inArray | finished => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
              | inChild key hasT =>
                cases key with
                | none =>
                  cases hasT with
                  | false => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
                  | true => exact False.elim hphInv
                | some cp =>
                  cases hasT with
                  | false => exact ⟨hphInv.1, hphInv.2.1, by decide, hphInv.2.2.2⟩
                  | true => exact ⟨hphInv.1, hphInv.2.1, fun _ => hphInv.2.2.1 (by decide), hphInv.2.2.2⟩
          | childTree =>
            rcases hpend with ⟨pm, cp, hpm1, _, hphEq, hckEq, _, hcpVal, hctxEq⟩
            subst hctxEq
            subst hphEq
            refine ⟨{ mode := .active, stack := .minPrime k2 pm2 nm ch ck (some child) tl none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hk, hpm, hctxOk, hlock, hnmL, htlL, hphL, ?_, ?_, ?_, ?_, hnmOk, htlOk, hcps, hchOk, ?_, trivial⟩
            · intro h; exact ⟨(hnmF h).1, by decide⟩
            · intro h; exact ⟨(htlF h).1, by decide⟩
            · intro h _; exact hnmS h (by decide)
            · intro h _; exact htlS h (by decide)
            · refine ⟨hckEq, ?_, fun _ => rfl, ?_⟩
              · intro pm' hpm'; rw [hpm1] at hpm'; injection hpm' with hpmEq; subst hpmEq; exact hcpVal
              · intro t ht; injection ht with hct; subst hct; exact h_child
          | tail =>
            rcases hpend with ⟨pm, hpm1, _, htlT, _, hctxEq⟩
            subst hctxEq
            refine ⟨{ mode := .active, stack := .minPrime k2 pm2 nm ch ck ct (some child) none :: prest' },
              rfl, ?_, h_rest⟩
            refine ⟨hk, hpm, hctxOk, hlock, hnmL, htlL, hphL, ?_, ?_, ?_, ?_, hnmOk, ?_, hcps, hchOk, ?_, trivial⟩
            · intro h; exact ⟨(hnmF h).1, by decide⟩
            · intro h; simp [htlT] at h
            · intro h _; exact hnmS h (by decide)
            · intro _ _; rfl
            · intro pm' t hpm' ht
              rw [hpm1] at hpm'; injection hpm' with hpmEq; subst hpmEq
              injection ht with hct; subst hct; exact h_child
            · cases phase with
              | notStarted => exact ⟨hphInv.1, hphInv.2.1, hphInv.2.2.1, by decide⟩
              | inArray | finished => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
              | inChild key hasT =>
                cases key with
                | none =>
                  cases hasT with
                  | false => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
                  | true => exact False.elim hphInv
                | some cp =>
                  cases hasT with
                  | false => exact ⟨hphInv.1, hphInv.2.1, by decide, hphInv.2.2.2⟩
                  | true => exact ⟨hphInv.1, hphInv.2.1, fun _ => hphInv.2.2.1 (by decide), hphInv.2.2.2⟩
      case splitBipartition.splitBipartition ctx zm1 locked phase czs zm2 ch ck ct pendChild =>
        rcases h_frame with ⟨hzm, hpref, hzmBnd, hlock, hphL, hczs, hchOk, hphInv, hpend⟩
        cases pendChild with
        | false => exact False.elim hpend
        | true =>
          rcases hpend with ⟨zm, cz, hzm1, _, hphEq, hckEq, _, hctxEq⟩
          subst hctxEq
          subst hphEq
          refine ⟨{ mode := .active, stack := .splitBipartition zm2 ch ck (some child) false :: prest' },
            rfl, ?_, h_rest⟩
          refine ⟨hzm, hpref, hzmBnd, hlock, hphL, hczs, hchOk, ?_, trivial⟩
          refine ⟨hckEq, fun _ => rfl, ?_⟩
          intro t ht; injection ht with hct; subst hct; exact h_child

/-- Helper lemma extracting the verified `splitPrimePower` parameters from `lockPrimePowerParams`. -/
private theorem lockPrimePowerParams_ok {ctx : BranchCtx} {pOpt eOpt : Option Nat}
    {certOpt : Option (Option PrimalityCert)} {pv ev : Nat}
    (h : lockPrimePowerParams ctx pOpt eOpt certOpt = .ok (pv, ev)) :
    pOpt = some pv ∧ eOpt = some ev ∧
    validPrimePowerHeader ctx pv ev (certOpt.getD none) = true ∧
    validPrimePowerMode ctx pv ev = true := by
  unfold lockPrimePowerParams at h
  cases pOpt with
  | none => cases h
  | some p =>
    cases eOpt with
    | none => cases h
    | some e =>
      simp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · injection h with hpair
          injection hpair with hp he
          subst hp; subst he
          rename_i h1 h2
          simp only [Bool.not_eq_true'] at h1 h2
          exact ⟨rfl, rfl, by cases h : validPrimePowerHeader ctx p e (certOpt.getD none) <;> simp_all,
            by cases h : validPrimePowerMode ctx p e <;> simp_all⟩

/-- Helper simulation theorem for an active `minPrime` frame. -/
private theorem stepStream_minPrime_inv
    (cfg : StreamConfig) (rootCtx : BranchCtx)
    (k1 k2 : MinPrimeKind) (ctx : BranchCtx) (pm1 pm2 : Option Nat)
    (locked hasNM : Bool) (phase : ChildrenPhase) (hasTail : Bool) (cps : List Nat)
    (nm : Option CertTree) (ch : List (Nat × CertTree))
    (ck : Option Nat) (ct tl : Option CertTree) (pend : Option MinPrimeSlot)
    (srest : List StreamFrame) (prest : List SpecFrame)
    (st' : StreamState) (ev : ShardEvent)
    (h_frame : FrameInv cfg (.minPrime k1 ctx pm1 locked hasNM phase hasTail cps)
      (.minPrime k2 pm2 nm ch ck ct tl pend) none)
    (h_stack : StackInv cfg rootCtx ctx srest prest)
    (h_step : stepStream cfg
      { mode := .active, stack := .minPrime k1 ctx pm1 locked hasNM phase hasTail cps :: srest }
      ev = .ok st') :
    ∃ pt', stepSpec
      { mode := .active, stack := .minPrime k2 pm2 nm ch ck ct tl pend :: prest }
      ev = some pt' ∧ StateInv cfg rootCtx st' pt' := by
  rcases h_frame with ⟨hk, hpm, hctxOk, hlock, hnmL, htlL, hphL, hnmF, htlF,
    hnmS, htlS, hnmOk, htlOk, hcps, hchOk, hphInv, hpend⟩
  subst hk; subst hpm
  cases pend with
  | some _ => exact False.elim hpend
  | none =>
    cases ev
    all_goals try (simp only [stepStream] at h_step; cases h_step; done)
    case setPMax v =>
      simp only [stepStream] at h_step
      split at h_step
      · cases h_step
      · split at h_step
        · cases h_step
        · rename_i hnotLk hnotPm
          have hlkF : locked = false := by cases locked; rfl; simp at hnotLk
          subst hlkF
          have hphNS : phase = .notStarted := by
            cases phase with
            | notStarted => rfl
            | inArray | inChild _ _ | finished => exact False.elim (hnotLk rfl)
          have hpmNone : pm1 = none := by cases pm1; rfl; simp at hnotPm
          subst hphNS; subst hpmNone
          injection h_step with hst'
          subst hst'
          have htlNone : tl = none := by
            have htlF' : hasTail = false := by
              cases h : hasTail
              · rfl
              · exact absurd (htlL h) (by decide)
            exact (htlF htlF').1
          rcases hphInv with ⟨hchNil, hckN, hctN, _⟩
          subst hchNil; subst hckN; subst hctN
          refine ⟨{ mode := .active,
                    stack := .minPrime k1 (some v) nm [] none none tl none :: prest },
            rfl, ?_, h_stack⟩
          refine ⟨rfl, rfl, hctxOk, ?_, hnmL, htlL, hphL, hnmF, htlF,
            hnmS, htlS, hnmOk, ?_, hcps, ?_, ⟨rfl, rfl, rfl, by decide⟩, trivial⟩
          · intro h; cases h
          · intro _ _ _ ht; rw [htlNone] at ht; cases ht
          · intro _ _ _ he; cases he
    case beginNoMore =>
      cases pm1 with
      | none => simp [stepStream] at h_step
      | some pm =>
        simp only [stepStream] at h_step
        split at h_step
        · cases h_step
        · split at h_step
          · cases h_step
          · rename_i hnmNot hphCond
            have hnmFalse : hasNM = false := by cases hasNM; rfl; exact False.elim (hnmNot rfl)
            have hnmNone : nm = none := (hnmF hnmFalse).1
            subst hnmNone
            injection h_step with hst'
            subst hst'
            refine ⟨{ mode := .expectNode,
                      stack := .minPrime k1 (some pm) none ch ck ct tl (some .noMore) :: prest },
              rfl, ?_, h_stack⟩
            refine ⟨rfl, rfl, hctxOk, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, ?_, ?_, ?_, ?_, ?_, htlOk, hcps, hchOk, ?_,
              ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
            · intro h; cases h
            · intro h; exact ⟨(htlF h).1, by decide⟩
            · intro _ hne; exact False.elim (hne rfl)
            · intro h _; exact htlS h (by decide)
            · intro _ h; cases h
            · cases phase with
              | notStarted => exact ⟨hphInv.1, hphInv.2.1, hphInv.2.2.1, by decide⟩
              | finished => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
              | inArray => exact False.elim (hphCond rfl)
              | inChild _ _ => exact False.elim (hphCond rfl)
    case beginMinPrimeChildren =>
      cases pm1 with
      | none => cases phase <;> simp [stepStream] at h_step
      | some pm =>
        cases phase with
        | notStarted =>
          simp only [stepStream, Except.ok.injEq] at h_step
          subst h_step
          rcases hphInv with ⟨_, hckN, hctN, _⟩
          subst hckN; subst hctN
          refine ⟨{ mode := .active,
                    stack := .minPrime k1 (some pm) nm ch none none tl none :: prest },
            rfl, ?_, h_stack⟩
          exact ⟨rfl, rfl, hctxOk, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => rfl, hnmF, htlF, hnmS, htlS, hnmOk, htlOk, hcps, hchOk,
            ⟨rfl, rfl, by decide⟩, trivial⟩
        | inArray | inChild _ _ | finished => simp [stepStream] at h_step
    case startMinPrimeChild =>
      cases pm1 with
      | none => cases locked <;> cases phase <;> simp [stepStream] at h_step
      | some pm =>
        cases locked with
        | false => cases phase <;> simp [stepStream] at h_step
        | true =>
          cases phase with
          | inArray =>
            simp only [stepStream, Except.ok.injEq] at h_step
            subst h_step
            rcases hphInv with ⟨hckN, hctN, _⟩
            subst hckN; subst hctN
            refine ⟨{ mode := .active,
                      stack := .minPrime k1 (some pm) nm ch none none tl none :: prest },
              rfl, ?_, h_stack⟩
            exact ⟨rfl, rfl, hctxOk, hlock, hnmL, htlL, fun _ => rfl, hnmF, htlF,
              hnmS, htlS, hnmOk, htlOk, hcps, hchOk,
              ⟨rfl, rfl, by decide⟩, trivial⟩
          | notStarted | inChild _ _ | finished => simp [stepStream] at h_step
    case setChildP cp =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | some _ => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
        | none =>
          cases hasT with
          | true => exact False.elim hphInv
          | false =>
            cases pm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some pm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream] at h_step
                split at h_step
                · cases h_step
                · rename_i hcpNot
                  have hcpOk : validMinPrimeChild ctx pm cp = true := by
                    cases h : validMinPrimeChild ctx pm cp; simp [h] at hcpNot; rfl
                  injection h_step with hst'
                  subst hst'
                  rcases hphInv with ⟨hckN, hctN, _⟩
                  subst hckN; subst hctN
                  refine ⟨{ mode := .active,
                            stack := .minPrime k1 (some pm) nm ch (some cp) none tl none :: prest },
                    rfl, ?_, h_stack⟩
                  refine ⟨rfl, rfl, hctxOk, hlock, hnmL, htlL, fun _ => rfl, hnmF, htlF,
                    hnmS, htlS, hnmOk, htlOk, hcps, hchOk, ?_, trivial⟩
                  refine ⟨rfl, rfl, by decide, ?_⟩
                  intro pm' hpm'; injection hpm' with heq; subst heq; exact hcpOk
      | notStarted | inArray | finished => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
    case beginMinPrimeChildTree =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | none => cases pm1 <;> cases locked <;> cases hasT <;> simp [stepStream] at h_step
        | some cp =>
          cases hasT with
          | true => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
          | false =>
            cases pm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some pm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream, Except.ok.injEq] at h_step
                subst h_step
                rcases hphInv with ⟨hckEq, hctN, _, hcpVal⟩
                subst hckEq; subst hctN
                refine ⟨{ mode := .expectNode,
                          stack := .minPrime k1 (some pm) nm ch (some cp) none tl (some .childTree) :: prest },
                  rfl, ?_, h_stack⟩
                refine ⟨rfl, rfl, hctxOk, hlock, hnmL, htlL, fun _ => rfl, ?_, ?_, ?_, ?_,
                  hnmOk, htlOk, hcps, hchOk, ?_,
                  ⟨pm, cp, rfl, rfl, rfl, rfl, rfl, hcpVal pm rfl, rfl⟩⟩
                · intro h; exact ⟨(hnmF h).1, by decide⟩
                · intro h; exact ⟨(htlF h).1, by decide⟩
                · intro h _; exact hnmS h (by decide)
                · intro h _; exact htlS h (by decide)
                · refine ⟨rfl, hcpVal, fun hne => False.elim (hne rfl), ?_⟩
                  intro _ h; cases h
      | notStarted | inArray | finished => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
    case endMinPrimeChild =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | none => cases pm1 <;> cases locked <;> cases hasT <;> simp [stepStream] at h_step
        | some cp =>
          cases hasT with
          | false => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
          | true =>
            cases pm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some pm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream, Except.ok.injEq] at h_step
                subst h_step
                rcases hphInv with ⟨hckEq, hcpVal, hctSome, hctOk⟩
                subst hckEq
                have hctS : ct.isSome = true := hctSome (by decide)
                cases hctEq : ct with
                | none => simp [hctEq] at hctS
                | some childTree =>
                  have hchildCheck := hctOk childTree hctEq
                  refine ⟨{ mode := .active,
                            stack := .minPrime k1 (some pm) nm ((cp, childTree) :: ch) none none tl none :: prest },
                    rfl, ?_, h_stack⟩
                  refine ⟨rfl, rfl, hctxOk, hlock, hnmL, htlL, fun _ => rfl, hnmF, htlF,
                    hnmS, htlS, hnmOk, htlOk, ?_, ?_, ⟨rfl, rfl, by decide⟩, trivial⟩
                  · simp [hcps]
                  · intro pm' hpm' entry hentry
                    injection hpm' with heq; subst heq
                    rcases List.mem_cons.mp hentry with rfl | hmem
                    · exact ⟨hcpVal pm rfl, hchildCheck⟩
                    · exact hchOk pm rfl entry hmem
      | notStarted | inArray | finished => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
    case endMinPrimeChildren =>
      cases phase with
      | inArray =>
        cases pm1 with
        | none => cases locked <;> simp [stepStream] at h_step
        | some pm =>
          cases locked with
          | false => simp [stepStream] at h_step
          | true =>
            simp only [stepStream, Except.ok.injEq] at h_step
            subst h_step
            rcases hphInv with ⟨hckN, hctN, _⟩
            subst hckN; subst hctN
            refine ⟨{ mode := .active,
                      stack := .minPrime k1 (some pm) nm ch none none tl none :: prest },
              rfl, ?_, h_stack⟩
            exact ⟨rfl, rfl, hctxOk, hlock, hnmL, htlL, fun _ => rfl, hnmF, htlF,
              hnmS, htlS, hnmOk, htlOk, hcps, hchOk,
              ⟨rfl, rfl, by decide⟩, trivial⟩
      | notStarted | inChild _ _ | finished => cases pm1 <;> cases locked <;> simp [stepStream] at h_step
    case beginTail =>
      cases pm1 with
      | none => simp [stepStream] at h_step
      | some pm =>
        simp only [stepStream] at h_step
        split at h_step
        · cases h_step
        · split at h_step
          · cases h_step
          · rename_i htlNot hphCond
            have htlFalse : hasTail = false := by cases hasTail; rfl; exact False.elim (htlNot rfl)
            have htlNone : tl = none := (htlF htlFalse).1
            subst htlNone
            injection h_step with hst'
            subst hst'
            refine ⟨{ mode := .expectNode,
                      stack := .minPrime k1 (some pm) nm ch ck ct none (some .tail) :: prest },
              rfl, ?_, h_stack⟩
            refine ⟨rfl, rfl, hctxOk, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, ?_, ?_, ?_, ?_, hnmOk, ?_, hcps, hchOk, ?_,
              ⟨pm, rfl, rfl, rfl, rfl, rfl⟩⟩
            · intro h; exact ⟨(hnmF h).1, by decide⟩
            · intro h; cases h
            · intro h _; exact hnmS h (by decide)
            · intro _ hne; exact False.elim (hne rfl)
            · intro _ _ _ h; cases h
            · cases phase with
              | notStarted => exact ⟨hphInv.1, hphInv.2.1, hphInv.2.2.1, by decide⟩
              | finished => exact ⟨hphInv.1, hphInv.2.1, by decide⟩
              | inArray => exact False.elim (hphCond rfl)
              | inChild _ _ => exact False.elim (hphCond rfl)
    case endNode =>
      cases pm1 with
      | none => cases locked <;> simp [stepStream] at h_step
      | some pm =>
        cases locked with
        | false => simp [stepStream] at h_step
        | true =>
          simp only [stepStream] at h_step
          split at h_step
          · cases h_step
          · split at h_step
            · cases h_step
            · split at h_step
              · cases h_step
              · split at h_step
                · cases h_step
                · rename_i hnmNot hphNot htlNot hallNot
                  have hnmT : hasNM = true := by cases hasNM; simp at hnmNot; rfl
                  have hphFin : phase = .finished := by
                    cases phase with
                    | finished => rfl
                    | notStarted | inArray | inChild _ _ => exact False.elim (hphNot rfl)
                  have htlT : hasTail = true := by cases hasTail; simp at htlNot; rfl
                  have hallT : allUnassignedPrimesPresent cps.reverse ctx (nextOdd ctx.minPrime) pm = true := by
                    cases h : allUnassignedPrimesPresent cps.reverse ctx (nextOdd ctx.minPrime) pm; simp [h] at hallNot; rfl
                  subst hphFin
                  rcases hphInv with ⟨hckN, hctN, _⟩
                  subst hckN; subst hctN
                  injection h_step with hst'
                  subst hst'
                  have hnmSome : nm.isSome = true := hnmS hnmT (by decide)
                  have htlSome : tl.isSome = true := htlS htlT (by decide)
                  cases hnmEq : nm with
                  | none => simp [hnmEq] at hnmSome
                  | some nmTree =>
                    cases htlEq : tl with
                    | none => simp [htlEq] at htlSome
                    | some tlTree =>
                      have hnmCheck := hnmOk nmTree hnmEq
                      have htlCheck := htlOk pm tlTree rfl htlEq
                      have hchRev : checkShardTreeWithSpecs.checkMinPrimeChildren
                          ch.reverse ctx cfg.bound cfg.sortedSpecs cfg.level (nextOdd ctx.minPrime) pm = true := by
                        apply checkMinPrimeChildren_of_forall
                        intro entry hentry
                        exact hchOk pm rfl entry (List.mem_reverse.mp hentry)
                      have hmapRev : ch.reverse.map Prod.fst = cps.reverse := by
                        rw [List.map_reverse, ← hcps]
                      let node : CertTree := match k1 with
                        | .splitMinPrime => .splitMinPrime pm nmTree ch.reverse tlTree
                        | .branchNextPrime => .branchNextPrime pm nmTree ch.reverse tlTree
                      have h_tree : checkShardTreeWithSpecs
                          node ctx cfg.bound cfg.sortedSpecs cfg.level = true := by
                        unfold validMinPrimeCtx at hctxOk
                        cases k1 <;> unfold checkShardTreeWithSpecs <;>
                          simp only [hctxOk, Bool.not_true, cond_false, Bool.and_eq_true,
                            hmapRev, hallT, hnmCheck, hchRev, htlCheck, and_self]
                      exact deliverSpecChild_preserves_inv cfg rootCtx ctx node srest prest h_tree h_stack

/-- Helper simulation theorem for an active `splitBipartition` frame. -/
private theorem stepStream_splitBipartition_inv
    (cfg : StreamConfig) (rootCtx : BranchCtx)
    (ctx : BranchCtx) (zm1 zm2 : Option Nat) (locked : Bool)
    (phase : ChildrenPhase) (czs : List Nat)
    (ch : List (Nat × CertTree)) (ck : Option Nat) (ct : Option CertTree) (pendChild : Bool)
    (srest : List StreamFrame) (prest : List SpecFrame)
    (st' : StreamState) (ev : ShardEvent)
    (h_frame : FrameInv cfg (.splitBipartition ctx zm1 locked phase czs)
      (.splitBipartition zm2 ch ck ct pendChild) none)
    (h_stack : StackInv cfg rootCtx ctx srest prest)
    (h_step : stepStream cfg
      { mode := .active, stack := .splitBipartition ctx zm1 locked phase czs :: srest }
      ev = .ok st') :
    ∃ pt', stepSpec
      { mode := .active, stack := .splitBipartition zm2 ch ck ct pendChild :: prest }
      ev = some pt' ∧ StateInv cfg rootCtx st' pt' := by
  rcases h_frame with ⟨hzm, hpref, hzmBnd, hlock, hphL, hczs, hchOk, hphInv, hpend⟩
  subst hzm
  cases pendChild with
  | true => exact False.elim hpend
  | false =>
    cases ev
    all_goals try (simp only [stepStream] at h_step; cases h_step; done)
    case setZMax v =>
      simp only [stepStream] at h_step
      split at h_step
      · cases h_step
      · split at h_step
        · cases h_step
        · split at h_step
          · cases h_step
          · rename_i hnotLk hnotZm hnotBnd
            have hlkF : locked = false := by cases locked; rfl; simp at hnotLk
            subst hlkF
            have hphNS : phase = .notStarted := by
              cases phase with
              | notStarted => rfl
              | inArray | inChild _ _ | finished => exact False.elim (hnotLk rfl)
            have hzmNone : zm1 = none := by cases zm1; rfl; simp at hnotZm
            have hbndOk : validBipartitionBound ctx cfg.bound v = true := by
              cases h : validBipartitionBound ctx cfg.bound v; simp [h] at hnotBnd; rfl
            subst hphNS; subst hzmNone
            injection h_step with hst'
            subst hst'
            rcases hphInv with ⟨hckN, hctN, _⟩
            subst hckN; subst hctN
            refine ⟨{ mode := .active,
                      stack := .splitBipartition (some v) ch none none false :: prest },
              rfl, ?_, h_stack⟩
            refine ⟨rfl, hpref, ?_, (fun h => by cases h), hphL, hczs, hchOk, ⟨rfl, rfl, rfl⟩, trivial⟩
            intro zm' hzm'; injection hzm' with heq; subst heq; exact hbndOk
    case beginBipartitionChildren =>
      cases phase with
      | notStarted =>
        cases zm1 with
        | none => simp [stepStream] at h_step
        | some zm =>
          simp only [stepStream, Except.ok.injEq] at h_step
          subst h_step
          rcases hphInv with ⟨hckN, hctN, _⟩
          subst hckN; subst hctN
          refine ⟨{ mode := .active,
                    stack := .splitBipartition (some zm) ch none none false :: prest },
            rfl, ?_, h_stack⟩
          exact ⟨rfl, hpref, hzmBnd, fun _ => rfl, fun _ => rfl, hczs, hchOk,
            ⟨rfl, rfl, rfl⟩, trivial⟩
      | inArray | inChild _ _ | finished => cases zm1 <;> simp [stepStream] at h_step
    case startBipartitionChild =>
      cases phase with
      | inArray =>
        cases zm1 with
        | none => cases locked <;> simp [stepStream] at h_step
        | some zm =>
          cases locked with
          | false => simp [stepStream] at h_step
          | true =>
            simp only [stepStream, Except.ok.injEq] at h_step
            subst h_step
            rcases hphInv with ⟨hckN, hctN, _⟩
            subst hckN; subst hctN
            refine ⟨{ mode := .active,
                      stack := .splitBipartition (some zm) ch none none false :: prest },
              rfl, ?_, h_stack⟩
            exact ⟨rfl, hpref, hzmBnd, hlock, fun _ => rfl, hczs, hchOk,
              ⟨rfl, rfl, rfl⟩, trivial⟩
      | notStarted | inChild _ _ | finished => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
    case setChildZ cz =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | some _ => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
        | none =>
          cases hasT with
          | true => exact False.elim hphInv
          | false =>
            cases zm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some zm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream, Except.ok.injEq] at h_step
                subst h_step
                rcases hphInv with ⟨hckN, hctN, _⟩
                subst hckN; subst hctN
                refine ⟨{ mode := .active,
                          stack := .splitBipartition (some zm) ch (some cz) none false :: prest },
                  rfl, ?_, h_stack⟩
                exact ⟨rfl, hpref, hzmBnd, hlock, fun _ => rfl, hczs, hchOk,
                  ⟨rfl, rfl, rfl⟩, trivial⟩
      | notStarted | inArray | finished => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
    case beginBipartitionChildTree =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | none => cases zm1 <;> cases locked <;> cases hasT <;> simp [stepStream] at h_step
        | some cz =>
          cases hasT with
          | true => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
          | false =>
            cases zm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some zm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream, Except.ok.injEq] at h_step
                subst h_step
                rcases hphInv with ⟨hckEq, hctN, _⟩
                subst hckEq; subst hctN
                refine ⟨{ mode := .expectNode,
                          stack := .splitBipartition (some zm) ch (some cz) none true :: prest },
                  rfl, ?_, h_stack⟩
                refine ⟨rfl, hpref, hzmBnd, hlock, fun _ => rfl, hczs, hchOk, ?_,
                  ⟨zm, cz, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
                exact ⟨rfl, (fun h => by cases h), (fun _ h => by cases h)⟩
      | notStarted | inArray | finished => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
    case endBipartitionChild =>
      cases phase with
      | inChild key hasT =>
        cases key with
        | none => cases zm1 <;> cases locked <;> cases hasT <;> simp [stepStream] at h_step
        | some cz =>
          cases hasT with
          | false => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
          | true =>
            cases zm1 with
            | none => cases locked <;> simp [stepStream] at h_step
            | some zm =>
              cases locked with
              | false => simp [stepStream] at h_step
              | true =>
                simp only [stepStream, Except.ok.injEq] at h_step
                subst h_step
                rcases hphInv with ⟨hckEq, hctSome, hctOk⟩
                subst hckEq
                have hctS : ct.isSome = true := hctSome rfl
                cases hctEq : ct with
                | none => simp [hctEq] at hctS
                | some childTree =>
                  have hchildCheck := hctOk childTree hctEq
                  refine ⟨{ mode := .active,
                            stack := .splitBipartition (some zm) ((cz, childTree) :: ch) none none false :: prest },
                    rfl, ?_, h_stack⟩
                  refine ⟨rfl, hpref, hzmBnd, hlock, fun _ => rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, trivial⟩
                  · simp [hczs]
                  · intro entry hentry
                    rcases List.mem_cons.mp hentry with rfl | hmem
                    · exact hchildCheck
                    · exact hchOk entry hmem
      | notStarted | inArray | finished => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
    case endBipartitionChildren =>
      cases phase with
      | inArray =>
        cases zm1 with
        | none => cases locked <;> simp [stepStream] at h_step
        | some zm =>
          cases locked with
          | false => simp [stepStream] at h_step
          | true =>
            simp only [stepStream, Except.ok.injEq] at h_step
            subst h_step
            rcases hphInv with ⟨hckN, hctN, _⟩
            subst hckN; subst hctN
            refine ⟨{ mode := .active,
                      stack := .splitBipartition (some zm) ch none none false :: prest },
              rfl, ?_, h_stack⟩
            exact ⟨rfl, hpref, hzmBnd, hlock, fun _ => rfl, hczs, hchOk,
              ⟨rfl, rfl, rfl⟩, trivial⟩
      | notStarted | inChild _ _ | finished => cases zm1 <;> cases locked <;> simp [stepStream] at h_step
    case endNode =>
      cases zm1 with
      | none => cases locked <;> simp [stepStream] at h_step
      | some zm =>
        cases locked with
        | false => simp [stepStream] at h_step
        | true =>
          simp only [stepStream] at h_step
          split at h_step
          · cases h_step
          · split at h_step
            · cases h_step
            · rename_i hphNot hallNot
              have hphFin : phase = .finished := by
                cases phase with
                | finished => rfl
                | notStarted | inArray | inChild _ _ => exact False.elim (hphNot rfl)
              have hallT : allAdmissiblePresent czs.reverse ctx zm = true := by
                cases h : allAdmissiblePresent czs.reverse ctx zm; simp [h] at hallNot; rfl
              subst hphFin
              rcases hphInv with ⟨hckN, hctN, _⟩
              subst hckN; subst hctN
              injection h_step with hst'
              subst hst'
              have hbndOk := hzmBnd zm rfl
              unfold validBipartitionBound at hbndOk
              simp only [Bool.and_eq_true] at hbndOk
              have hchRev : checkShardTreeWithSpecs.checkChildren
                  ch.reverse ctx cfg.bound cfg.sortedSpecs cfg.level = true := by
                apply checkBipartitionChildren_of_forall
                intro entry hentry
                exact hchOk entry (List.mem_reverse.mp hentry)
              have hmapRev : ch.reverse.map Prod.fst = czs.reverse := by
                rw [List.map_reverse, ← hczs]
              have h_tree : checkShardTreeWithSpecs
                  (.splitBipartition zm ch.reverse) ctx cfg.bound cfg.sortedSpecs cfg.level = true := by
                unfold checkShardTreeWithSpecs
                simp only [hpref, cond_false, Bool.and_eq_true, hmapRev, hallT,
                  hbndOk.2, hchRev, and_self]
              exact deliverSpecChild_preserves_inv cfg rootCtx ctx
                (.splitBipartition zm ch.reverse) srest prest h_tree h_stack

/-- Core single-step simulation theorem: every accepted transition of `stepStream` is matched by
    `stepSpec` and preserves `StateInv`. -/
private theorem stepStream_preserves_inv
    (cfg : StreamConfig) (rootCtx : BranchCtx)
    (st st' : StreamState) (pt : SpecState) (ev : ShardEvent)
    (h_inv : StateInv cfg rootCtx st pt)
    (h_step : stepStream cfg st ev = .ok st') :
    ∃ pt', stepSpec pt ev = some pt' ∧ StateInv cfg rootCtx st' pt' := by
  cases st with
  | mk smode sstack =>
    cases pt with
    | mk pmode pstack =>
      cases smode <;> cases pmode
      all_goals try exact False.elim h_inv
      -- Case 1: expectNode
      case expectNode.expectNode ctx =>
        cases ev
        all_goals try (simp only [stepStream] at h_step; cases h_step; done)
        case startLeaf =>
          simp only [stepStream, Except.ok.injEq] at h_step
          subst h_step
          exact ⟨{ mode := .active, stack := .leaf none :: pstack }, rfl, ⟨rfl, rfl⟩, h_inv⟩
        case startShardRef =>
          simp only [stepStream, Except.ok.injEq] at h_step
          subst h_step
          exact ⟨{ mode := .active, stack := .shardRef none :: pstack }, rfl, ⟨rfl, rfl⟩, h_inv⟩
        case startSplitPrimePower =>
          simp only [stepStream, Except.ok.injEq] at h_step
          subst h_step
          refine ⟨{ mode := .active, stack := .splitPrimePower none none none none none none none :: pstack },
            rfl, ?_, h_inv⟩
          refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
          · intro h; cases h
          · intro h; cases h
          · intro h; cases h
          · intro h; cases h
          · intro _; exact ⟨rfl, by decide⟩
          · intro _; exact ⟨rfl, by decide⟩
          · intro _; exact ⟨rfl, by decide⟩
          · intro h; cases h
          · intro h; cases h
          · intro h; cases h
          · intro _ _ _ h; cases h
          · intro _ _ _ h; cases h
          · intro _ _ _ h; cases h
        case startMinPrime kind =>
          simp only [stepStream] at h_step
          split at h_step
          · cases h_step
          · rename_i hctx_not
            have hctxOk : validMinPrimeCtx ctx = true := by
              cases h : validMinPrimeCtx ctx <;> simp_all
            injection h_step with hst'
            subst hst'
            refine ⟨{ mode := .active, stack := .minPrime kind none none [] none none none none :: pstack },
              rfl, ?_, h_inv⟩
            refine ⟨rfl, rfl, hctxOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, trivial⟩
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h
            · intro h; exact False.elim (h rfl)
            · intro _; exact ⟨rfl, by decide⟩
            · intro _; exact ⟨rfl, by decide⟩
            · intro h; cases h
            · intro h; cases h
            · intro _ h; cases h
            · intro _ _ h; cases h
            · intro _ h; cases h
            · exact ⟨rfl, rfl, rfl, by decide⟩
        case startSplitBipartition =>
          simp only [stepStream] at h_step
          split at h_step
          · cases h_step
          · rename_i hpref_not
            have hpref : Nat.beq ctx.prefixProd 0 = false := by
              cases h : Nat.beq ctx.prefixProd 0 <;> simp_all
            injection h_step with hst'
            subst hst'
            refine ⟨{ mode := .active, stack := .splitBipartition none [] none none false :: pstack },
              rfl, ?_, h_inv⟩
            refine ⟨rfl, hpref, ?_, ?_, ?_, rfl, ?_, ?_, trivial⟩
            · intro _ h; cases h
            · intro h; cases h
            · intro h; exact False.elim (h rfl)
            · intro _ h; cases h
            · exact ⟨rfl, rfl, rfl⟩

      -- Case 2: done (no event can succeed)
      case done.done tree =>
        simp [stepStream] at h_step

      -- Case 3: active
      case active.active =>
        cases sstack with
        | nil => exact False.elim h_inv
        | cons sf srest =>
          cases pstack with
          | nil => exact False.elim h_inv
          | cons pf prest =>
            rcases h_inv with ⟨h_frame, h_stack⟩
            cases sf <;> cases pf
            all_goals try exact False.elim h_frame

            -- 3a: leaf frame
            case leaf.leaf ctx r1 r2 =>
              rcases h_frame with ⟨hr, _⟩
              subst hr
              cases ev
              all_goals try (simp only [stepStream] at h_step; cases h_step; done)
              case setLeafReason r =>
                cases r1 with
                | some _ => simp [stepStream] at h_step
                | none =>
                  simp only [stepStream, Except.ok.injEq] at h_step
                  subst h_step
                  exact ⟨{ mode := .active, stack := .leaf (some r) :: prest }, rfl, ⟨rfl, rfl⟩, h_stack⟩
              case endNode =>
                cases r1 with
                | none => simp [stepStream] at h_step
                | some r =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · rename_i hleaf
                    injection h_step with hst'
                    subst hst'
                    have h_tree : checkShardTreeWithSpecs (.leaf r) ctx cfg.bound cfg.sortedSpecs cfg.level = true := hleaf
                    exact deliverSpecChild_preserves_inv cfg rootCtx ctx (.leaf r) srest prest h_tree h_stack
                  · cases h_step

            -- 3b: shardRef frame
            case shardRef.shardRef ctx s1 s2 =>
              rcases h_frame with ⟨hs, _⟩
              subst hs
              cases ev
              all_goals try (simp only [stepStream] at h_step; cases h_step; done)
              case setShardId sid =>
                cases s1 with
                | some _ => simp [stepStream] at h_step
                | none =>
                  simp only [stepStream, Except.ok.injEq] at h_step
                  subst h_step
                  exact ⟨{ mode := .active, stack := .shardRef (some sid) :: prest }, rfl, ⟨rfl, rfl⟩, h_stack⟩
              case endNode =>
                cases s1 with
                | none => simp [stepStream] at h_step
                | some sid =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · rename_i hlv0
                    have hlv0_f : Nat.beq cfg.level 0 = false := by
                      cases h : Nat.beq cfg.level 0 <;> simp_all
                    cases hfind : findShardSpecSorted cfg.sortedSpecs sid with
                    | none => simp [hfind] at h_step
                    | some spec =>
                      simp only [hfind] at h_step
                      split at h_step
                      · rename_i hspec
                        injection h_step with hst'
                        subst hst'
                        have h_tree : checkShardTreeWithSpecs (.shardRef sid) ctx
                            cfg.bound cfg.sortedSpecs cfg.level = true := by
                          unfold checkShardTreeWithSpecs
                          simp [hlv0_f, hfind, hspec]
                        exact deliverSpecChild_preserves_inv cfg rootCtx ctx (.shardRef sid) srest prest h_tree h_stack
                      · cases h_step

            -- 3c: splitPrimePower frame
            case splitPrimePower.splitPrimePower ctx p1 e1 cert1 locked hasND hasEx hasHi
                p2 e2 cert2 nd ex hi pend =>
              rcases h_frame with ⟨hp, he, hcert, hlock, hndL, hexL, hhiL, hndF, hexF, hhiF,
                hndS, hexS, hhiS, hndOk, hexOk, hhiOk, hpend⟩
              subst hp; subst he; subst hcert
              cases pend with
              | some _ => exact False.elim hpend
              | none =>
                cases ev
                all_goals try (simp only [stepStream] at h_step; cases h_step; done)
                case setPrimeP v =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · split at h_step
                    · cases h_step
                    · rename_i hnotLk hnotP
                      have hlkF : locked = false := by cases locked; rfl; simp at hnotLk
                      have hpNone : p1 = none := by cases p1; rfl; simp at hnotP
                      subst hlkF; subst hpNone
                      injection h_step with hst'
                      subst hst'
                      refine ⟨{ mode := .active,
                                stack := .splitPrimePower (some v) e1 cert1 nd ex hi none :: prest },
                        rfl, ?_, h_stack⟩
                      refine ⟨rfl, rfl, rfl, ?_, hndL, hexL, hhiL, hndF, hexF, hhiF,
                        hndS, hexS, hhiS, ?_, ?_, ?_, trivial⟩
                      · intro h; cases h
                      · intro _ _ t _ _ hnd_eq
                        have hnd_f : hasND = false := by
                          cases h : hasND
                          · rfl
                          · exact absurd (hndL h) (by decide)
                        rw [(hndF hnd_f).1] at hnd_eq; cases hnd_eq
                      · intro _ _ t _ _ hex_eq
                        have hex_f : hasEx = false := by
                          cases h : hasEx
                          · rfl
                          · exact absurd (hexL h) (by decide)
                        rw [(hexF hex_f).1] at hex_eq; cases hex_eq
                      · intro _ _ t _ _ hhi_eq
                        have hhi_f : hasHi = false := by
                          cases h : hasHi
                          · rfl
                          · exact absurd (hhiL h) (by decide)
                        rw [(hhiF hhi_f).1] at hhi_eq; cases hhi_eq
                case setPrimeE v =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · split at h_step
                    · cases h_step
                    · rename_i hnotLk hnotE
                      have hlkF : locked = false := by cases locked; rfl; simp at hnotLk
                      have heNone : e1 = none := by cases e1; rfl; simp at hnotE
                      subst hlkF; subst heNone
                      injection h_step with hst'
                      subst hst'
                      refine ⟨{ mode := .active,
                                stack := .splitPrimePower p1 (some v) cert1 nd ex hi none :: prest },
                        rfl, ?_, h_stack⟩
                      refine ⟨rfl, rfl, rfl, ?_, hndL, hexL, hhiL, hndF, hexF, hhiF,
                        hndS, hexS, hhiS, ?_, ?_, ?_, trivial⟩
                      · intro h; cases h
                      · intro _ _ t _ _ hnd_eq
                        have hnd_f : hasND = false := by
                          cases h : hasND
                          · rfl
                          · exact absurd (hndL h) (by decide)
                        rw [(hndF hnd_f).1] at hnd_eq; cases hnd_eq
                      · intro _ _ t _ _ hex_eq
                        have hex_f : hasEx = false := by
                          cases h : hasEx
                          · rfl
                          · exact absurd (hexL h) (by decide)
                        rw [(hexF hex_f).1] at hex_eq; cases hex_eq
                      · intro _ _ t _ _ hhi_eq
                        have hhi_f : hasHi = false := by
                          cases h : hasHi
                          · rfl
                          · exact absurd (hhiL h) (by decide)
                        rw [(hhiF hhi_f).1] at hhi_eq; cases hhi_eq
                case setPrimeCert c =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · split at h_step
                    · cases h_step
                    · rename_i hnotLk hnotC
                      have hlkF : locked = false := by cases locked; rfl; simp at hnotLk
                      have hcNone : cert1 = none := by cases cert1; rfl; simp at hnotC
                      subst hlkF; subst hcNone
                      injection h_step with hst'
                      subst hst'
                      refine ⟨{ mode := .active,
                                stack := .splitPrimePower p1 e1 (some c) nd ex hi none :: prest },
                        rfl, ?_, h_stack⟩
                      refine ⟨rfl, rfl, rfl, ?_, hndL, hexL, hhiL, hndF, hexF, hhiF,
                        hndS, hexS, hhiS, hndOk, hexOk, hhiOk, trivial⟩
                      intro h; cases h
                case skipNotDiv =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · rename_i hnotND
                    have hndFalse : hasND = false := by cases hasND; rfl; exact False.elim (hnotND rfl)
                    have hndNone : nd = none := (hndF hndFalse).1
                    subst hndNone
                    cases hlk : lockPrimePowerParams ctx p1 e1 cert1 with
                    | error _ => simp [hlk] at h_step
                    | ok pair =>
                      rcases pair with ⟨pv, ev'⟩
                      rcases lockPrimePowerParams_ok hlk with ⟨hp1, he1, hhdr, hmode⟩
                      subst hp1; subst he1
                      simp only [hlk] at h_step
                      split at h_step
                      · rename_i hhasHi
                        injection h_step with hst'
                        subst hst'
                        refine ⟨{ mode := .active,
                                  stack := .splitPrimePower (some pv) (some ev') cert1
                                    (some (.leaf .targetBound)) ex hi none :: prest },
                          rfl, ?_, h_stack⟩
                        refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                          ?_, hexF, hhiF, fun _ _ => rfl, hexS, hhiS, ?_, hexOk, hhiOk, trivial⟩
                        · intro _; exact ⟨pv, ev', rfl, rfl, hhdr, hmode⟩
                        · intro h; cases h
                        · intro pv' ev'' _ hp' he' _ hnoHi
                          injection hp' with h1; injection he' with h2
                          subst h1; subst h2
                          rw [hhasHi] at hnoHi; cases hnoHi
                      · cases h_step
                case beginNotDiv =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · rename_i hnotND
                    have hndFalse : hasND = false := by cases hasND; rfl; exact False.elim (hnotND rfl)
                    have hndNone : nd = none := (hndF hndFalse).1
                    subst hndNone
                    cases hlk : lockPrimePowerParams ctx p1 e1 cert1 with
                    | error _ => simp [hlk] at h_step
                    | ok pair =>
                      rcases pair with ⟨pv, ev'⟩
                      rcases lockPrimePowerParams_ok hlk with ⟨hp1, he1, hhdr, hmode⟩
                      subst hp1; subst he1
                      simp only [hlk] at h_step
                      split at h_step
                      · cases h_step
                      · rename_i hnoHi
                        have hnoHiF : ctx.hasHigherDiv pv (Nat.mul 2 ev') = false := by
                          cases h : ctx.hasHigherDiv pv (Nat.mul 2 ev'); rfl; exact False.elim (hnoHi h)
                        injection h_step with hst'
                        subst hst'
                        refine ⟨{ mode := .expectNode,
                                  stack := .splitPrimePower (some pv) (some ev') cert1
                                    none ex hi (some .notDiv) :: prest },
                          rfl, ?_, h_stack⟩
                        refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                          ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexOk, hhiOk, ?_⟩
                        · intro _; exact ⟨pv, ev', rfl, rfl, hhdr, hmode⟩
                        · intro h; cases h
                        · intro h; exact ⟨(hexF h).1, by decide⟩
                        · intro h; exact ⟨(hhiF h).1, by decide⟩
                        · intro _ hne; exact False.elim (hne rfl)
                        · intro h _; exact hexS h (by decide)
                        · intro h _; exact hhiS h (by decide)
                        · intro _ _ _ _ _ h; cases h
                        · exact ⟨pv, ev', rfl, rfl, rfl, rfl, rfl, hnoHiF, rfl⟩
                case beginExact =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · rename_i hnotEx
                    have hexFalse : hasEx = false := by cases hasEx; rfl; exact False.elim (hnotEx rfl)
                    have hexNone : ex = none := (hexF hexFalse).1
                    subst hexNone
                    cases hlk : lockPrimePowerParams ctx p1 e1 cert1 with
                    | error _ => simp [hlk] at h_step
                    | ok pair =>
                      rcases pair with ⟨pv, ev'⟩
                      rcases lockPrimePowerParams_ok hlk with ⟨hp1, he1, hhdr, hmode⟩
                      subst hp1; subst he1
                      simp only [hlk, Except.ok.injEq] at h_step
                      subst h_step
                      refine ⟨{ mode := .expectNode,
                                stack := .splitPrimePower (some pv) (some ev') cert1
                                  nd none hi (some .exact) :: prest },
                        rfl, ?_, h_stack⟩
                      refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                        ?_, ?_, ?_, ?_, ?_, ?_, hndOk, ?_, hhiOk, ?_⟩
                      · intro _; exact ⟨pv, ev', rfl, rfl, hhdr, hmode⟩
                      · intro h; exact ⟨(hndF h).1, by decide⟩
                      · intro h; cases h
                      · intro h; exact ⟨(hhiF h).1, by decide⟩
                      · intro h _; exact hndS h (by decide)
                      · intro _ hne; exact False.elim (hne rfl)
                      · intro h _; exact hhiS h (by decide)
                      · intro _ _ _ _ _ h; cases h
                      · exact ⟨pv, ev', rfl, rfl, rfl, rfl, rfl, rfl⟩
                case beginHigher =>
                  simp only [stepStream] at h_step
                  split at h_step
                  · cases h_step
                  · rename_i hnotHi
                    have hhiFalse : hasHi = false := by cases hasHi; rfl; exact False.elim (hnotHi rfl)
                    have hhiNone : hi = none := (hhiF hhiFalse).1
                    subst hhiNone
                    cases hlk : lockPrimePowerParams ctx p1 e1 cert1 with
                    | error _ => simp [hlk] at h_step
                    | ok pair =>
                      rcases pair with ⟨pv, ev'⟩
                      rcases lockPrimePowerParams_ok hlk with ⟨hp1, he1, hhdr, hmode⟩
                      subst hp1; subst he1
                      simp only [hlk, Except.ok.injEq] at h_step
                      subst h_step
                      refine ⟨{ mode := .expectNode,
                                stack := .splitPrimePower (some pv) (some ev') cert1
                                  nd ex none (some .higher) :: prest },
                        rfl, ?_, h_stack⟩
                      refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                        ?_, ?_, ?_, ?_, ?_, ?_, hndOk, hexOk, ?_, ?_⟩
                      · intro _; exact ⟨pv, ev', rfl, rfl, hhdr, hmode⟩
                      · intro h; exact ⟨(hndF h).1, by decide⟩
                      · intro h; exact ⟨(hexF h).1, by decide⟩
                      · intro h; cases h
                      · intro h _; exact hndS h (by decide)
                      · intro h _; exact hexS h (by decide)
                      · intro _ hne; exact False.elim (hne rfl)
                      · intro _ _ _ _ _ h; cases h
                      · exact ⟨pv, ev', rfl, rfl, rfl, rfl, rfl, rfl⟩
                case endNode =>
                  cases p1 with
                  | none => simp [stepStream] at h_step
                  | some pv =>
                    cases e1 with
                    | none => simp [stepStream] at h_step
                    | some ev' =>
                      cases locked with
                      | false => simp [stepStream] at h_step
                      | true =>
                        simp only [stepStream] at h_step
                        split at h_step
                        · cases h_step
                        · split at h_step
                          · cases h_step
                          · split at h_step
                            · cases h_step
                            · rename_i hExNot hHiNot hNdCond
                              have hexT : hasEx = true := by cases hasEx; simp at hExNot; rfl
                              have hhiT : hasHi = true := by cases hasHi; simp at hHiNot; rfl
                              injection h_step with hst'
                              subst hst'
                              rcases hlock rfl with ⟨pv0, ev0, hp0, he0, hhdr, hmode⟩
                              injection hp0 with hpEq; injection he0 with heEq
                              subst hpEq; subst heEq
                              have hexSome : ex.isSome = true := hexS hexT (by decide)
                              have hhiSome : hi.isSome = true := hhiS hhiT (by decide)
                              cases hexEq : ex with
                              | none => simp [hexEq] at hexSome
                              | some exTree =>
                                cases hhiEq : hi with
                                | none => simp [hhiEq] at hhiSome
                                | some hiTree =>
                                  have hexCheck := hexOk pv ev' exTree rfl rfl hexEq
                                  have hhiCheck := hhiOk pv ev' hiTree rfl rfl hhiEq
                                  let ndTree := nd.getD (.leaf .targetBound)
                                  have h_tree : checkShardTreeWithSpecs
                                      (.splitPrimePower pv ev' ndTree exTree hiTree (cert1.getD none))
                                      ctx cfg.bound cfg.sortedSpecs cfg.level = true := by
                                    unfold checkShardTreeWithSpecs
                                    unfold validPrimePowerHeader at hhdr
                                    unfold validPrimePowerMode at hmode
                                    simp only [hhdr, Bool.not_true, cond_false]
                                    cases hhd : ctx.hasHigherDiv pv (Nat.mul 2 ev') with
                                    | true =>
                                      simp only [cond_true, Bool.and_eq_true]
                                      exact ⟨hexCheck, hhiCheck⟩
                                    | false =>
                                      simp only [hhd, cond_false, Bool.and_eq_true] at hmode ⊢
                                      rcases hmode with ⟨he1_beq, hnoAnyHi⟩
                                      have hev_eq1 : ev' = 1 := Nat.eq_of_beq_eq_true he1_beq
                                      subst hev_eq1
                                      have hndT : hasND = true := by
                                        cases hasND; simp [hhd] at hNdCond; rfl
                                      have hndSome : nd.isSome = true := hndS hndT (by decide)
                                      cases hndEq : nd with
                                      | none => simp [hndEq] at hndSome
                                      | some nt =>
                                        have hndCheck := hndOk pv 1 nt rfl rfl hndEq hhd
                                        have hnoAnyHiF : ctx.hasAnyHigherPrime pv = false := by
                                          cases h : ctx.hasAnyHigherPrime pv; rfl; simp [h] at hnoAnyHi
                                        simp only [he1_beq, cond_true, hnoAnyHiF, cond_false,
                                          Bool.and_eq_true, ndTree, hndEq, Option.getD_some]
                                        exact ⟨⟨hndCheck, hexCheck⟩, hhiCheck⟩
                                  exact deliverSpecChild_preserves_inv cfg rootCtx ctx
                                    (.splitPrimePower pv ev' ndTree exTree hiTree (cert1.getD none))
                                    srest prest h_tree h_stack

            -- 3d: minPrime frame
            case minPrime.minPrime k1 ctx pm1 locked hasNM phase hasTail cps
                k2 pm2 nm ch ck ct tl pend =>
              exact stepStream_minPrime_inv cfg rootCtx k1 k2 ctx pm1 pm2 locked hasNM phase
                hasTail cps nm ch ck ct tl pend srest prest st' ev h_frame h_stack h_step

            -- 3e: splitBipartition frame
            case splitBipartition.splitBipartition ctx zm1 locked phase czs
                zm2 ch ck ct pendChild =>
              exact stepStream_splitBipartition_inv cfg rootCtx ctx zm1 zm2 locked phase czs
                ch ck ct pendChild srest prest st' ev h_frame h_stack h_step

/-- Multi-step induction lifting `stepStream_preserves_inv` across `List.foldlM`. -/
private theorem foldlM_stepStream_preserves_inv
    (cfg : StreamConfig) (rootCtx : BranchCtx) (evs : List ShardEvent)
    (st st' : StreamState) (pt : SpecState)
    (h_inv : StateInv cfg rootCtx st pt)
    (h_fold : evs.foldlM (stepStream cfg) st = .ok st') :
    ∃ pt', evs.foldlM stepSpec pt = some pt' ∧ StateInv cfg rootCtx st' pt' := by
  induction evs generalizing st pt with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h_fold
    subst h_fold
    exact ⟨pt, rfl, h_inv⟩
  | cons ev rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h_fold
    cases h_step : stepStream cfg st ev with
    | error err => simp [h_step] at h_fold
    | ok stMid =>
      simp only [h_step] at h_fold
      rcases stepStream_preserves_inv cfg rootCtx st stMid pt ev h_inv h_step with
        ⟨ptMid, h_spec, h_invMid⟩
      rcases ih stMid ptMid h_invMid h_fold with ⟨ptFin, h_specRest, h_invFin⟩
      refine ⟨ptFin, ?_, h_invFin⟩
      simp only [List.foldlM_cons, bind, Option.bind, h_spec, h_specRest]

/-- Main machine-checked soundness theorem for the pure streaming shard checker:
    acceptance of `evs` guarantees that `evs` parses to a `CertTree` passing
    `UALBF.Certificate.checkShardTreeWithSpecs`. -/
@[ualbf_core_theorem]
theorem runStream_sound
    (rootCtx : BranchCtx) (bound : Nat) (sortedSpecs : Array ShardSpec) (level : Nat)
    (evs : List ShardEvent)
    (h_ok : runStreamCheck rootCtx bound sortedSpecs level evs = .ok ()) :
    ∃ tree : CertTree,
      parseTreeEvents evs = some tree ∧
      checkShardTreeWithSpecs tree rootCtx bound sortedSpecs level = true := by
  unfold runStreamCheck at h_ok
  simp only [bind, Except.bind] at h_ok
  let cfg : StreamConfig := { bound := bound, sortedSpecs := sortedSpecs, level := level }
  cases h_fold : evs.foldlM (stepStream cfg) (StreamState.init rootCtx) with
  | error err => simp [cfg, h_fold] at h_ok
  | ok finalSt =>
    simp only [cfg, h_fold] at h_ok
    have h_init : StateInv cfg rootCtx (StreamState.init rootCtx) SpecState.init := rfl
    rcases foldlM_stepStream_preserves_inv cfg rootCtx evs
        (StreamState.init rootCtx) finalSt SpecState.init h_init h_fold with
      ⟨finalPt, h_specFold, h_finInv⟩
    unfold StreamState.finish at h_ok
    cases hsm : finalSt.mode with
    | expectNode _ => simp [hsm] at h_ok
    | active => simp [hsm] at h_ok
    | done =>
      cases hss : finalSt.stack with
      | cons _ _ => simp [hsm, hss] at h_ok
      | nil =>
        unfold StateInv at h_finInv
        simp only [hsm] at h_finInv
        cases hpm : finalPt.mode with
        | expectNode => simp [hpm] at h_finInv
        | active => simp [hpm] at h_finInv
        | done tree =>
          simp only [hpm] at h_finInv
          rcases h_finInv with ⟨_, hps, hcheck⟩
          refine ⟨tree, ?_, hcheck⟩
          unfold parseTreeEvents
          simp only [bind, Option.bind, h_specFold, hpm, hps]

/-! ### Part 5: Pure-Kernel Regression Unit Tests (`decide`) -/

/-- Valid streaming `split_bipartition` for `N ≤ 8` is accepted. -/
theorem positive_stream_bipartition_8_passes :
    (runStreamCheck BranchCtx.root 8 #[] 0 [
      .startSplitBipartition,
      .setZMax 2,
      .beginBipartitionChildren,
      .startBipartitionChild,
      .setChildZ 1,
      .beginBipartitionChildTree,
      .startLeaf,
      .setLeafReason (.directCheck none),
      .endNode,
      .endBipartitionChild,
      .endBipartitionChildren,
      .endNode
    ]).isOk = true := by
  decide

/-- Forged `split_min_prime` attempting to overwrite `p_max` after eager `tail` check is rejected. -/
theorem negative_stream_duplicate_pmax_rejected :
    (runStreamCheck BranchCtx.root 1000000000000000000 #[] 0 [
      .startMinPrime .splitMinPrime,
      .setPMax 1000000000000,
      .beginNoMore,
      .startLeaf,
      .setLeafReason (.directCheck none),
      .endNode,
      .beginTail,
      .startLeaf,
      .setLeafReason .targetBound,
      .endNode,
      .setPMax 2,
      .beginMinPrimeChildren,
      .endMinPrimeChildren,
      .endNode
    ]).isOk = false := by
  decide

/-- Forged `split_prime_power` duplicating `p` after child start is rejected. -/
theorem negative_stream_duplicate_prime_p_rejected :
    (runStreamCheck BranchCtx.root 100 #[] 0 [
      .startSplitPrimePower,
      .setPrimeP 3,
      .setPrimeE 1,
      .beginNotDiv,
      .startLeaf,
      .setLeafReason (.abundancyTailBound 1),
      .endNode,
      .setPrimeP 5,
      .endNode
    ]).isOk = false := by
  decide

/-- Forged `split_bipartition` child duplicating `z` after `tree` is rejected. -/
theorem negative_stream_duplicate_child_z_rejected :
    (runStreamCheck BranchCtx.root 8 #[] 0 [
      .startSplitBipartition,
      .setZMax 2,
      .beginBipartitionChildren,
      .startBipartitionChild,
      .setChildZ 1,
      .beginBipartitionChildTree,
      .startLeaf,
      .setLeafReason (.directCheck none),
      .endNode,
      .setChildZ 3,
      .endBipartitionChild,
      .endBipartitionChildren,
      .endNode
    ]).isOk = false := by
  decide

end UALBF.Certificate.StreamChecker
