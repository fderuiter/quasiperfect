import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
import Quasiperfect.Kernel.ReflectiveCertCore
/-!
# Polymorphic Zero-Mathlib RefutationTree AST

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`String`/`List`/`Option`)
certificate data types, with ZERO Mathlib imports, ZERO `Lean.Data.Json`
imports, and ZERO verifier-specific core imports so kernel reduction via
`rfl`/`decide` is fast, deterministic, and decoupled across verifier families.

Each verifier family defines its own concrete leaf type `α` and instantiates
`RefutationTree α` locally, avoiding cross-family rebuild fan-out when a single
verifier leaf plugin is added or modified.
-/

namespace UALBF.Kernel

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.QPN.ReflectiveCertCore

/-- Unified last-prime range witness covering both Hagis-Cohen (`P6Witness`)
    and `3 ∣ N ∧ ω(N) = 7` (`P7Witness`). -/
inductive LastPrimeWitness where
  | comp (d : Nat) : LastPrimeWitness
  | minExp : LastPrimeWitness
  | split2 : LastPrimeWitness
  | modM : LastPrimeWitness
  | disc (s : Nat) : LastPrimeWitness
  | oddSpecial : LastPrimeWitness
  deriving Repr, BEq

/-- Refutation candidate for a single odd integer `P ∈ [pLo, pHi]` inside a
    second-largest prime factor interval trap (`pInterval`). -/
inductive PCandidateNode (T : Type) where
  | composite (d : Nat) : PCandidateNode T
  | primeRefute (eP : Nat) (wits : List ExpWitness) (tree : T) : PCandidateNode T
  deriving Repr

/-- Polymorphic zero-Mathlib refutation tree AST supporting exhaustive case splits,
    external shard references, and verifier-local leaf types `α`. -/
inductive RefutationTree (α : Type) where
  /-- Terminal refutation leaf carrying a verifier-specific payload of type `α`. -/
  | leaf (plugin : α) : RefutationTree α
  /-- External shard reference resolved by sharded skeleton/bundle verifiers. -/
  | shardRef (shardId : String) : RefutationTree α
  /-- Bounded QPN prime-power valuation split (`p ∤ N`, `p^(2e) ‖ N`, `p^(2e+2) ∣ N`). -/
  | splitPrimePower (p e : Nat) (notDiv exact higher : RefutationTree α)
      (pCert : Option PrimalityCert := none) : RefutationTree α
  /-- Bounded QPN minimum unassigned prime split. -/
  | splitMinPrime (pMax : Nat) (noMore : RefutationTree α)
      (children : List (Nat × RefutationTree α)) (tail : RefutationTree α) : RefutationTree α
  /-- Bounded QPN next-prime branch split. -/
  | branchNextPrime (pMax : Nat) (noMore : RefutationTree α)
      (children : List (Nat × RefutationTree α)) (tail : RefutationTree α) : RefutationTree α
  /-- Bounded QPN bipartition suffix split (`N_R = z^2`). -/
  | splitBipartition (zMax : Nat) (children : List (Nat × RefutationTree α)) : RefutationTree α
  /-- Exponent split with association-list gap witnesses (`v_p = e` vs `v_p ≥ eNext`). -/
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness))
      (cEq cGe : RefutationTree α) : RefutationTree α
  /-- Exponent split with positional gap witnesses (`SmoothnessStraddle` / `SecondLargest`). -/
  | splitExpGap (idx nextE : Nat) (gapWits : List ExpWitness)
      (loFixed hiGe : RefutationTree α) : RefutationTree α
  /-- Exponent floor lift without branching (`HagisCohen.liftExp`). -/
  | liftExp (idx eNext : Nat) (wits : List (Nat × ExpWitness))
      (c : RefutationTree α) : RefutationTree α
  /-- Next-prime enumeration branch with tail continuation (`HagisCohen` / `Div3Omega8`). -/
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × RefutationTree α))
      (T : Nat) (cTail : RefutationTree α) : RefutationTree α
  /-- Wheel-sieve range sweep with BTree exception subtrees (`p5Sweep` / `twoPrimeSweep`). -/
  | sweepRange (ln ld un ud lo hi depth : Nat)
      (exceptions : BTree (Nat × List (Nat × ExpWitness) × RefutationTree α)) : RefutationTree α
  /-- Finite largest-prime interval trap (`SecondLargest.pInterval`). -/
  | pInterval (pCands : List (PCandidateNode (RefutationTree α))) : RefutationTree α
  /-- Finite two-prime pair interval trap (`SecondLargest.p2Interval`). -/
  | p2Interval (p2Hi : Nat) (p2Cands : List (PCandidateNode (RefutationTree α))) : RefutationTree α
  /-- Finite three-prime triple interval trap (`SecondLargest.p3Interval`). -/
  | p3Interval (p3Hi : Nat) (p3Cands : List (PCandidateNode (RefutationTree α))) : RefutationTree α
  deriving Repr

instance {α : Type} : Inhabited (RefutationTree α) :=
  ⟨.shardRef ""⟩

end UALBF.Kernel
