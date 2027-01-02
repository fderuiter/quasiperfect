import Quasiperfect.Kernel.EllipticTailVerifier.BranchBridge
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.ValuationOrderCert

/-!
# Layer 3 Pure-Kernel Sharded `EllipticTail` Branch Closure Certificate

End-to-end kernel-verified (`by decide`, zero `sorry`, zero `native_decide`)
demonstration of:
1. Sharded `.onePrimeRange` closure (`.ellipticTailShardedOnePrime`) on an active
   `BranchCtx` with **non-empty** `ctx.higherDivs = [(7, 2)]`.
2. Sharded `.twoPrimePRange` closure (`.ellipticTailShardedTwoPrime`) on an active
   `BranchCtx` with **non-empty** `ctx.higherDivs = [(7, 2)]`.
3. Lifting both sharded branch leaves into unconditional refutations via
   `checkEllipticTailBranchLeaf_sound`.
-/

namespace UALBF.QPN.EllipticTailShardedBranchCert

open UALBF
open NumberTheory.PrimalityCert
open UALBF.QPN.BasicProperties
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.Certificate
open UALBF.Certificate.Soundness (CtxHolds)
open UALBF.Certificate.EllipticTailCert

/-- FactorCert for `m₀ = 15 = 3^1 * 5^1` (`σ(15²) = 13 * 31 = 403`). -/
def factorCert15 : NumberTheory.PrimalityCert.FactorCert :=
  { n := 15, factors := [(3, 1), (5, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 5] }

/-- Active `BranchCtx` with `prefixProd = 15² = 225`, `sigmaPrefix = 403`,
    and **non-empty** `higherDivs = [(7, 2)]`, `minPrime = 11`. -/
def nonEmptyHigherDivCtx15 : BranchCtx :=
  { exactVals := [(3, 1), (5, 1)],
    prefixProd := 225,
    sigmaPrefix := 403,
    excluded := [],
    higherDivs := [(7, 2)],
    minPrime := 11,
    fixedSuffix := none }

/-- Two-shard `.onePrimeRange` list covering `[3, 11)` and `[11, 27)` for `(15, 403)`. -/
def shardedOnePrime15 : List EllipticTailCert :=
  [ .onePrimeRange 15 403 factorCert15 3 2,
    .onePrimeRange 15 403 factorCert15 11 3 ]

/-- Two-shard `.twoPrimePRange` list covering `p ∈ [3, 11)` and `p ∈ [11, 27)` for `(15, 403)`. -/
def shardedTwoPrime15 : List EllipticTailCert :=
  [ .twoPrimePRange 15 403 factorCert15 3 2 5,
    .twoPrimePRange 15 403 factorCert15 11 3 5 ]

/-- Sharded one-prime branch leaf (bound `15² * 7² * 11² - 1 = 1,334,024`). -/
def shardedOnePrimeLeaf15 : EllipticTailBranchLeaf :=
  .ellipticTailShardedOnePrime 15 403 factorCert15 shardedOnePrime15

/-- Sharded two-prime branch leaf (bound `15² * 7² * 11² * 13² - 1 = 225,450,224`). -/
def shardedTwoPrimeLeaf15 : EllipticTailBranchLeaf :=
  .ellipticTailShardedTwoPrime 15 403 factorCert15 shardedOnePrime15 shardedTwoPrime15

theorem shardedOnePrimeBranch15_valid :
    checkEllipticTailBranchLeaf shardedOnePrimeLeaf15 nonEmptyHigherDivCtx15 1334024 = true := by
  decide

theorem shardedTwoPrimeBranch15_valid :
    checkEllipticTailBranchLeaf shardedTwoPrimeLeaf15 nonEmptyHigherDivCtx15 225450224 = true := by
  decide

/-- Unconditional sharded one-prime branch refutation with non-empty `ctx.higherDivs`. -/
@[ualbf_core_theorem]
theorem ellipticTail_sharded_onePrime_branch15_refuted {N : ℕ}
    (hctx : CtxHolds nonEmptyHigherDivCtx15 N) (hN_le : N ≤ 1334024)
    (h_qpn : IsQuasiperfect N) : False :=
  checkEllipticTailBranchLeaf_sound UALBF.QPN.PrasadSunitha.omegaBoundsHyp
    improvedPrimeFloorTable_valid shardedOnePrimeLeaf15 nonEmptyHigherDivCtx15 1334024 N
    shardedOnePrimeBranch15_valid hctx hN_le h_qpn

/-- Unconditional sharded two-prime branch refutation with non-empty `ctx.higherDivs`. -/
@[ualbf_core_theorem]
theorem ellipticTail_sharded_twoPrime_branch15_refuted {N : ℕ}
    (hctx : CtxHolds nonEmptyHigherDivCtx15 N) (hN_le : N ≤ 225450224)
    (h_qpn : IsQuasiperfect N) : False :=
  checkEllipticTailBranchLeaf_sound UALBF.QPN.PrasadSunitha.omegaBoundsHyp
    improvedPrimeFloorTable_valid shardedTwoPrimeLeaf15 nonEmptyHigherDivCtx15 225450224 N
    shardedTwoPrimeBranch15_valid hctx hN_le h_qpn

end UALBF.QPN.EllipticTailShardedBranchCert
