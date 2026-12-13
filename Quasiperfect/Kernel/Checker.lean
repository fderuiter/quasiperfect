import Quasiperfect.Kernel.Core
/-!
# UALBF Proof-Tree Certificate Diagnostic Checker

Re-exports the zero-Mathlib executable core (`UALBF.Certificate.Core`) and
provides human-readable diagnostic path-reporting checkers (`checkCertDetailed`,
`checkSkeletonDetailed`, `checkShardTreeDetailed`) for the standalone native
`validator` CLI.
-/

namespace UALBF.Certificate

/-- Format an optional suffix root `z` for human-readable diagnostics. -/
def formatSuffixRoot : Option Nat → String
  | some z => s!"{z}"
  | none => "unset"

/-- Diagnostic leaf checker returning a human-readable error message on rejection. -/
def checkLeafDetailed (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) (path : String) :
    Except String Unit :=
  if checkLeaf reason ctx bound then
    Except.ok ()
  else
    match reason with
    | .targetBound =>
      Except.error s!"{path}: target_bound failed (forced divisor {ctx.forcedDiv} does not exceed bound {bound})"
    | .sieveMod8 p e q _ =>
      Except.error s!"{path}: sieve_mod8(p={p}, e={e}, q={q}) witness invalid"
    | .sieveMod3 p e =>
      Except.error s!"{path}: sieve_mod3(p={p}, e={e}) witness invalid"
    | .sieveMod5 p e =>
      Except.error s!"{path}: sieve_mod5(p={p}, e={e}) witness invalid"
    | .touchardMod24 _ =>
      Except.error s!"{path}: touchard_mod24 failed (prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .touchardMod72 _ =>
      Except.error s!"{path}: touchard_mod72 failed (prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, 3∣N={ctx.primeDivides 3}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .mod5Reachability _ =>
      Except.error s!"{path}: mod5_reachability failed (prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, 5∣N={ctx.primeDivides 5}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .specialFactorParity _ =>
      Except.error s!"{path}: special_factor_parity failed (special_count={countSpecialExact ctx.exactVals}, min_prime={ctx.minPrime}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .mod16Conservation _ =>
      Except.error s!"{path}: mod16_conservation failed (prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, σ(N_L)%16={ctx.sigmaPrefix % 16}, min_prime={ctx.minPrime}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .prasadSunitha primeLimit components =>
      Except.error s!"{path}: prasad_sunitha failed (prime limit {primeLimit}, {components.length} component(s))"
    | .eulerCeiling =>
      let ps := ctx.assignedPrimes
      let (cNum, cDen) := ctx.eulerCeilingRat
      Except.error s!"{path}: euler_ceiling failed (product {eulerProdNum ps}/{eulerProdDen ps} < ceiling {cNum}/{cDen})"
    | .coprime3Omega8 primeLimit components =>
      Except.error s!"{path}: coprime3_omega8 failed (prime limit {primeLimit}, {components.length} component(s))"
    | .div3Omega7 primeLimit components =>
      Except.error s!"{path}: div3_omega7 failed (prime limit {primeLimit}, {components.length} component(s))"
    | .mod8ExpBound p e =>
      Except.error s!"{path}: mod8_exp_bound(p={p}, e={e}) witness invalid"
    | .suffixCongruence =>
      Except.error s!"{path}: suffix_congruence failed (prefix product N_L={ctx.prefixProd}, prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .directCheck _ =>
      Except.error s!"{path}: direct_check failed (prefix product N_L={ctx.prefixProd}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .abundancyOverflow =>
      Except.error s!"{path}: abundancy_overflow failed (σ(N_L)={ctx.sigmaPrefix} does not exceed overflow threshold for N_L={ctx.prefixProd})"
    | .abundancyStarvation kMax =>
      Except.error s!"{path}: abundancy_starvation(k_max={kMax}) failed at min_prime={ctx.minPrime}, forced_div={ctx.forcedDiv}, bound={bound}"
    | .abundancyTailBound kMax =>
      Except.error s!"{path}: abundancy_tail_bound(k_max={kMax}) failed at min_prime={ctx.minPrime}, forced_div={ctx.forcedDiv}, bound={bound}"
    | .prefixSigmaCoprime d =>
      Except.error s!"{path}: prefix_sigma_coprime(d={d}) failed (N_L={ctx.prefixProd}, σ(N_L)={ctx.sigmaPrefix})"
    | .lastPrimeDiscriminant =>
      Except.error s!"{path}: last_prime_discriminant failed at N_L={ctx.prefixProd}, min_prime={ctx.minPrime}, bound={bound}"
    | .singlePrimeQuadratic =>
      Except.error s!"{path}: single_prime_quadratic failed at N_L={ctx.prefixProd}, min_prime={ctx.minPrime}, bound={bound}"
    | .twoPrimeTerminal pMax =>
      Except.error s!"{path}: two_prime_terminal(p_max={pMax}) failed at N_L={ctx.prefixProd}, min_prime={ctx.minPrime}, bound={bound}"
    | .unsound r =>
      Except.error s!"{path}: rejected unsound or unproven prune rule '{r}'"

/-- Find the first admissible `z ≤ zMax` missing from `zs`, if any. -/
def firstMissingAdmissible (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Option Nat :=
  (List.range (zMax + 1)).find? fun z =>
    isAdmissibleSuffixRoot ctx z && !(zs.any (fun z' => z' == z))

/-- Diagnostic proof-tree checker returning the exact failing node path on rejection. -/
def checkNodeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat) (path : String) :
    Except String Unit :=
  match tree with
  | .leaf reason => checkLeafDetailed reason ctx bound path
  | .shardRef shardId =>
    Except.error s!"{path}: shard_ref '{shardId}' is not permitted in monolithic proof-tree verification"
  | .splitPrimePower p e notDiv exact higher pCert =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeWithWitness p pCert && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters or primality witness"
    else if ctx.hasHigherDiv p (2 * e) then do
      checkNodeDetailed exact (ctx.withExact p e) bound (here ++ ".exact")
      checkNodeDetailed higher (ctx.withHigher p e) bound (here ++ ".higher")
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkNodeDetailed notDiv (ctx.withExcluded p) bound (here ++ ".not_div")
        checkNodeDetailed exact (ctx.withExact p 1) bound (here ++ ".exact")
        checkNodeDetailed higher (ctx.withHigher p 1) bound (here ++ ".higher")
    else
      Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
  | .splitMinPrime pMax noMore children tail =>
    let here := s!"{path} -> splitMinPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid splitMinPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkNodeDetailed noMore (ctx.withFixedSuffix 1) bound (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound m pMax here
      checkNodeDetailed tail (ctx.withMinPrime (pMax + 1)) bound (here ++ ".tail")
  | .branchNextPrime pMax noMore children tail =>
    let here := s!"{path} -> branchNextPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid branchNextPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkNodeDetailed noMore (ctx.withFixedSuffix 1) bound (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound m pMax here
      checkNodeDetailed tail (ctx.withMinPrime (pMax + 1)) bound (here ++ ".tail")
  | .splitBipartition zMax children =>
    let here := s!"{path} -> splitBipartition(N_L={ctx.prefixProd})"
    if ctx.prefixProd == 0 then
      Except.error s!"{here}: prefix product N_L is zero"
    else if !((zMax + 1) * (zMax + 1) > bound / ctx.prefixProd) then
      Except.error s!"{here}: z_max={zMax} too small for bound={bound} and N_L={ctx.prefixProd}"
    else
      match firstMissingAdmissible (children.map Prod.fst) ctx zMax with
      | some missingZ =>
        Except.error s!"{here}: missing required suffix child branch for z={missingZ}"
      | none =>
        checkChildrenDetailed children ctx bound here
where
  checkMinPrimeChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → String → Except String Unit
    | [], _, _, _, _, _ => Except.ok ()
    | (p, child) :: rest, ctx, bound, m, pMax, here =>
      if !(isPrimeBool p && p % 2 == 1 && m <= p && p <= pMax && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
        Except.error s!"{here}[p={p}]: invalid min-prime child parameter"
      else do
        checkNodeDetailed child (ctx.withMinPrimeChoice p) bound s!"{here}[p={p}]"
        checkMinPrimeChildrenDetailed rest ctx bound m pMax here
  checkChildrenDetailed : List (Nat × CertTree) → BranchCtx → Nat → String → Except String Unit
    | [], _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, here => do
      checkNodeDetailed child (ctx.withFixedSuffix z) bound s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound here

/-- Top-level diagnostic checker. -/
def checkCertDetailed (tree : CertTree) (bound : Nat) : Except String Unit :=
  checkNodeDetailed tree BranchCtx.root bound "root"

/-- Diagnostic skeleton checker over a pre-sorted `Array ShardSpec`
    returning the exact failing node path on rejection. -/
def checkSkeletonNodeDetailedSorted (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (path : String) : Except String Unit :=
  match tree with
  | .leaf reason => checkLeafDetailed reason ctx bound path
  | .shardRef shardId =>
    match findShardSpecSorted specs shardId with
    | none =>
      Except.error s!"{path}: shard_ref '{shardId}' not found in bundle manifest"
    | some spec =>
      if spec.expectedCtx == ctx then
        Except.ok ()
      else
        Except.error s!"{path}: shard_ref '{shardId}' expected_ctx mismatch"
  | .splitPrimePower p e notDiv exact higher pCert =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeWithWitness p pCert && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters or primality witness"
    else if ctx.hasHigherDiv p (2 * e) then do
      checkSkeletonNodeDetailedSorted exact (ctx.withExact p e) bound specs (here ++ ".exact")
      checkSkeletonNodeDetailedSorted higher (ctx.withHigher p e) bound specs (here ++ ".higher")
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkSkeletonNodeDetailedSorted notDiv (ctx.withExcluded p) bound specs (here ++ ".not_div")
        checkSkeletonNodeDetailedSorted exact (ctx.withExact p 1) bound specs (here ++ ".exact")
        checkSkeletonNodeDetailedSorted higher (ctx.withHigher p 1) bound specs (here ++ ".higher")
    else
      Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
  | .splitMinPrime pMax noMore children tail =>
    let here := s!"{path} -> splitMinPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid splitMinPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkSkeletonNodeDetailedSorted noMore (ctx.withFixedSuffix 1) bound specs (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound specs m pMax here
      checkSkeletonNodeDetailedSorted tail (ctx.withMinPrime (pMax + 1)) bound specs (here ++ ".tail")
  | .branchNextPrime pMax noMore children tail =>
    let here := s!"{path} -> branchNextPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid branchNextPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkSkeletonNodeDetailedSorted noMore (ctx.withFixedSuffix 1) bound specs (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound specs m pMax here
      checkSkeletonNodeDetailedSorted tail (ctx.withMinPrime (pMax + 1)) bound specs (here ++ ".tail")
  | .splitBipartition zMax children =>
    let here := s!"{path} -> splitBipartition(N_L={ctx.prefixProd})"
    if ctx.prefixProd == 0 then
      Except.error s!"{here}: prefix product N_L is zero"
    else if !((zMax + 1) * (zMax + 1) > bound / ctx.prefixProd) then
      Except.error s!"{here}: z_max={zMax} too small for bound={bound} and N_L={ctx.prefixProd}"
    else
      match firstMissingAdmissible (children.map Prod.fst) ctx zMax with
      | some missingZ =>
        Except.error s!"{here}: missing required suffix child branch for z={missingZ}"
      | none =>
        checkChildrenDetailed children ctx bound specs here
where
  checkMinPrimeChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → Nat → String →
        Except String Unit
    | [], _, _, _, _, _, _ => Except.ok ()
    | (p, child) :: rest, ctx, bound, specs, m, pMax, here =>
      if !(isPrimeBool p && p % 2 == 1 && m <= p && p <= pMax && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
        Except.error s!"{here}[p={p}]: invalid min-prime child parameter"
      else do
        checkSkeletonNodeDetailedSorted child (ctx.withMinPrimeChoice p) bound specs s!"{here}[p={p}]"
        checkMinPrimeChildrenDetailed rest ctx bound specs m pMax here
  checkChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → String → Except String Unit
    | [], _, _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, specs, here => do
      checkSkeletonNodeDetailedSorted child (ctx.withFixedSuffix z) bound specs s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound specs here

/-- Diagnostic skeleton checker returning the exact failing node path on rejection. -/
def checkSkeletonNodeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) (path : String) : Except String Unit :=
  checkSkeletonNodeDetailedSorted tree ctx bound (sortShardSpecs specs) path

/-- Top-level diagnostic skeleton checker. -/
def checkSkeletonDetailed (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) : Except String Unit :=
  checkSkeletonNodeDetailed root BranchCtx.root bound specs "root"

/-- Diagnostic single-shard checker (supports both `level = 0` leaf shards and
    `level > 0` adaptive sub-skeleton shards over a pre-sorted `Array ShardSpec`). -/
def checkShardTreeWithSpecsDetailedSorted (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) (path : String) : Except String Unit :=
  match tree with
  | .leaf reason => checkLeafDetailed reason ctx bound path
  | .shardRef shardId =>
    if level == 0 then
      Except.error s!"{path}: shard_ref '{shardId}' is not permitted in a level-0 leaf shard"
    else
      match findShardSpecSorted specs shardId with
      | none =>
        Except.error s!"{path}: shard_ref '{shardId}' not found in bundle manifest"
      | some spec =>
        if spec.expectedCtx != ctx then
          Except.error s!"{path}: shard_ref '{shardId}' expected_ctx mismatch"
        else if !(spec.level < level) then
          Except.error s!"{path}: shard_ref '{shardId}' has level {spec.level} >= parent level {level}"
        else
          Except.ok ()
  | .splitPrimePower p e notDiv exact higher pCert =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeWithWitness p pCert && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters or primality witness"
    else if ctx.hasHigherDiv p (2 * e) then do
      checkShardTreeWithSpecsDetailedSorted exact (ctx.withExact p e) bound specs level (here ++ ".exact")
      checkShardTreeWithSpecsDetailedSorted higher (ctx.withHigher p e) bound specs level (here ++ ".higher")
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkShardTreeWithSpecsDetailedSorted notDiv (ctx.withExcluded p) bound specs level (here ++ ".not_div")
        checkShardTreeWithSpecsDetailedSorted exact (ctx.withExact p 1) bound specs level (here ++ ".exact")
        checkShardTreeWithSpecsDetailedSorted higher (ctx.withHigher p 1) bound specs level (here ++ ".higher")
    else
      Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
  | .splitMinPrime pMax noMore children tail =>
    let here := s!"{path} -> splitMinPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid splitMinPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkShardTreeWithSpecsDetailedSorted noMore (ctx.withFixedSuffix 1) bound specs level (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound specs level m pMax here
      checkShardTreeWithSpecsDetailedSorted tail (ctx.withMinPrime (pMax + 1)) bound specs level (here ++ ".tail")
  | .branchNextPrime pMax noMore children tail =>
    let here := s!"{path} -> branchNextPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid branchNextPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkShardTreeWithSpecsDetailedSorted noMore (ctx.withFixedSuffix 1) bound specs level (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound specs level m pMax here
      checkShardTreeWithSpecsDetailedSorted tail (ctx.withMinPrime (pMax + 1)) bound specs level (here ++ ".tail")
  | .splitBipartition zMax children =>
    let here := s!"{path} -> splitBipartition(N_L={ctx.prefixProd})"
    if ctx.prefixProd == 0 then
      Except.error s!"{here}: prefix product N_L is zero"
    else if !((zMax + 1) * (zMax + 1) > bound / ctx.prefixProd) then
      Except.error s!"{here}: z_max={zMax} too small for bound={bound} and N_L={ctx.prefixProd}"
    else
      match firstMissingAdmissible (children.map Prod.fst) ctx zMax with
      | some missingZ =>
        Except.error s!"{here}: missing required suffix child branch for z={missingZ}"
      | none =>
        checkChildrenDetailed children ctx bound specs level here
where
  checkMinPrimeChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → Nat → Nat → String →
        Except String Unit
    | [], _, _, _, _, _, _, _ => Except.ok ()
    | (p, child) :: rest, ctx, bound, specs, level, m, pMax, here =>
      if !(isPrimeBool p && p % 2 == 1 && m <= p && p <= pMax && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
        Except.error s!"{here}[p={p}]: invalid min-prime child parameter"
      else do
        checkShardTreeWithSpecsDetailedSorted child (ctx.withMinPrimeChoice p) bound specs level s!"{here}[p={p}]"
        checkMinPrimeChildrenDetailed rest ctx bound specs level m pMax here
  checkChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → String → Except String Unit
    | [], _, _, _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, specs, level, here => do
      checkShardTreeWithSpecsDetailedSorted child (ctx.withFixedSuffix z) bound specs level s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound specs level here

/-- Diagnostic single-shard checker. -/
def checkShardTreeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (shardId : String) : Except String Unit :=
  checkNodeDetailed tree ctx bound s!"shard({shardId})"

end UALBF.Certificate
