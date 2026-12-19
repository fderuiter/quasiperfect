import {
  computeSigmaPrimePower,
  factorizeExact,
  formatRationalDecimal,
  makeRational,
  multiplyRational,
  type PrimeFactor,
  type Rational,
} from './bigintMath';

export type VerificationBadge = 'proven' | 'unverified' | 'conjectural' | 'active' | 'handoff';

export interface PrimePowerSpec {
  prime: bigint;
  exp: number;
}

export type EulerCeilingTarget = 'euler_coprime_3' | 'euler_div_3';
export type ThresholdTarget = 'overflow' | EulerCeilingTarget;
export type ComparisonOperator = '<' | '=' | '>';

export interface ThresholdExpectation {
  target: ThresholdTarget;
  operator: ComparisonOperator;
}

export interface PrimePowerEvaluation {
  prime: bigint;
  exp: number;
  value: bigint;
  sigma: bigint;
  sigmaFactors: PrimeFactor[];
  admissibleMod8: boolean;
}

export interface EvaluatedPrefix {
  primePowers: PrimePowerEvaluation[];
  nL: bigint;
  sigmaNL: bigint;
  abundancy: Rational;
  factorizationLabel: string;
  allAdmissibleMod8: boolean;
}

interface DfsNodeBase {
  id: string;
  parent?: string;
  x: number;
  y: number;
  title: string;
  subtitle: string;
  badge: VerificationBadge;
  badgeLabel: string;
  nL: string;
  omegaRule: string;
  rule: string;
  theoremOrStatus: string;
  explanation: string;
  expandable?: boolean;
}

export interface ConcreteDfsNode extends DfsNodeBase {
  kind: 'concrete';
  primePowers: readonly PrimePowerSpec[];
  evaluation: EvaluatedPrefix;
  abundancy: Rational;
  eulerTarget: EulerCeilingTarget;
  expectedComparisons: readonly ThresholdExpectation[];
}

export interface SchematicDfsNode extends DfsNodeBase {
  kind: 'schematic';
  illustrativeLabel: string;
  illustrativeComparison: string;
}

export type DfsTreeNode = ConcreteDfsNode | SchematicDfsNode;

export interface DfsTreeParams {
  prefixStopThreshold: number;
  eulerCeilingNum: number;
  eulerCeilingDen: number;
  eulerCeilingDiv3Num: number;
  eulerCeilingDiv3Den: number;
  overflowNum: number;
  overflowDen: number;
  prasadSunithaBound: number;
  div5Coprime3Bound: number;
  hagis1982Bound: number;
  conjecturalCeilingLog10: number;
  conjecturalActive: boolean;
  bipartitionTheorem: string;
}

export function formatPrimePowerFactorization(primePowers: readonly PrimePowerSpec[]): string {
  if (primePowers.length === 0) return '1';
  return primePowers.map(({ prime, exp }) => `${prime.toString()}^${exp}`).join(' * ');
}

export function evaluatePrimePowerPrefix(primePowers: readonly PrimePowerSpec[]): EvaluatedPrefix {
  let nL = 1n;
  let sigmaNL = 1n;
  let abundancy = makeRational(1n, 1n);
  const evaluatedPowers: PrimePowerEvaluation[] = [];

  for (const { prime, exp } of primePowers) {
    const value = prime ** BigInt(exp);
    const sigma = computeSigmaPrimePower(prime, exp);
    const sigmaFactors = factorizeExact(sigma);
    const admissibleMod8 = sigmaFactors.every((factor) => factor.validMod8);

    nL *= value;
    sigmaNL *= sigma;
    abundancy = multiplyRational(abundancy, makeRational(sigma, value));

    evaluatedPowers.push({
      prime,
      exp,
      value,
      sigma,
      sigmaFactors,
      admissibleMod8,
    });
  }

  return {
    primePowers: evaluatedPowers,
    nL,
    sigmaNL,
    abundancy,
    factorizationLabel: formatPrimePowerFactorization(primePowers),
    allAdmissibleMod8: evaluatedPowers.every((item) => item.admissibleMod8),
  };
}

function formatRatio(r: Rational): string {
  return `${r.num.toString()}/${r.den.toString()}`;
}

export function buildDfsTreeNodes({
  prefixStopThreshold,
  eulerCeilingNum,
  eulerCeilingDen,
  eulerCeilingDiv3Num,
  eulerCeilingDiv3Den,
  overflowNum,
  overflowDen,
  prasadSunithaBound,
  div5Coprime3Bound,
  hagis1982Bound,
  conjecturalCeilingLog10,
  conjecturalActive,
  bipartitionTheorem,
}: DfsTreeParams): DfsTreeNode[] {
  const eulerCeiling = makeRational(BigInt(eulerCeilingNum), BigInt(eulerCeilingDen));
  const eulerCeilingDiv3 = makeRational(BigInt(eulerCeilingDiv3Num), BigInt(eulerCeilingDiv3Den));
  const overflowThreshold = makeRational(BigInt(overflowNum), BigInt(overflowDen));
  const eulerDecimal = formatRationalDecimal(eulerCeiling, 4);
  const eulerDiv3Decimal = formatRationalDecimal(eulerCeilingDiv3, 4);
  const overflowDecimal = formatRationalDecimal(overflowThreshold, 6);

  const rootPowers: readonly PrimePowerSpec[] = [];
  const rootEval = evaluatePrimePowerPrefix(rootPowers);

  const branch34Powers: readonly PrimePowerSpec[] = [{ prime: 3n, exp: 4 }];
  const branch34Eval = evaluatePrimePowerPrefix(branch34Powers);
  const branch34Ratio = formatRatio(branch34Eval.abundancy);

  const branchCoprime15Powers: readonly PrimePowerSpec[] = [{ prime: 7n, exp: 2 }];
  const branchCoprime15Eval = evaluatePrimePowerPrefix(branchCoprime15Powers);
  const branchCoprime15Ratio = formatRatio(branchCoprime15Eval.abundancy);

  const overflowPowers: readonly PrimePowerSpec[] = [
    { prime: 3n, exp: 4 },
    { prime: 5n, exp: 6 },
    { prime: 7n, exp: 2 },
  ];
  const overflowEval = evaluatePrimePowerPrefix(overflowPowers);
  const overflowRatio = formatRatio(overflowEval.abundancy);
  const overflowNodeDecimal = formatRationalDecimal(overflowEval.abundancy, 6);

  return [
    {
      kind: 'concrete',
      id: 'root',
      x: 410,
      y: 44,
      title: 'Root: N_L = 1',
      subtitle: `omega(N) >= ${hagis1982Bound} (all QPN)`,
      badge: 'active',
      badgeLabel: '● ACTIVE',
      nL: rootEval.factorizationLabel,
      primePowers: rootPowers,
      evaluation: rootEval,
      abundancy: rootEval.abundancy,
      eulerTarget: 'euler_div_3',
      expectedComparisons: [
        { target: 'overflow', operator: '<' },
        { target: 'euler_div_3', operator: '<' },
      ],
      omegaRule: `Unconditional: omega(N) >= ${hagis1982Bound} (Hagis & Cohen, 1982)`,
      rule: 'Odd-square prefix root; expands coprime admissible prime powers p^(2e)',
      theoremOrStatus: 'UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound',
      explanation: `Phase 2 DFS begins at N_L = 1 with the unconditional Hagis-Cohen lower bound omega(N) >= ${hagis1982Bound} (manifest key hagis1982) and unconditional Euler ceiling ${eulerCeilingDiv3Num}/${eulerCeilingDiv3Den} (${eulerDiv3Decimal}). Branching splits on whether 3 or 5 divides N.`,
      expandable: true,
    },
    {
      kind: 'concrete',
      id: 'branch_3_4',
      parent: 'root',
      x: 205,
      y: 142,
      title: `${branch34Eval.factorizationLabel} = ${branch34Eval.nL.toString()} (3 | N)`,
      subtitle: `sigma(${branch34Eval.nL.toString()})/${branch34Eval.nL.toString()} = ${branch34Ratio}`,
      badge: 'active',
      badgeLabel: '● ACTIVE',
      nL: `${branch34Eval.nL.toString()} (${branch34Eval.factorizationLabel})`,
      primePowers: branch34Powers,
      evaluation: branch34Eval,
      abundancy: branch34Eval.abundancy,
      eulerTarget: 'euler_div_3',
      expectedComparisons: [
        { target: 'overflow', operator: '<' },
        { target: 'euler_div_3', operator: '<' },
      ],
      omegaRule: `3 | N branch: omega(N) >= ${hagis1982Bound} (baseline_component_bound_qpn)`,
      rule: `Admissible: 121 = 11^2 (11 ≡ 3 mod 8); Euler ceiling ${eulerCeilingDiv3Num}/${eulerCeilingDiv3Den}`,
      theoremOrStatus: 'UALBF.QPN.ComponentBounds.baseline_component_bound_qpn',
      explanation: `3^2 = 9 is already pruned in Phase 1 (sigma(9) = 13 ≡ 5 mod 8), so the smallest 3-divisible prefix is ${branch34Eval.factorizationLabel} = ${branch34Eval.nL.toString()} with exact rational abundancy ${branch34Ratio}, compared against euler_ceiling.div_3 (${eulerCeilingDiv3Num}/${eulerCeilingDiv3Den} = ${eulerDiv3Decimal}).`,
      expandable: true,
    },
    {
      kind: 'concrete',
      id: 'branch_coprime_15',
      parent: 'root',
      x: 615,
      y: 142,
      title: `gcd(N, 15) = 1: ${branchCoprime15Eval.factorizationLabel}`,
      subtitle: `omega(N) >= ${prasadSunithaBound} · ${branchCoprime15Ratio}`,
      badge: 'active',
      badgeLabel: '● ACTIVE',
      nL: `${branchCoprime15Eval.nL.toString()} (${branchCoprime15Eval.factorizationLabel})`,
      primePowers: branchCoprime15Powers,
      evaluation: branchCoprime15Eval,
      abundancy: branchCoprime15Eval.abundancy,
      eulerTarget: 'euler_coprime_3',
      expectedComparisons: [
        { target: 'overflow', operator: '<' },
        { target: 'euler_coprime_3', operator: '<' },
      ],
      omegaRule: `gcd(N, 15) = 1: omega(N) >= ${prasadSunithaBound} (Prasad & Sunitha, 2017); div_5_coprime_3 >= ${div5Coprime3Bound}`,
      rule: `Prasad-Sunitha omega(N) >= ${prasadSunithaBound} & Euler ceiling ${eulerCeilingNum}/${eulerCeilingDen}`,
      theoremOrStatus: 'UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound',
      explanation: `When gcd(N, 15) = 1, Lean proves omega(N) >= ${prasadSunithaBound} and head-tail totient bound N/phi(N) < ${eulerCeilingNum}/${eulerCeilingDen} (${eulerDecimal}). Note: sigma(7^2) = 57 = 3 * 19 (19 ≡ 3 mod 8).`,
      expandable: true,
    },
    {
      kind: 'concrete',
      id: 'overflow_kill',
      parent: 'branch_3_4',
      x: 92,
      y: 256,
      title: 'Overflow Kill',
      subtitle: `> ${overflowNum}/${overflowDen}`,
      badge: 'proven',
      badgeLabel: '✓ PROVEN PRUNE',
      nL: overflowEval.factorizationLabel,
      primePowers: overflowPowers,
      evaluation: overflowEval,
      abundancy: overflowEval.abundancy,
      eulerTarget: 'euler_div_3',
      expectedComparisons: [
        { target: 'overflow', operator: '>' },
        { target: 'euler_div_3', operator: '>' },
      ],
      omegaRule: `Exceeds exact overflow_threshold ${overflowNum}/${overflowDen}`,
      rule: `Exact BigInt abundancy > ${overflowDecimal} (monotonicity kill)`,
      theoremOrStatus: 'UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound',
      explanation: `Adding coprime factors strictly increases sigma(N)/N. For the Phase-1 admissible prefix ${overflowEval.factorizationLabel}, exact rational comparison proves ${overflowRatio} (≈ ${overflowNodeDecimal}) > ${overflowNum}/${overflowDen} (${overflowDecimal}), so no suffix can satisfy sigma(N) = 2N + 1.`,
    },
    {
      kind: 'schematic',
      id: 'unverified_heuristic',
      parent: 'branch_3_4',
      x: 278,
      y: 256,
      title: 'Unsound / Removed Rule',
      subtitle: 'Rejected by checkCert',
      badge: 'unverified',
      badgeLabel: '⚠ UNVERIFIED',
      nL: 'Rejected heuristic branch (schematic)',
      illustrativeLabel: 'Schematic / Illustrative',
      illustrativeComparison: 'Schematic branch — no concrete prefix abundancy evaluated',
      omegaRule: 'No Lean proof for unverified or removed heuristic elimination',
      rule: 'Unverified or removed heuristic (rejected unconditionally by checkCert)',
      theoremOrStatus: 'UNVERIFIED (TCB.md §0, Schema.lean LeafReason.unsound)',
      explanation:
        'Unverified or removed legacy heuristics (such as the removed CDG forced-cascade rule or Rule B pruning) lack proof-tree soundness and are unconditionally rejected via LeafReason.unsound by checkCert.',
    },
    {
      kind: 'schematic',
      id: 'starvation_prune',
      parent: 'branch_coprime_15',
      x: 472,
      y: 256,
      title: 'Starvation + Euler',
      subtitle: `Ceiling ${eulerCeilingNum}/${eulerCeilingDen}`,
      badge: 'proven',
      badgeLabel: '✓ PROVEN PRUNE',
      nL: 'Sparse coprime-15 prefix (schematic)',
      illustrativeLabel: 'Schematic / Illustrative',
      illustrativeComparison: `Schematic — prefix * Fixed64 suffix upper bound < 2 under Euler ceiling ${eulerCeilingNum}/${eulerCeilingDen} (${eulerDecimal})`,
      omegaRule: `Cannot reach abundancy 2 under Fixed64 tail & Euler ceiling ${eulerCeilingNum}/${eulerCeilingDen}`,
      rule: 'Abundancy starvation + Prasad-Sunitha component lower bound',
      theoremOrStatus: 'UALBF.QPN.AbundancyBound.abundancy_starvation',
      explanation: `Exact rational comparison against the conservative Fixed64 static suffix upper bound proves prefix * tail < 2, eliminating the subtree soundly. (ABC conjectural ceiling 10^${conjecturalCeilingLog10} is active=${String(conjecturalActive)} and excluded.)`,
    },
    {
      kind: 'schematic',
      id: 'phase4_handoff',
      parent: 'branch_coprime_15',
      x: 688,
      y: 256,
      title: 'Phase 4 Handoff',
      subtitle: `N_L >= ${prefixStopThreshold.toExponential(0)}`,
      badge: 'handoff',
      badgeLabel: '→ PHASE 4',
      nL: `>= ${prefixStopThreshold.toLocaleString()} (schematic)`,
      illustrativeLabel: 'Schematic / Illustrative',
      illustrativeComparison: `Schematic — surviving prefix N_L >= ${prefixStopThreshold.toLocaleString()} handed to Phase 4 ray-casting`,
      omegaRule: `Survives omega(N) >= ${prasadSunithaBound} & abundancy window`,
      rule: 'Hands surviving coprime prefix N_L to Phase 4 exact ray-casting',
      theoremOrStatus: bipartitionTheorem,
      explanation: `Once N_L crosses prefix_stop_threshold (${prefixStopThreshold.toLocaleString()}), Phase 2 stops expanding and emits N_L to Phase 4 ray-casting. Note: prototype coverage is incomplete and does not establish a lower bound on N.`,
    },
  ];
}
