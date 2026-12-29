/**
 * Single source of truth for results narrative groups and the curated helper
 * module allowlist enforced by the CI module-coverage gate.
 *
 * Intentionally contains zero imports so Node 22 native erasable TypeScript
 * scripts (`results-narrative.mjs`, `export-results-latex.mjs`,
 * `test-results-narrative.mjs`) and Astro/Vite share the exact same registry.
 */

export interface ResultGroupRegistration {
  readonly file: string;
  readonly exportName: string;
  readonly kind: 'unconditional' | 'conjectural';
}

export const RESULT_GROUP_REGISTRY: readonly ResultGroupRegistration[] = [
  { file: 'groups/structuralReductions.ts', exportName: 'structuralReductionsGroup', kind: 'unconditional' },
  { file: 'groups/analyticalLowerBounds.ts', exportName: 'analyticalLowerBoundsGroup', kind: 'unconditional' },
  {
    file: 'groups/primeFactorSmoothnessBounds.ts',
    exportName: 'primeFactorSmoothnessBoundsGroup',
    kind: 'unconditional',
  },
  { file: 'groups/coprimePartitionBounds.ts', exportName: 'coprimePartitionBoundsGroup', kind: 'unconditional' },
  { file: 'groups/multiplicityDivisorBounds.ts', exportName: 'multiplicityDivisorBoundsGroup', kind: 'unconditional' },
  { file: 'groups/effectiveOmegaUpperBounds.ts', exportName: 'effectiveOmegaUpperBoundsGroup', kind: 'unconditional' },
  {
    file: 'groups/ellipticClosureAndBottlenecks.ts',
    exportName: 'ellipticClosureAndBottlenecksGroup',
    kind: 'unconditional',
  },
  {
    file: 'groups/diophantineCyclotomicBridges.ts',
    exportName: 'diophantineCyclotomicBridgesGroup',
    kind: 'unconditional',
  },
  {
    file: 'groups/spoofFactorizationBarriers.ts',
    exportName: 'spoofFactorizationBarriersGroup',
    kind: 'unconditional',
  },
  { file: 'groups/pureKernelCertificates.ts', exportName: 'pureKernelCertificatesGroup', kind: 'unconditional' },
  { file: 'groups/conjecturalResults.ts', exportName: 'conjecturalResultsGroup', kind: 'conjectural' },
];

/**
 * Curated allowlist of top-level non-shard `Quasiperfect/*.lean` modules that
 * do not require direct theorem citations on `/results/`, with an explicit
 * rationale for every excluded module.
 */
export const NARRATIVE_HELPER_MODULE_ALLOWLIST: Readonly<Record<string, string>> = {
  'Quasiperfect/ABCBridge.lean':
    'Thin root aggregator re-exporting Quasiperfect/ABCBridge/{Core,CattaneoPrimorial,Composition,KFullAndCore}.lean.',
  'Quasiperfect/Basic.lean': 'Core IsQuasiperfect and sigma definitions (no standalone headline theorems).',
  'Quasiperfect/Constants.lean': 'Manifest parameter constants exported to manifest.json (no standalone theorems).',
  'Quasiperfect/Fixed64.lean': 'Internal 64-bit fixed-point arithmetic helper used by reflective verifiers.',
  'Quasiperfect/CofactorIdentity.lean':
    'Internal p-adic cofactor identity lemmas powering UpperBoundByOmega and EllipticClosure.',
  'Quasiperfect/BaselineLowerBound.lean':
    'Shared odd-square prime-chain lower-bound helper lemmas feeding AnalyticalLowerBound and CoprimePartitionOmega.',
  'Quasiperfect/ComponentBounds.lean':
    'Internal component-count helper bounds feeding PrasadSunitha and AnalyticalLowerBound.',
  'Quasiperfect/HagisCohen.lean':
    'Shared Hagis-Cohen verifier framework represented via companion certificate modules (Coprime3Omega10Cert, Coprime15Omega16Cert, Coprime21Omega12Cert, Coprime105Omega28Cert, Coprime1155Omega42Cert).',
  'Quasiperfect/HagisCohenCert.lean':
    'Legacy 7-factor Hagis-Cohen certificate represented via PrasadSunitha.qpn_hagis1982_omega_bound.',
  'Quasiperfect/Coprime3Omega8Cert.lean':
    'Intermediate coprime-to-3 (omega >= 8) stepping-stone certificate superseded by Coprime3Omega10Cert.',
  'Quasiperfect/Coprime3Omega9Cert.lean':
    'Intermediate coprime-to-3 (omega >= 9) stepping-stone certificate superseded by Coprime3Omega10Cert.',
  'Quasiperfect/Coprime3Omega10CertAssembly.lean':
    'Internal shard-assembly helper combining Coprime3Omega10CertShard0..11 for Coprime3Omega10Cert.',
  'Quasiperfect/LargestPrimeFactor.lean':
    'Shared largest-prime-factor definitions represented via companion QuasiperfectCerts theorems (largestPrimeFactor_ge_103, secondLargestPrimeFactor_ge_71, thirdLargestPrimeFactor_ge_41, fourthLargestPrimeFactor_ge_29).',
  'Quasiperfect/SmoothnessBound.lean':
    'Shared sigma(N) smoothness definitions represented via companion QuasiperfectCerts theorem qpn_sigma_largest_prime_factor_ge_331.',
  'Quasiperfect/SmoothnessBHVLjunggren331Buckets.lean':
    'Internal B = 331 Ljunggren non-square Rankin bucket bounds feeding SmoothnessBHVLjunggren331.',
  'Quasiperfect/SmoothnessBHVLjunggren331Reduction.lean':
    'Internal B = 331 prime-minFac reduction helper feeding SmoothnessBHVLjunggren331.',
  'Quasiperfect/LagrangianMultiplicity.lean':
    'Internal exact-rational Lagrangian multiplicity framework feeding MultiplicityBounds.',
  'Quasiperfect/MultiplicityBoundsLifted.lean':
    'Companion lifted multiplicity helper lemmas feeding MultiplicityBounds.',
  'Quasiperfect/SieveSoundness.lean':
    'Internal modular raycast sieve soundness helpers supporting the search engine and TouchardBridge.',
  'Quasiperfect/SmallestPrimeBound.lean':
    'Internal smallest-prime and forced-prefix helper bounds supporting PrasadSunitha and Div3Omega8.',
  'Quasiperfect/Valuation.lean':
    'Internal Cattaneo prime-power valuation lower-bound helpers feeding MultiplicityBounds, AnalyticalLowerBound, Coprime105Omega28Cert, and Coprime1155Omega42Cert.',
  'Quasiperfect/ValuationConservation.lean':
    'Internal q-adic valuation conservation helpers supporting modular obstructions and certificate pruning.',
  'Quasiperfect/ValuationObstruction.lean':
    'Internal prime-power modular survival helpers bridging Valuation to TouchardBridge and PeriodicValuation.',
  'Quasiperfect/ValuationOrderCert.lean':
    'Internal 70-prime certified valuation floor table feeding Coprime105Omega28Cert, Coprime1155Omega42Cert, and AnalyticalLowerBound.',
};
