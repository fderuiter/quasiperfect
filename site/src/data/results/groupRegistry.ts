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
 * Curated allowlist of coverage-required `Quasiperfect/*.lean` (`top_level_module`)
 * and `QuasiperfectCerts/*.lean` (`certificate_module`) modules that do not require
 * direct theorem citations on `/results/`, with an explicit rationale for every
 * excluded module.
 */
export const NARRATIVE_HELPER_MODULE_ALLOWLIST: Readonly<Record<string, string>> = {
  'Quasiperfect/ABCBridge.lean':
    'Thin root aggregator re-exporting Quasiperfect/ABCBridge/{Core,CattaneoPrimorial,Composition,KFullAndCore}.lean.',
  'Quasiperfect/AbundancyBound.lean':
    'Thin root facade re-exporting Quasiperfect/AbundancyBound/{Core,HeadProducts,CorrectionBounds,TotientWindows,SubPartitionDiv33,SubPartitionCoprime,StarvationCore,Fixed64Ceiling,StarvationPruning,HeadMod9,HeadMod9Bounds}.lean (theorems cited directly on /results/).',
  'Quasiperfect/AnalyticalLowerBound.lean':
    'Shared analytical odd-square lower-bound lemmas represented via companion QuasiperfectCerts/AnalyticalLowerBoundCert.lean theorems.',
  'Quasiperfect/Basic.lean': 'Core IsQuasiperfect and sigma definitions (no standalone headline theorems).',
  'Quasiperfect/Constants.lean': 'Manifest parameter constants exported to manifest.json (no standalone theorems).',
  'Quasiperfect/Fixed64.lean': 'Internal 64-bit fixed-point arithmetic helper used by reflective verifiers.',
  'Quasiperfect/CofactorIdentity.lean':
    'Internal p-adic cofactor identity lemmas powering UpperBoundByOmega and EllipticClosure.',
  'Quasiperfect/BaselineLowerBound.lean':
    'Shared odd-square prime-chain lower-bound helper lemmas feeding AnalyticalLowerBound and CoprimePartitionOmega.',
  'Quasiperfect/ComponentBounds.lean':
    'Internal component-count helper bounds feeding PrasadSunitha and AnalyticalLowerBound.',
  'Quasiperfect/EllipticClosure.lean':
    'Thin root facade re-exporting Quasiperfect/EllipticClosure/{OnePrime,TwoPrime,SubAndSuperCritical}.lean (theorems cited directly on /results/).',
  'Quasiperfect/HagisCohen.lean':
    'Shared Hagis-Cohen verifier framework represented via companion QuasiperfectCerts certificate modules (Coprime3Omega10Cert, Coprime15Omega16Cert, Coprime21Omega12Cert, Coprime105Omega28Cert, Coprime1155Omega42Cert).',
  'Quasiperfect/LargestPrimeFactor.lean':
    'Shared largest-prime-factor definitions represented via companion QuasiperfectCerts theorems (largestPrimeFactor_ge_107, secondLargestPrimeFactor_ge_71, thirdLargestPrimeFactor_ge_41, fourthLargestPrimeFactor_ge_29).',
  'Quasiperfect/SmoothnessBound.lean':
    'Shared sigma(N) smoothness definitions represented via companion QuasiperfectCerts theorem qpn_sigma_largest_prime_factor_ge_367.',
  'Quasiperfect/SmoothnessBHVLjunggren331Buckets.lean':
    'Internal B = 331 Ljunggren non-square Rankin bucket bounds feeding SmoothnessBHVLjunggren331.',
  'Quasiperfect/SmoothnessBHVLjunggren331Reduction.lean':
    'Internal B = 331 prime-minFac reduction helper feeding SmoothnessBHVLjunggren331.',
  'Quasiperfect/SmoothnessBHVLjunggren331.lean':
    'Superseded stepping-stone B = 331 BHV + Ljunggren theorem strictly strengthened by cited SmoothnessBHVLjunggren367.',
  'Quasiperfect/SmoothnessBHVLjunggren367Buckets.lean':
    'Internal B = 367 Ljunggren + chi_8 non-square Rankin bucket bounds feeding SmoothnessBHVLjunggren367.',
  'Quasiperfect/SmoothnessBHVLjunggren367Chi8.lean':
    'Internal B = 367 chi_8 character filter and exact v_3 = 4, v_17 = 2 exception valuation helpers feeding SmoothnessBHVLjunggren367.',
  'Quasiperfect/SmoothnessBHVLjunggren367Reduction.lean':
    'Internal B = 367 prime-minFac reduction helper feeding SmoothnessBHVLjunggren367.',
  'Quasiperfect/LagrangianMultiplicity.lean':
    'Internal exact-rational Lagrangian multiplicity framework feeding MultiplicityBounds.',
  'Quasiperfect/MultiplicityBounds.lean':
    'Shared multiplicity and divisor lower-bound lemmas represented via companion QuasiperfectCerts/MultiplicityBoundsCert.lean theorems.',
  'Quasiperfect/MultiplicityBoundsLifted.lean':
    'Companion lifted multiplicity helper lemmas feeding MultiplicityBounds.',
  'Quasiperfect/PrasadSunitha.lean':
    'Shared Prasad-Sunitha omega-bound framework represented via companion QuasiperfectCerts/PrasadSunithaCert.lean theorems.',
  'Quasiperfect/SieveSoundness.lean':
    'Internal modular raycast sieve soundness helpers supporting the search engine and TouchardBridge.',
  'Quasiperfect/SigmaDiophantine.lean':
    'Thin root facade re-exporting Quasiperfect/SigmaDiophantine/{NonPower,PrimePower}.lean (theorems cited directly on /results/).',
  'Quasiperfect/SmallestPrimeBound.lean':
    'Internal smallest-prime and forced-prefix helper bounds represented via companion QuasiperfectCerts/SmallestPrimeBoundCert.lean theorems.',
  'Quasiperfect/Valuation.lean':
    'Internal Cattaneo prime-power valuation lower-bound helpers feeding MultiplicityBounds, AnalyticalLowerBound, Coprime105Omega28Cert, and Coprime1155Omega42Cert.',
  'Quasiperfect/ValuationConservation.lean':
    'Internal q-adic valuation conservation helpers supporting modular obstructions and certificate pruning.',
  'Quasiperfect/ValuationObstruction.lean':
    'Internal prime-power modular survival helpers bridging Valuation to TouchardBridge and PeriodicValuation.',
  'QuasiperfectCerts/Coprime3Omega8Cert.lean':
    'Superseded stepping-stone certificate (coprime-to-3 omega >= 8) strictly strengthened by cited QuasiperfectCerts/Coprime3Omega10Cert.lean.',
  'QuasiperfectCerts/Coprime3Omega9Cert.lean':
    'Superseded stepping-stone certificate (coprime-to-3 omega >= 9) strictly strengthened by cited QuasiperfectCerts/Coprime3Omega10Cert.lean.',
  'QuasiperfectCerts/Div15ConfigBCert.lean':
    'Internal 15 | N Config B sub-certificate feeding QuasiperfectCerts/Div15Omega20Cert.lean and cited MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div15ConfigCCert.lean':
    'Internal 15 | N Config C sub-certificate feeding QuasiperfectCerts/Div15Omega20Cert.lean and cited MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div15ConfigDECert.lean':
    'Internal 15 | N Configs D and E sub-certificate feeding QuasiperfectCerts/Div15Omega20Cert.lean and cited MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div15ConfigFCert.lean':
    'Internal 15 | N Config F sub-certificate feeding QuasiperfectCerts/Div15Omega20Cert.lean and cited MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div15Omega20Cert.lean':
    'Internal 15 | N, Omega(N) = 20 refutation sub-certificate re-exported through cited QuasiperfectCerts/MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div15Omega22Cert.lean':
    'Internal 15 | N, 8-prime Omega(N) = 22 refutation sub-certificate feeding cited QuasiperfectCerts/MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div3Omega22Cert.lean':
    'Internal 3 | N, 5 not dividing N, Omega(N) = 22 refutation sub-certificate feeding cited QuasiperfectCerts/MultiplicityBoundsCert.lean.',
  'QuasiperfectCerts/Div3Omega8CompressedPilot.lean':
    'End-to-end pure-kernel pilot certificate demonstrating FarkasLP discharging-cut and LRAT compression leaves inside Div3Omega8.',
  'QuasiperfectCerts/EllipticTailBranchPilot.lean':
    'End-to-end pure-kernel pilot certificate demonstrating sharded one-prime and two-prime EllipticTail branch closures with non-empty higherDivs.',
  'QuasiperfectCerts/FourthLargest23Cert.lean':
    'Superseded stepping-stone certificate (P_4(N) >= 23) strictly strengthened by QuasiperfectCerts/FourthLargest29Cert.lean and cited LargestPrimeFactorCert.lean.',
  'QuasiperfectCerts/FourthLargest29Cert.lean':
    'Low-level sharded P_4(N) >= 29 certificate wrapped and re-exported by cited QuasiperfectCerts/LargestPrimeFactorCert.lean.',
  'QuasiperfectCerts/HagisCohenCert.lean':
    'Internal 3-divisible 7-factor assembly module feeding cited QuasiperfectCerts/PrasadSunithaCert.lean.',
  'QuasiperfectCerts/SigmaSmoothness281Cert.lean':
    'Superseded stepping-stone certificate (P^+(sigma(N)) >= 281) strictly strengthened by cited QuasiperfectCerts/SigmaSmoothness367Cert.lean.',
  'QuasiperfectCerts/SigmaSmoothness331Cert.lean':
    'Superseded stepping-stone certificate (P^+(sigma(N)) >= 331) strictly strengthened by cited QuasiperfectCerts/SigmaSmoothness367Cert.lean.',
  'QuasiperfectCerts/SigmaSmoothnessBHVCert.lean':
    'Zero-Mathlib BHV filter sub-certificate feeding cited QuasiperfectCerts/SigmaSmoothness367Cert.lean.',
  'QuasiperfectCerts/ThirdLargest29Cert.lean':
    'Superseded stepping-stone certificate (P_3(N) >= 29) strictly strengthened by QuasiperfectCerts/ThirdLargest41Cert.lean and cited LargestPrimeFactorCert.lean.',
  'QuasiperfectCerts/ThirdLargest31Cert.lean':
    'Superseded stepping-stone certificate (P_3(N) >= 31) strictly strengthened by QuasiperfectCerts/ThirdLargest41Cert.lean and cited LargestPrimeFactorCert.lean.',
  'QuasiperfectCerts/ThirdLargest41Cert.lean':
    'Low-level sharded P_3(N) >= 41 certificate wrapped and re-exported by cited QuasiperfectCerts/LargestPrimeFactorCert.lean.',
  'QuasiperfectCerts/ValuationOrderCert.lean':
    'Certified 70-prime valuation floor table feeding cited MultiplicityBoundsCert.lean, AnalyticalLowerBoundCert.lean, and Coprime105Omega28Cert.lean.',
};
