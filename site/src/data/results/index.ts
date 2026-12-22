import { analyticalLowerBoundsGroup } from './groups/analyticalLowerBounds';
import { conjecturalResultsGroup } from './groups/conjecturalResults';
import { coprimePartitionBoundsGroup } from './groups/coprimePartitionBounds';
import { diophantineCyclotomicBridgesGroup } from './groups/diophantineCyclotomicBridges';
import { effectiveOmegaUpperBoundsGroup } from './groups/effectiveOmegaUpperBounds';
import { ellipticClosureAndBottlenecksGroup } from './groups/ellipticClosureAndBottlenecks';
import { multiplicityDivisorBoundsGroup } from './groups/multiplicityDivisorBounds';
import { primeFactorSmoothnessBoundsGroup } from './groups/primeFactorSmoothnessBounds';
import { pureKernelCertificatesGroup } from './groups/pureKernelCertificates';
import { spoofFactorizationBarriersGroup } from './groups/spoofFactorizationBarriers';
import { structuralReductionsGroup } from './groups/structuralReductions';
import type { NarrativeGroup } from './types';

export {
  BOUND_TOKEN_PATTERN,
  type InterpolationFormat,
  interpolateBounds,
  resolveBoundValue,
  VALID_BOUND_SELECTORS,
} from './boundsResolver';
export {
  NARRATIVE_HELPER_MODULE_ALLOWLIST,
  RESULT_GROUP_REGISTRY,
  type ResultGroupRegistration,
} from './groupRegistry';
export type {
  BoundReference,
  BoundSelectorId,
  NarrativeEntry,
  NarrativeGroup,
  NarrativeKind,
} from './types';

export const UNCONDITIONAL_GROUPS: readonly NarrativeGroup[] = [
  structuralReductionsGroup,
  analyticalLowerBoundsGroup,
  primeFactorSmoothnessBoundsGroup,
  coprimePartitionBoundsGroup,
  multiplicityDivisorBoundsGroup,
  effectiveOmegaUpperBoundsGroup,
  ellipticClosureAndBottlenecksGroup,
  diophantineCyclotomicBridgesGroup,
  spoofFactorizationBarriersGroup,
  pureKernelCertificatesGroup,
];

export const CONJECTURAL_GROUPS: readonly NarrativeGroup[] = [conjecturalResultsGroup];

export const RESULTS_GROUPS: readonly NarrativeGroup[] = [...UNCONDITIONAL_GROUPS, ...CONJECTURAL_GROUPS];
