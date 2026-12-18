import { analyticalLowerBoundsGroup } from './groups/analyticalLowerBounds';
import { conjecturalResultsGroup } from './groups/conjecturalResults';
import { effectiveOmegaUpperBoundsGroup } from './groups/effectiveOmegaUpperBounds';
import { multiplicityDivisorBoundsGroup } from './groups/multiplicityDivisorBounds';
import { primeFactorSmoothnessBoundsGroup } from './groups/primeFactorSmoothnessBounds';
import { pureKernelCertificatesGroup } from './groups/pureKernelCertificates';
import { structuralReductionsGroup } from './groups/structuralReductions';
import type { NarrativeGroup } from './types';

export {
  BOUND_TOKEN_PATTERN,
  type InterpolationFormat,
  interpolateBounds,
  resolveBoundValue,
  VALID_BOUND_SELECTORS,
} from './boundsResolver';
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
  multiplicityDivisorBoundsGroup,
  effectiveOmegaUpperBoundsGroup,
  pureKernelCertificatesGroup,
];

export const CONJECTURAL_GROUPS: readonly NarrativeGroup[] = [conjecturalResultsGroup];

export const RESULTS_GROUPS: readonly NarrativeGroup[] = [...UNCONDITIONAL_GROUPS, ...CONJECTURAL_GROUPS];
