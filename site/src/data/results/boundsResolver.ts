import type { BoundsManifest } from '../../lib/manifests';
import type { BoundSelectorId } from './types';

export type InterpolationFormat = 'plain' | 'tex';

function formatInt(value: number | string): string {
  if (typeof value === 'string') {
    return value.replace(/\B(?=(\d{3})+(?!\d))/g, ',');
  }
  return value.toLocaleString('en-US');
}

function getBranchValue(
  branches: Record<string, { value?: number; value_exact?: string }> | undefined,
  key: string,
  section: string,
): number | string {
  const entry = branches?.[key];
  if (!entry) {
    throw new Error(`Missing manifest bound branch "${section}.branches.${key}"`);
  }
  if (typeof entry.value === 'number') {
    return entry.value;
  }
  if (typeof entry.value_exact === 'string' && entry.value_exact.length > 0) {
    return entry.value_exact;
  }
  throw new Error(`Missing manifest bound branch value "${section}.branches.${key}"`);
}

export function resolveBoundValue(
  selector: BoundSelectorId,
  bounds: BoundsManifest,
  format: InterpolationFormat = 'plain',
): string {
  switch (selector) {
    case 'omega_hagis1982':
      return String(bounds.omega_bounds.hagis1982.proof_bound);
    case 'omega_not_div_15':
      return String(bounds.omega_bounds.not_div_15.proof_bound);
    case 'omega_div_5_coprime_3':
      return String(bounds.omega_bounds.div_5_coprime_3.proof_bound);
    case 'omega_prasad_sunitha':
      return String(bounds.omega_bounds.prasad_sunitha.proof_bound);
    case 'omega_coprime_21':
      return String(bounds.coprime_partition_omega_bounds.coprime_21.value);
    case 'omega_coprime_105':
      return String(bounds.coprime_partition_omega_bounds.coprime_105.value);
    case 'omega_coprime_1155':
      return String(bounds.coprime_partition_omega_bounds.coprime_1155.value);
    case 'omega_coprime_15015':
      return String(bounds.coprime_partition_omega_bounds.coprime_15015.value);
    case 'euler_ceiling_fraction':
      return format === 'tex'
        ? `\\frac{${bounds.euler_ceiling.num}}{${bounds.euler_ceiling.den}}`
        : `${bounds.euler_ceiling.num}/${bounds.euler_ceiling.den}`;
    case 'euler_ceiling_decimal':
      return (bounds.euler_ceiling.num / bounds.euler_ceiling.den).toFixed(4);
    case 'euler_ceiling_div_3_fraction':
      return format === 'tex'
        ? `\\frac{${bounds.euler_ceiling.div_3.num}}{${bounds.euler_ceiling.div_3.den}}`
        : `${bounds.euler_ceiling.div_3.num}/${bounds.euler_ceiling.div_3.den}`;
    case 'euler_ceiling_div_3_decimal':
      return (bounds.euler_ceiling.div_3.num / bounds.euler_ceiling.div_3.den).toFixed(4);
    case 'touchard_modulus':
      return String(bounds.touchard_mod_24.modulus);
    case 'touchard_residues':
      return bounds.touchard_mod_24.residues.join(format === 'tex' ? ' \\text{ or } ' : ' or ');
    case 'crt_moduli':
      return bounds.crt_obstruction.moduli.join(', ');
    case 'crt_modulus_product':
      return formatInt(bounds.crt_obstruction.modulus_product);
    case 'lb_unconditional_log10':
      return String(bounds.analytical_lower_bounds.unconditional.log10_floor);
    case 'lb_div_3_log10':
      return String(bounds.analytical_lower_bounds.div_3.log10_floor);
    case 'lb_coprime_3_log10':
      return String(bounds.analytical_lower_bounds.coprime_3.log10_floor);
    case 'lb_coprime_15_log10':
      return String(bounds.analytical_lower_bounds.coprime_15.log10_floor);
    case 'lb_coprime_21_log10':
      return String(bounds.analytical_lower_bounds.coprime_21.log10_floor);
    case 'lb_coprime_105_log10':
      return String(bounds.analytical_lower_bounds.coprime_105.log10_floor);
    case 'lb_coprime_1155_log10':
      return String(bounds.analytical_lower_bounds.coprime_1155.log10_floor);
    case 'lb_coprime_15015_log10':
      return String(bounds.analytical_lower_bounds.coprime_15015.log10_floor);
    case 'omega_upper_k7_digits':
      return format === 'tex'
        ? String(bounds.omega_upper_bounds.k7_decimal_digits)
        : formatInt(bounds.omega_upper_bounds.k7_decimal_digits);
    case 'omega_upper_k8_digits':
      return format === 'tex'
        ? String(bounds.omega_upper_bounds.k8_decimal_digits)
        : formatInt(bounds.omega_upper_bounds.k8_decimal_digits);
    case 'lpf_n':
      return String(bounds.prime_factor_bounds.largest_prime_factor_n.value);
    case 'second_lpf_n':
      return String(bounds.prime_factor_bounds.second_largest_prime_factor_n.value);
    case 'lpf_product':
      return formatInt(bounds.prime_factor_bounds.largest_two_prime_factors_product.value);
    case 'third_lpf_n':
      return String(bounds.prime_factor_bounds.third_largest_prime_factor_n.value);
    case 'lpf_triple_product':
      return formatInt(bounds.prime_factor_bounds.largest_three_prime_factors_product.value);
    case 'fourth_lpf_n':
      return String(bounds.prime_factor_bounds.fourth_largest_prime_factor_n.value);
    case 'lpf_quad_product':
      return formatInt(bounds.prime_factor_bounds.largest_four_prime_factors_product.value);
    case 'omega_eq_7_second_prime_upper':
      return String(bounds.prime_factor_bounds.omega_eq_7_second_prime_upper.value);
    case 'omega_eq_7_third_prime_upper':
      return String(bounds.prime_factor_bounds.omega_eq_7_third_prime_upper.value);
    case 'lpf_sigma':
      return String(bounds.prime_factor_bounds.largest_prime_factor_sigma.value);
    case 'big_omega_n_unconditional':
      return String(bounds.multiplicity_bounds.big_omega_n.value);
    case 'big_omega_n_div_15':
      return String(getBranchValue(bounds.multiplicity_bounds.big_omega_n.branches, 'div_15', 'big_omega_n'));
    case 'big_omega_n_div_3_not_div_5':
      return String(getBranchValue(bounds.multiplicity_bounds.big_omega_n.branches, 'div_3_not_div_5', 'big_omega_n'));
    case 'big_omega_n_div_5_coprime_3':
      return String(getBranchValue(bounds.multiplicity_bounds.big_omega_n.branches, 'div_5_coprime_3', 'big_omega_n'));
    case 'big_omega_n_coprime_15':
      return String(getBranchValue(bounds.multiplicity_bounds.big_omega_n.branches, 'coprime_15', 'big_omega_n'));
    case 'big_omega_2n1_unconditional':
      return String(bounds.multiplicity_bounds.big_omega_two_n_plus_one.value);
    case 'big_omega_2n1_not_div_15':
      return String(
        getBranchValue(
          bounds.multiplicity_bounds.big_omega_two_n_plus_one.branches,
          'not_div_15',
          'big_omega_two_n_plus_one',
        ),
      );
    case 'big_omega_2n1_coprime_3':
      return String(
        getBranchValue(
          bounds.multiplicity_bounds.big_omega_two_n_plus_one.branches,
          'coprime_3',
          'big_omega_two_n_plus_one',
        ),
      );
    case 'big_omega_2n1_coprime_15':
      return String(
        getBranchValue(
          bounds.multiplicity_bounds.big_omega_two_n_plus_one.branches,
          'coprime_15',
          'big_omega_two_n_plus_one',
        ),
      );
    case 'tau_n_unconditional':
      return formatInt(bounds.divisor_count_bounds.tau_n.value);
    case 'tau_n_div_15':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'div_15', 'tau_n'));
    case 'tau_n_div_3_not_div_5':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'div_3_not_div_5', 'tau_n'));
    case 'tau_n_div_5_coprime_3':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'div_5_coprime_3', 'tau_n'));
    case 'tau_n_coprime_15':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'coprime_15', 'tau_n'));
    case 'tau_n_coprime_21':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'coprime_21', 'tau_n'));
    case 'tau_n_coprime_105':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'coprime_105', 'tau_n'));
    case 'tau_n_coprime_1155':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'coprime_1155', 'tau_n'));
    case 'tau_n_coprime_15015':
      return formatInt(getBranchValue(bounds.divisor_count_bounds.tau_n.branches, 'coprime_15015', 'tau_n'));
    case 'highest_verified_log10':
      return bounds.verified_bounds.highest_verified_log10 === null
        ? '0'
        : String(bounds.verified_bounds.highest_verified_log10);
    case 'highest_sharded_cert_log10':
      return bounds.verified_bounds.highest_sharded_cert_log10 === null
        ? '0'
        : String(bounds.verified_bounds.highest_sharded_cert_log10);
    case 'conjecture_name':
      return bounds.conjectural_bounds.conjecture_name;
    default: {
      const exhaustive: never = selector;
      throw new Error(`Unknown bound selector: ${String(exhaustive)}`);
    }
  }
}

export const BOUND_TOKEN_PATTERN = /\{\{bound:([a-z0-9_]+)\}\}/g;

export const VALID_BOUND_SELECTORS: ReadonlySet<string> = new Set<BoundSelectorId>([
  'omega_hagis1982',
  'omega_not_div_15',
  'omega_div_5_coprime_3',
  'omega_prasad_sunitha',
  'omega_coprime_21',
  'omega_coprime_105',
  'omega_coprime_1155',
  'omega_coprime_15015',
  'euler_ceiling_fraction',
  'euler_ceiling_decimal',
  'euler_ceiling_div_3_fraction',
  'euler_ceiling_div_3_decimal',
  'touchard_modulus',
  'touchard_residues',
  'crt_moduli',
  'crt_modulus_product',
  'lb_unconditional_log10',
  'lb_div_3_log10',
  'lb_coprime_3_log10',
  'lb_coprime_15_log10',
  'lb_coprime_21_log10',
  'lb_coprime_105_log10',
  'lb_coprime_1155_log10',
  'lb_coprime_15015_log10',
  'omega_upper_k7_digits',
  'omega_upper_k8_digits',
  'lpf_n',
  'second_lpf_n',
  'lpf_product',
  'third_lpf_n',
  'lpf_triple_product',
  'fourth_lpf_n',
  'lpf_quad_product',
  'omega_eq_7_second_prime_upper',
  'omega_eq_7_third_prime_upper',
  'lpf_sigma',
  'big_omega_n_unconditional',
  'big_omega_n_div_15',
  'big_omega_n_div_3_not_div_5',
  'big_omega_n_div_5_coprime_3',
  'big_omega_n_coprime_15',
  'big_omega_2n1_unconditional',
  'big_omega_2n1_not_div_15',
  'big_omega_2n1_coprime_3',
  'big_omega_2n1_coprime_15',
  'tau_n_unconditional',
  'tau_n_div_15',
  'tau_n_div_3_not_div_5',
  'tau_n_div_5_coprime_3',
  'tau_n_coprime_15',
  'tau_n_coprime_21',
  'tau_n_coprime_105',
  'tau_n_coprime_1155',
  'tau_n_coprime_15015',
  'highest_verified_log10',
  'highest_sharded_cert_log10',
  'conjecture_name',
]);

export function interpolateBounds(
  template: string,
  bounds: BoundsManifest,
  format: InterpolationFormat = 'plain',
): string {
  return template.replace(BOUND_TOKEN_PATTERN, (_match, rawKey: string) => {
    if (!VALID_BOUND_SELECTORS.has(rawKey)) {
      throw new Error(`Unknown manifest bound placeholder "{{bound:${rawKey}}}"`);
    }
    return resolveBoundValue(rawKey as BoundSelectorId, bounds, format);
  });
}
