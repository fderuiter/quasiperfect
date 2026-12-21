export type BoundSelectorId =
  | 'omega_hagis1982'
  | 'omega_not_div_15'
  | 'omega_div_5_coprime_3'
  | 'omega_prasad_sunitha'
  | 'euler_ceiling_fraction'
  | 'euler_ceiling_decimal'
  | 'euler_ceiling_div_3_fraction'
  | 'euler_ceiling_div_3_decimal'
  | 'touchard_modulus'
  | 'touchard_residues'
  | 'crt_moduli'
  | 'crt_modulus_product'
  | 'lb_unconditional_log10'
  | 'lb_div_3_log10'
  | 'lb_coprime_3_log10'
  | 'lb_coprime_15_log10'
  | 'lpf_n'
  | 'second_lpf_n'
  | 'lpf_product'
  | 'third_lpf_n'
  | 'lpf_triple_product'
  | 'lpf_sigma'
  | 'big_omega_n_unconditional'
  | 'big_omega_n_div_15'
  | 'big_omega_n_div_3_not_div_5'
  | 'big_omega_n_div_5_coprime_3'
  | 'big_omega_n_coprime_15'
  | 'big_omega_2n1_unconditional'
  | 'big_omega_2n1_not_div_15'
  | 'big_omega_2n1_coprime_3'
  | 'big_omega_2n1_coprime_15'
  | 'tau_n_unconditional'
  | 'tau_n_div_15'
  | 'tau_n_div_3_not_div_5'
  | 'tau_n_div_5_coprime_3'
  | 'tau_n_coprime_15'
  | 'highest_verified_log10'
  | 'highest_sharded_cert_log10'
  | 'conjecture_name';

export interface BoundReference {
  key: BoundSelectorId;
  label: string;
}

export type NarrativeKind = 'unconditional' | 'conjectural';

export interface NarrativeEntry {
  id: string;
  title: string;
  whatItSays: string;
  proofIntuition: string;
  whyItMatters: string;
  mathTex?: string;
  mathLabel?: string;
  theorems: readonly string[];
  boundRefs?: readonly BoundReference[];
  kind: NarrativeKind;
}

export interface NarrativeGroup {
  id: string;
  title: string;
  subtitle: string;
  summary: string;
  kind: NarrativeKind;
  entries: readonly NarrativeEntry[];
}
