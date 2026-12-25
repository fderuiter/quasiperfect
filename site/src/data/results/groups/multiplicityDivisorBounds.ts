import type { NarrativeGroup } from '../types';

export const multiplicityDivisorBoundsGroup: NarrativeGroup = {
  id: 'multiplicity-divisor-bounds',
  title: 'Prime Multiplicity & Divisor-Count Bounds',
  subtitle: 'Lower bounds on Omega(N), Omega(2N + 1), and tau(N) across divisibility partitions',
  summary:
    'Total prime-power multiplicity bounds and divisor-count lower bounds in Quasiperfect/MultiplicityBounds.lean, quantifying how composite both N and 2N + 1 must be.',
  kind: 'unconditional',
  entries: [
    {
      id: 'big-omega-n-bounds',
      title: 'Total Prime Multiplicity Omega(N)',
      whatItSays:
        'Counting prime factors with multiplicity, every quasiperfect number satisfies Omega(N) >= {{bound:big_omega_n_unconditional}} unconditionally (and for 15 | N), Omega(N) >= {{bound:big_omega_n_div_3_not_div_5}} when 3 | N and 5 does not divide N, Omega(N) >= {{bound:big_omega_n_div_5_coprime_3}} when 5 | N and 3 does not divide N, and Omega(N) >= {{bound:big_omega_n_coprime_15}} when gcd(N, 15) = 1.',
      proofIntuition:
        'Every prime dividing N has an even exponent >= 2, and mod-8 obstructions on sigma(p^2) force higher minimum exponents (such as v_3(N) >= 4 or v_5(N) >= 6 when 3 | N). Summing forced minimum exponents over the partition-specific omega(N) lower bounds gives sharp Omega(N) floors.',
      whyItMatters:
        'High total multiplicity forces N to be heavily composite with deep prime powers, constraining both divisor counts and local valuation arguments.',
      mathTex: String.raw`\Omega(N) \ge {{bound:big_omega_n_unconditional}} \;\; (\text{unconditional}), \qquad \gcd(N, 15) = 1 \implies \Omega(N) \ge {{bound:big_omega_n_coprime_15}}`,
      mathLabel: 'Lower bounds on total prime multiplicity Omega(N)',
      theorems: [
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22',
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_15',
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_24_div_3_not_div_5',
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_36_div_5_coprime_3',
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_84_coprime_15',
      ],
      boundRefs: [
        { key: 'big_omega_n_unconditional', label: 'Unconditional Omega(N)' },
        { key: 'big_omega_n_div_3_not_div_5', label: '3 | N, 5 not dividing N' },
        { key: 'big_omega_n_div_5_coprime_3', label: '5 | N, 3 not dividing N' },
        { key: 'big_omega_n_coprime_15', label: 'Coprime-to-15 Omega(N)' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'big-omega-2n1-bounds',
      title: 'Total Prime Multiplicity Omega(2N + 1)',
      whatItSays:
        'The divisor sum 2N + 1 = sigma(N) satisfies Omega(2N + 1) >= {{bound:big_omega_2n1_unconditional}} unconditionally, >= {{bound:big_omega_2n1_not_div_15}} when 15 does not divide N, >= {{bound:big_omega_2n1_coprime_3}} when 3 does not divide N, and >= {{bound:big_omega_2n1_coprime_15}} when gcd(N, 15) = 1.',
      proofIntuition:
        'By multiplicativity of sigma, each distinct prime-power factor p^(2e) || N contributes an integer factor sigma(p^(2e)) > 1 to 2N + 1, so Omega(2N + 1) >= omega(N) in every divisibility branch.',
      whyItMatters:
        'This proves 2N + 1 is never prime or almost-prime, linking prime-factor lower bounds on N directly to the composite structure of 2N + 1.',
      mathTex: String.raw`\Omega(2N + 1) \ge {{bound:big_omega_2n1_unconditional}} \;\; (\text{unconditional}), \qquad \gcd(N, 15) = 1 \implies \Omega(2N + 1) \ge {{bound:big_omega_2n1_coprime_15}}`,
      mathLabel: 'Lower bounds on total prime multiplicity Omega(2N + 1)',
      theorems: [
        'UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_7',
        'UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_8_not_div_15',
        'UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_10_coprime_3',
        'UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_16_coprime_15',
      ],
      boundRefs: [
        { key: 'big_omega_2n1_unconditional', label: 'Unconditional Omega(2N + 1)' },
        { key: 'big_omega_2n1_not_div_15', label: '15 not dividing N' },
        { key: 'big_omega_2n1_coprime_3', label: 'Coprime-to-3 Omega(2N + 1)' },
        { key: 'big_omega_2n1_coprime_15', label: 'Coprime-to-15 Omega(2N + 1)' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'divisor-count-tau-bounds',
      title: 'Divisor-Count Lower Bounds tau(N)',
      whatItSays:
        'Every quasiperfect number has at least tau(N) >= {{bound:tau_n_unconditional}} positive divisors unconditionally (and for 15 | N), >= {{bound:tau_n_div_3_not_div_5}} when 3 | N and 5 does not divide N, >= {{bound:tau_n_div_5_coprime_3}} when 5 | N and 3 does not divide N, and >= {{bound:tau_n_coprime_15}} when gcd(N, 15) = 1.',
      proofIntuition:
        'Since tau(N) = prod (2e_i + 1) over all prime powers p_i^(2e_i) || N, each factor contributes at least 3, while forced higher exponents on small primes contribute 5 or 7. Multiplying these verified minimum factors yields exact divisor-count lower bounds.',
      whyItMatters:
        'Divisor-count bounds provide an immediate structural invariant for quasiperfect candidates across all four mod-15 divisibility classes.',
      mathTex: String.raw`\tau(N) \ge {{bound:tau_n_unconditional}} \;\; (\text{unconditional}), \qquad \gcd(N, 15) = 1 \implies \tau(N) \ge {{bound:tau_n_coprime_15}}`,
      mathLabel: 'Lower bounds on the divisor count tau(N)',
      theorems: [
        'UALBF.QPN.MultiplicityBounds.qpn_tau_ge_19845',
        'UALBF.QPN.MultiplicityBounds.qpn_tau_ge_19845_div_15',
        'UALBF.QPN.MultiplicityBounds.qpn_tau_ge_30375_div_3_not_div_5',
        'UALBF.QPN.MultiplicityBounds.qpn_tau_ge_137781_div_5_coprime_3',
        'UALBF.QPN.MultiplicityBounds.qpn_tau_ge_342566866811_coprime_15',
      ],
      boundRefs: [
        { key: 'tau_n_unconditional', label: 'Unconditional tau(N)' },
        { key: 'tau_n_div_3_not_div_5', label: '3 | N, 5 not dividing N' },
        { key: 'tau_n_div_5_coprime_3', label: '5 | N, 3 not dividing N' },
        { key: 'tau_n_coprime_15', label: 'Coprime-to-15 tau(N)' },
      ],
      kind: 'unconditional',
    },
  ],
};
