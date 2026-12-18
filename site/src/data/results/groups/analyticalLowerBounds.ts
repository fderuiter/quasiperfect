import type { NarrativeGroup } from '../types';

export const analyticalLowerBoundsGroup: NarrativeGroup = {
  id: 'analytical-lower-bounds',
  title: 'Analytical Lower Bounds on N',
  subtitle: 'Pure-kernel lower bounds derived from prime-factor counts and minimum exponents',
  summary:
    'Unconditional and divisibility-partitioned lower bounds on the magnitude of any quasiperfect number N, extracted directly from compiled Lean 4 theorems by MetaM verification.',
  kind: 'unconditional',
  entries: [
    {
      id: 'unconditional-and-div3-lower-bounds',
      title:
        'Unconditional (N >= 10^{{bound:lb_unconditional_log10}}) and 3-Divisible (N >= 10^{{bound:lb_div_3_log10}}) Bounds',
      whatItSays:
        'Every quasiperfect number satisfies N >= 10^{{bound:lb_unconditional_log10}} unconditionally, and every 3-divisible quasiperfect number satisfies N >= 10^{{bound:lb_div_3_log10}}.',
      proofIntuition:
        'Combining the minimum distinct prime-factor count, minimum prime-power exponents forced by mod-8 obstructions on sigma(p^(2e)), and the verified largest and second-largest prime-factor bounds yields an explicit product lower bound on N = m^2 verified by pure-kernel arithmetic.',
      whyItMatters:
        'These theorems establish a completely self-contained, machine-checked magnitude floor without relying on any external search engine or unverified floating-point computation.',
      mathTex: String.raw`N \ge 10^{{{bound:lb_unconditional_log10}}} \;\; (\text{unconditional}), \qquad 3 \mid N \implies N \ge 10^{{{bound:lb_div_3_log10}}}`,
      mathLabel: 'Unconditional and 3-divisible analytical lower bounds on N',
      theorems: [
        'UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional',
        'UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_3',
      ],
      boundRefs: [
        { key: 'lb_unconditional_log10', label: 'Unconditional log10 floor' },
        { key: 'lb_div_3_log10', label: '3-divisible log10 floor' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'coprime-3-and-15-lower-bounds',
      title:
        'Coprime-to-3 (N >= 10^{{bound:lb_coprime_3_log10}}) and Coprime-to-15 (N >= 10^{{bound:lb_coprime_15_log10}}) Bounds',
      whatItSays:
        'Any quasiperfect number with gcd(N, 3) = 1 satisfies N >= 10^{{bound:lb_coprime_3_log10}}, and any quasiperfect number with gcd(N, 15) = 1 satisfies N >= 10^{{bound:lb_coprime_15_log10}}.',
      proofIntuition:
        'Excluding the small primes 3 (or both 3 and 5) forces significantly more distinct prime factors to achieve abundancy > 2, while every participating prime still carries an even exponent >= 2 (and higher when small prime powers fail the mod-8 test).',
      whyItMatters:
        'Sharper partitioned floors quantify how rapidly candidate size explodes once small primes are excluded, guiding case splits in certificate verifiers.',
      mathTex: String.raw`3 \nmid N \implies N \ge 10^{{{bound:lb_coprime_3_log10}}}, \qquad \gcd(N, 15) = 1 \implies N \ge 10^{{{bound:lb_coprime_15_log10}}}`,
      mathLabel: 'Coprime-to-3 and coprime-to-15 analytical lower bounds on N',
      theorems: [
        'UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_3',
        'UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15',
      ],
      boundRefs: [
        { key: 'lb_coprime_3_log10', label: 'Coprime-to-3 log10 floor' },
        { key: 'lb_coprime_15_log10', label: 'Coprime-to-15 log10 floor' },
      ],
      kind: 'unconditional',
    },
  ],
};
