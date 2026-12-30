import type { NarrativeGroup } from '../types';

export const coprimePartitionBoundsGroup: NarrativeGroup = {
  id: 'coprime-partition-bounds',
  title: 'Higher Coprime-Partition Omega & Odd-Square Bounds',
  subtitle:
    'Escalating distinct prime-factor and magnitude floors for gcd(N, 21), gcd(N, 105), gcd(N, 1155), and gcd(N, 15015)',
  summary:
    'Pure-kernel Euler-product and reflective certificate bounds in Quasiperfect/CoprimePartitionOmega.lean, QuasiperfectCerts/Coprime21Omega12Cert.lean, QuasiperfectCerts/Coprime105Omega28Cert.lean, and QuasiperfectCerts/Coprime1155Omega42Cert.lean proving steep omega(N) and odd-square magnitude explosions as small prime factors are excluded.',
  kind: 'unconditional',
  entries: [
    {
      id: 'higher-coprime-partition-omega-and-floors',
      title: 'Coprime-21 / 105 / 1155 / 15015 Omega & Odd-Square Magnitude Floors',
      whatItSays:
        'Excluding small prime factors forces escalating distinct prime counts and exact odd-square lower bounds: gcd(N, 21) = 1 implies omega(N) >= {{bound:omega_coprime_21}} and N >= 10^{{bound:lb_coprime_21_log10}}; gcd(N, 105) = 1 implies omega(N) >= {{bound:omega_coprime_105}} and N >= 10^{{bound:lb_coprime_105_log10}}; gcd(N, 1155) = 1 implies omega(N) >= {{bound:omega_coprime_1155}} and N >= 10^{{bound:lb_coprime_1155_log10}}; and gcd(N, 15015) = 1 implies omega(N) >= {{bound:omega_coprime_15015}} and N >= 10^{{bound:lb_coprime_15015_log10}}.',
      proofIntuition:
        'Euler-product ceilings force omega(N) >= 11, 27, 41, and 62; pure-kernel certificates then refute all surviving 11-prime coprime-21 sets, all surviving 27-prime coprime-105 sets beyond the forced 19-prime prefix [11..83], and the unique extremal 41-prime coprime-1155 set P_41 = {13, ..., 199}, lifting those rungs to {{bound:omega_coprime_21}}, {{bound:omega_coprime_105}}, and {{bound:omega_coprime_1155}}. Multiplying the squared smallest admissible primes yields exact big-integer floors.',
      whyItMatters:
        'Quantifies how steeply both omega(N) and N explode outside the {3, 5, 7, 11, 13}-divisible core, pushing unconditional coprime-branch floors past 10^{{bound:lb_coprime_105_log10}}, 10^{{bound:lb_coprime_1155_log10}}, and 10^{{bound:lb_coprime_15015_log10}} in pure Lean 4.',
      mathTex: String.raw`\omega(N) \ge ({{bound:omega_coprime_21}},\, {{bound:omega_coprime_105}},\, {{bound:omega_coprime_1155}},\, {{bound:omega_coprime_15015}}), \quad N \ge 10^{({{bound:lb_coprime_21_log10}},\, {{bound:lb_coprime_105_log10}},\, {{bound:lb_coprime_1155_log10}},\, {{bound:lb_coprime_15015_log10}})}`,
      mathLabel:
        'Higher coprime-partition omega(N) and odd-square magnitude lower bounds for moduli 21, 105, 1155, 15015',
      theorems: [
        'UALBF.QPN.HagisCohen.qpn_coprime_21_omega_ge_12',
        'UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28',
        'UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42',
        'UALBF.QPN.PrasadSunitha.qpn_coprime_15015_omega_bound',
        'UALBF.QPN.HagisCohen.qpn_lower_bound_coprime_21_sq',
        'UALBF.QPN.HagisCohen.qpn_lower_bound_coprime_105_sq_28',
        'UALBF.QPN.HagisCohen.qpn_lower_bound_coprime_1155_sq',
        'UALBF.QPN.PrasadSunitha.qpn_lower_bound_coprime_15015_sq',
      ],
      boundRefs: [
        { key: 'omega_coprime_21', label: 'gcd(N, 21) = 1 omega(N)' },
        { key: 'omega_coprime_105', label: 'gcd(N, 105) = 1 omega(N)' },
        { key: 'omega_coprime_1155', label: 'gcd(N, 1155) = 1 omega(N)' },
        { key: 'omega_coprime_15015', label: 'gcd(N, 15015) = 1 omega(N)' },
        { key: 'lb_coprime_21_log10', label: 'gcd(N, 21) = 1 log10 floor' },
        { key: 'lb_coprime_105_log10', label: 'gcd(N, 105) = 1 log10 floor' },
        { key: 'lb_coprime_1155_log10', label: 'gcd(N, 1155) = 1 log10 floor' },
        { key: 'lb_coprime_15015_log10', label: 'gcd(N, 15015) = 1 log10 floor' },
      ],
      kind: 'unconditional',
    },
  ],
};
