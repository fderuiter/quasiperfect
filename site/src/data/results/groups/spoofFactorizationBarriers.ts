import type { NarrativeGroup } from '../types';

export const spoofFactorizationBarriersGroup: NarrativeGroup = {
  id: 'spoof-factorization-barriers',
  title: 'Spoof Factorizations & Litmus Barriers',
  subtitle: 'Separating purely multiplicative divisor-sum arguments from primality-dependent exclusions',
  summary:
    'Pure-kernel litmus barrier theorems in Quasiperfect/Spoofs.lean formalizing generalized (spoof) factorizations over Z x N, demonstrating an infinite even spoof family while proving odd-spoof parity conservation and 2- and 3-factor odd exclusions.',
  kind: 'unconditional',
  entries: [
    {
      id: 'spoof-even-family-and-odd-barriers',
      title: 'Infinite Even Spoof Family, Cattaneo Barrier & Odd-Spoof Exclusions',
      whatItSays:
        'Relaxing primality to generalized factorizations admits an infinite even spoof family F_k = [(2, k), (2^(k+1) - 2, 1)] (k >= 1), including N = 4. Conversely, every all-odd-base quasiperfect spoof must have all even exponents, an odd square value, and spoofSigma(F) = 3 (mod 16), with no 2-factor odd spoof (|b_i| >= 3) and no 3-factor positive odd spoof (3 <= b_1 <= b_2 <= b_3).',
      proofIntuition:
        'Evaluating spoofSigma(F_k) = (2^(k+1) - 1)^2 = 2 * spoofVal(F_k) + 1 identically proves Cattaneo parity exclusion requires primality. For odd bases, oddness of 2*spoofVal(F) + 1 forces even exponents, squareness mod 8, and abundancy refutations for |F| in {2, 3}.',
      whyItMatters:
        'Provides a machine-checked litmus barrier separating purely multiplicative sigma arguments from primality-dependent exclusions, alongside the first pure-kernel low-factor odd-spoof refutations.',
      mathTex: String.raw`F_k = [(2,k),(2^{k+1}-2,1)] \text{ even spoof}; \qquad 2 \nmid b_i \implies 2 \mid e_i,\; \sigma_s(F) \equiv 3 \pmod{16},\; |F| \notin \{2,3\}`,
      mathLabel: 'Even spoof family, Cattaneo multiplicativity barrier, and odd-spoof exclusions',
      theorems: [
        'UALBF.QPN.Spoofs.spoof_even_family',
        'UALBF.QPN.Spoofs.spoof_cattaneo_multiplicativity_barrier',
        'UALBF.QPN.Spoofs.spoof_odd_all_even_exp',
        'UALBF.QPN.Spoofs.spoof_odd_is_square',
        'UALBF.QPN.Spoofs.spoof_odd_sigma_mod_16',
        'UALBF.QPN.Spoofs.spoof_no_two_factor_odd',
        'UALBF.QPN.Spoofs.spoof_no_three_factor_pos_odd',
      ],
      kind: 'unconditional',
    },
  ],
};
