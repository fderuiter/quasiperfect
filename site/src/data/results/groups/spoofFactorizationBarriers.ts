import type { NarrativeGroup } from '../types';

export const spoofFactorizationBarriersGroup: NarrativeGroup = {
  id: 'spoof-factorization-barriers',
  title: 'Spoof Factorizations & Litmus Barriers',
  subtitle: 'Separating purely multiplicative divisor-sum arguments from primality-dependent exclusions',
  summary:
    'Pure-kernel litmus barrier theorems in Quasiperfect/Spoofs.lean, Quasiperfect/Spoofs/OddBounds.lean, and Quasiperfect/SpoofBridge.lean formalizing generalized factorizations over Z x N, canonical QPN embedding, QPN reduction survival/failure barriers, and signed 3-factor and certified 4-factor odd exclusions.',
  kind: 'unconditional',
  entries: [
    {
      id: 'spoof-even-family-and-odd-barriers',
      title: 'Infinite Even Spoof Family, Cattaneo Barrier & Odd-Spoof Exclusions',
      whatItSays:
        'Relaxing primality to generalized factorizations admits an infinite even spoof family F_k = [(2, k), (2^(k+1) - 2, 1)] (k >= 1), including N = 4. Conversely, every all-odd-base quasiperfect spoof must have all even exponents, an odd square value, and spoofSigma(F) = 3 (mod 16), with no 2-factor or signed 3-factor odd spoof (|b_i| >= 3), unconditional 4-factor outer-region exclusions, and a pure-kernel certified 4-factor inner box.',
      proofIntuition:
        'Evaluating spoofSigma(F_k) = (2^(k+1) - 1)^2 = 2 * spoofVal(F_k) + 1 identically proves Cattaneo parity exclusion requires primality. For odd bases, oddness of 2*spoofVal(F) + 1 forces even exponents, squareness mod 8, signed cross-multiplied abundancy refutations for |F| in {2, 3}, and outer-region plus reflective kernel checks for |F| = 4.',
      whyItMatters:
        'Provides a machine-checked litmus barrier separating purely multiplicative sigma arguments from primality-dependent exclusions, alongside unconditional signed 3-factor and certified 4-factor odd-spoof refutations.',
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
        'UALBF.QPN.Spoofs.spoof_no_three_factor_odd',
        'UALBF.QPN.Spoofs.spoof_no_four_factor_pos_odd_outer',
        'UALBF.QPN.Spoofs.checkFourFactorOddBox_sound',
        'UALBF.QPN.Spoofs.spoof_no_four_factor_pos_odd_box_certified',
      ],
      kind: 'unconditional',
    },
    {
      id: 'spoof-canonical-bridge-and-sensitivity-barriers',
      title: 'Canonical QPN-to-Spoof Embedding & Primality-Sensitivity Barriers',
      whatItSays:
        'Every genuine quasiperfect number N embeds into IsQuasiperfectSpoof via its sorted prime-power factorization canonicalFactorization(N), preserving both value and sigma(N). Touchard mod 48/24 congruences, list-split cofactor divisibility, and Z[sqrt(-2)] norm-split divisibility survive on spoofs, whereas general spoofs such as [(2, 1), (2, 1)] break Touchard mod 16/48/24, prime-valuation cofactor divisibility, and coprimality-filtered QuadFormNeg2Bridge hypotheses.',
      proofIntuition:
        'Multiplicativity of sigma on distinct prime powers equates spoofSigma(canonicalFactorization(N)) to sigma(N). Purely algebraic identities transfer directly to list-split and odd-base spoof bipartitions, while the repeated-base witness [(2, 1), (2, 1)] furnishes explicit kernel-verified counterexamples whenever unique prime factorization or coprimality is dropped.',
      whyItMatters:
        'Machine-checks exactly which QPN reduction families can be bypassed by spoofs and which genuinely exploit unique prime factorization and coprimality.',
      mathTex: String.raw`\mathrm{IsQuasiperfect}(N) \implies \mathrm{IsQuasiperfectSpoof}(\mathrm{canon}(N)); \qquad \sigma_s(F) \bmod 48 \in \{3, 19\} \;\; (2 \nmid b_i)`,
      mathLabel: 'Canonical QPN-to-spoof embedding and primality-sensitivity barriers',
      theorems: [
        'UALBF.QPN.SpoofBridge.spoofVal_canonicalFactorization',
        'UALBF.QPN.SpoofBridge.spoofSigma_canonicalFactorization',
        'UALBF.QPN.SpoofBridge.isQuasiperfect_to_spoof',
        'UALBF.QPN.SpoofBridge.spoof_odd_sigma_mod_48',
        'UALBF.QPN.SpoofBridge.spoof_odd_sigma_mod_24',
        'UALBF.QPN.SpoofBridge.spoof_cofactor_identity_cons',
        'UALBF.QPN.SpoofBridge.spoof_cofactor_pow_dvd_cons',
        'UALBF.QPN.SpoofBridge.spoof_odd_bipartition_zsqrtd_norm_split',
        'UALBF.QPN.SpoofBridge.spoof_touchard_mod_16_and_48_barrier',
        'UALBF.QPN.SpoofBridge.spoof_cofactor_prime_valuation_barrier',
        'UALBF.QPN.SpoofBridge.spoof_quadform_coprimality_barrier',
      ],
      kind: 'unconditional',
    },
  ],
};
