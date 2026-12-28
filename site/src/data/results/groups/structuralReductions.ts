import type { NarrativeGroup } from '../types';

export const structuralReductionsGroup: NarrativeGroup = {
  id: 'structural-reductions',
  title: 'Structural Reductions & Modular Obstructions',
  subtitle: 'Parity, squareness, quadratic reciprocity, Touchard congruences, Euler ceilings, and bipartition',
  summary:
    'Foundational Layer 2 theorems in Quasiperfect/ that collapse the search space from all positive integers to odd perfect squares governed by strict modular and abundancy constraints.',
  kind: 'unconditional',
  entries: [
    {
      id: 'odd-perfect-square',
      title: 'Every Quasiperfect Number Is an Odd Perfect Square',
      whatItSays:
        'If N satisfies sigma(N) = 2N + 1, then N must be an odd perfect square (N = m^2 with m odd) and is coprime to sigma(N).',
      proofIntuition:
        'Because sigma(N) = 2N + 1 is odd, the multiplicative divisor-sum formula forces every prime-power factor of N to have an odd divisor sum. For an odd prime p, sigma(p^a) is odd if and only if a is even; for p = 2, even powers still force N to be a square, and parity mod 4 rules out even N.',
      whyItMatters:
        'This classical reduction of Cattaneo (1951) cuts the candidate space to odd squares and guarantees that every prime factor p of N appears with an even exponent p^(2e).',
      mathTex: String.raw`\sigma(N) = 2N + 1 \implies N = m^2 \text{ with } 2 \nmid m \text{ and } \gcd(N, \sigma(N)) = 1`,
      mathLabel: 'Every quasiperfect number is an odd square coprime to its divisor sum',
      theorems: ['UALBF.QPN.BasicProperties.qpn_is_odd_square', 'UALBF.QPN.BasicProperties.qpn_coprime_sigma'],
      kind: 'unconditional',
    },
    {
      id: 'mod8-and-touchard-obstructions',
      title: 'Legendre-Cattaneo Mod-8 & Touchard Mod-{{bound:touchard_modulus}} Obstructions',
      whatItSays:
        'Every odd prime q dividing sigma(N) satisfies q = 1 or 3 (mod 8), and sigma(N) is congruent to {{bound:touchard_residues}} modulo {{bound:touchard_modulus}}.',
      proofIntuition:
        'Writing N = m^2 gives 2m^2 + 1 = sigma(N) = 0 (mod q), so -2 is a quadratic residue modulo q. By quadratic reciprocity for (-2/q), this occurs only when q = 1 or 3 (mod 8). Combining N = m^2 (odd) with mod 8 and mod 3 residues yields the Touchard congruence mod {{bound:touchard_modulus}}.',
      whyItMatters:
        'Any prime power p^(2e) whose divisor sum sigma(p^(2e)) has a prime factor q = 5 or 7 (mod 8) is immediately illegal as a factor of N, pruning vast swaths of candidate factorizations before search begins.',
      mathTex: String.raw`q \mid \sigma(N) \implies q \equiv 1, 3 \pmod{8}, \qquad \sigma(N) \equiv {{bound:touchard_residues}} \pmod{{{bound:touchard_modulus}}}`,
      mathLabel: 'Modulo 8 prime-factor obstruction and Touchard congruence',
      theorems: ['UALBF.QPN.Obstruction.legendre_cattaneo_obstruction', 'UALBF.QPN.TouchardQPN.qpn_sigma_mod_24'],
      boundRefs: [
        { key: 'touchard_modulus', label: 'Touchard modulus' },
        { key: 'touchard_residues', label: 'Allowed residues' },
        { key: 'crt_modulus_product', label: 'CRT modulus product' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'euler-totient-ceilings',
      title: 'Pure-Rational Euler Totient Ceilings on N / phi(N)',
      whatItSays:
        'For every quasiperfect number coprime to 3, N / phi(N) < {{bound:euler_ceiling_fraction}} ({{bound:euler_ceiling_decimal}}). When 3 divides N (and unconditionally), N / phi(N) < {{bound:euler_ceiling_div_3_fraction}} ({{bound:euler_ceiling_div_3_decimal}}).',
      proofIntuition:
        'Decompose N / phi(N) as the abundancy index sigma(N)/N times a correction product over prime factors p of N. Splitting primes at the verified threshold into a finite head product and a telescoping pure-rational tail avoids real-analysis approximations completely.',
      whyItMatters:
        'Sharp rational upper bounds on N / phi(N) directly bound the product of p/(p-1) over all prime factors of N, powering both analytical lower bounds and branch-and-bound pruning.',
      mathTex: String.raw`\frac{N}{\varphi(N)} < {{bound:euler_ceiling_fraction}} \;\; (3 \nmid N), \qquad \frac{N}{\varphi(N)} < {{bound:euler_ceiling_div_3_fraction}} \;\; (\text{unconditional})`,
      mathLabel: 'Partitioned Euler totient upper bounds for quasiperfect numbers',
      theorems: [
        'UALBF.QPN.AbundancyBound.qpn_totient_bound',
        'UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3',
        'UALBF.QPN.AbundancyBound.qpn_totient_bound_unconditional',
      ],
      boundRefs: [
        { key: 'euler_ceiling_fraction', label: 'Coprime-to-3 Euler ceiling' },
        { key: 'euler_ceiling_div_3_fraction', label: 'Unconditional / 3-divisible ceiling' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'bipartition-congruence',
      title: 'Prefix-Suffix Bipartition Congruence',
      whatItSays:
        'When a candidate N = N_L * N_R is factored into coprime prefix N_L and suffix N_R, any suffix failing 2 * N_L * N_R = -1 (mod sigma(N_L)) cannot complete a quasiperfect number.',
      proofIntuition:
        'Multiplicativity of sigma gives sigma(N_L) * sigma(N_R) = 2 * N_L * N_R + 1, so 2 * N_L * N_R + 1 must be divisible by sigma(N_L). Checking this linear congruence modulo sigma(N_L) rules out incompatible suffixes in O(1) modular arithmetic.',
      whyItMatters:
        'This lemma underpins the algebraic bipartition step of UALBF, allowing suffix candidates to be discarded soundly by modular congruence alone.',
      mathTex: String.raw`2 N_L N_R \equiv -1 \pmod{\sigma(N_L)}`,
      mathLabel: 'Bipartition congruence linking prefix and suffix',
      theorems: ['UALBF.QPN.Bipartition.no_solution_no_qpn'],
      kind: 'unconditional',
    },
    {
      id: 'periodic-valuation-and-touchard-crt',
      title: 'Periodic Valuation Congruences & Touchard CRT Reachability',
      whatItSays:
        'Small-prime valuations v_p(N) obey periodic modular exclusions up to odd-prime order d <= 31 across all 13 odd primes p <= 43 (62,345.39x combined reduction over Cattaneo mod-8 admissibility) plus relational floors (33 | N, 133 | N, 5219 | N, 93 | N, 10261 | N), and all 10 lifted Touchard CRT reachability screens are wired into pure-kernel algebraic verifiers.',
      proofIntuition:
        'Whenever a prime q = 5 or 7 (mod 8) has odd multiplicative order d modulo p, every exponent 2e = -1 (mod d) forces q | sigma(p^(2e)), creating periodic forbidden residue classes for v_p(N); large cyclotomic prime witnesses use modPow and Pocklington PrimalityCert. Lifting Touchard mod-24 constraints through prime-power valuation floors yields O(log M) gcd-based CRT reachability checks.',
      whyItMatters:
        'Eliminates coarse mod-24/mod-72 pruning slack and compresses deep cyclotomic exclusions into sound, zero-axiom pure-kernel leaf and witness screens across 3-, 5-, 15-, 21-, 33-, 105-, and coprime-15 branches.',
      mathTex: String.raw`p \mid N \implies v_p(N) \in \mathcal{S}_p \pmod{M_p}, \qquad \sigma(N) \bmod M \in \operatorname{Reachable}(M)`,
      mathLabel: 'Periodic valuation survival classes and Touchard CRT reachability soundness',
      theorems: [
        'UALBF.QPN.PeriodicValuation.val_3_mod_924',
        'UALBF.QPN.PeriodicValuation.val_5_mod_17160',
        'UALBF.QPN.PeriodicValuation.val_11_mod_60060',
        'UALBF.QPN.PeriodicValuation.val_3_d31',
        'UALBF.QPN.PeriodicValuation.periodic_valuation_d31_combined_reduction',
        'UALBF.QPN.PeriodicValuation.val_7_ge_4_of_div_133',
        'UALBF.QPN.PeriodicValuation.val_17_ge_8_of_div_5219',
        'UALBF.Engine.TouchardBridge.reachability_soundness',
        'UALBF.Engine.TouchardBridge.reachability_soundness_mod_1296_of_3_dvd',
        'UALBF.Engine.TouchardBridge.reachability_soundness_mod_20250000_of_15_dvd',
        'UALBF.Kernel.TouchardCRT.checkTouchardCRTLeaf_sound',
        'UALBF.Kernel.PeriodicScreen.checkPeriodicScreenLeaf_sound',
      ],
      kind: 'unconditional',
    },
  ],
};
