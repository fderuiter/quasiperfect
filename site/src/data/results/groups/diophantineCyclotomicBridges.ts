import type { NarrativeGroup } from '../types';

export const diophantineCyclotomicBridgesGroup: NarrativeGroup = {
  id: 'diophantine-cyclotomic-bridges',
  title: 'Diophantine & Cyclotomic Bridge Theorems',
  subtitle:
    'Non-power obstructions on sigma(N), BHV primitive divisors, Ljunggren non-squareness, and cyclotomic exclusion graphs',
  summary:
    'Unconditional Diophantine and cyclotomic bridge theorems in Quasiperfect/SigmaDiophantine.lean, BHVBridge.lean, LjunggrenBridge.lean, and CyclotomicGraph.lean connecting classical Diophantine equations to quasiperfect prime-power structure.',
  kind: 'unconditional',
  entries: [
    {
      id: 'sigma-diophantine-and-bhv-primitive-divisors',
      title: 'Diophantine Non-Power Obstructions & BHV Primitive Cattaneo Divisors',
      whatItSays:
        'For every quasiperfect N, sigma(N) = 2N + 1 is never prime, never a square, cube, fifth power, or any perfect power y^k (k >= 2), and never a prime power (so omega(sigma(N)) >= 2). Moreover, each prime-power component p^(2a) || N produces a BHV primitive Cattaneo prime factor of sigma(p^(2a)), forcing omega(sigma(p^(2a))) >= tau(2a + 1) - 1, omega(2N + 1) >= tau(2a + 1) - 1, and P^+(sigma(N)) >= 2a + 3.',
      proofIntuition:
        'Writing N = m^2 turns sigma(N) = y^k into generalized Ramanujan-Nagell and Lebesgue-Nagell equations ruled out by Cattaneo mod-8 constraints and divisor-sum structure. Viewing sigma(p^(2a)) as a Lucas sequence, Bilu-Hanrot-Voutier supplies a fresh primitive Cattaneo prime for every divisor d > 1 of 2a + 1.',
      whyItMatters:
        'Guarantees that sigma(N) splits across multiple Cattaneo primes and links high exponents v_p(N) directly to large prime factors of sigma(N).',
      mathTex: String.raw`\sigma(N) \neq y^k \; (k \ge 2),\quad \omega(\sigma(p^{2a})) \ge \tau(2a+1)-1,\quad P^+(\sigma(N)) \ge 2a+3`,
      mathLabel: 'Diophantine non-power obstructions and BHV primitive Cattaneo divisor bounds',
      theorems: [
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_square',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_cube',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_fifth_power',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_perfect_power',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime_power',
        'UALBF.QPN.SigmaDiophantine.qpn_sigma_omega_ge_two',
        'UALBF.QPN.BHVBridge.qpn_sigma_prime_pow_exists_primitive_cattaneo_prime',
        'UALBF.QPN.BHVBridge.qpn_sigma_prime_pow_omega_ge_tau_sub_one',
        'UALBF.QPN.BHVBridge.qpn_two_mul_add_one_omega_ge_tau_sub_one',
        'UALBF.QPN.BHVBridge.qpn_largestPrimeFactor_sigma_ge_two_mul_add_three',
      ],
      kind: 'unconditional',
    },
    {
      id: 'ljunggren-non-squareness-and-cyclotomic-graph',
      title: 'Ljunggren Non-Squareness & Compositional Cyclotomic Exclusion Graph',
      whatItSays:
        'By Ljunggren’s Nagell-Ljunggren classification, sigma(p^(2a)) is a square only in the unique sporadic case (p, 2a) = (3, 4), forcing at least 6 prime-power components of N to contribute an odd-valuation Cattaneo prime to sigma(N). The compositional cyclotomic exclusion graph turns prime-support collisions, Zsigmondy primitive divisors, and BHV support bounds into sound pruning rules.',
      proofIntuition:
        'Every non-(3^4) component p^(2a) || N has a non-square divisor sum sigma(p^(2a)), so some prime q divides sigma(p^(2a)) to an odd power. Propagating cyclotomic factors Phi_d(p) | sigma(p^(2a)) through the exclusion graph detects mod-8 and coprimality collisions compositionally.',
      whyItMatters:
        'Unifies Ljunggren, Zsigmondy, and BHV obstructions into a reusable, kernel-verified relational sieve over prime-power prefixes and bounded-support exponent tails.',
      mathTex: String.raw`\square(\sigma(p^{2a})) \iff (p, 2a) = (3, 4), \qquad \#\{p \mid N : \exists q,\; 2 \nmid v_q(\sigma(p^{v_p(N)}))\} \ge 6`,
      mathLabel: 'Ljunggren per-component non-squareness and cyclotomic exclusion graph soundness',
      theorems: [
        'UALBF.QPN.LjunggrenBridge.qpn_sigma_prime_pow_isSquare_iff',
        'UALBF.QPN.LjunggrenBridge.qpn_sigma_prime_pow_exists_odd_val_cattaneo_prime',
        'UALBF.QPN.LjunggrenBridge.qpn_card_odd_val_cattaneo_components_ge_six',
        'UALBF.QPN.LjunggrenBridge.qpn_sigma_sq_not_perfect_power_of_mod3_eq_one',
        'UALBF.QPN.CyclotomicGraph.prefix_collision_refutes_qpn',
        'UALBF.QPN.CyclotomicGraph.cyclotomic_mod8_obstruction',
        'UALBF.QPN.CyclotomicGraph.zsigmondy_forced_exclusion',
        'UALBF.QPN.CyclotomicGraph.bhv_bounded_prime_support_tail_exclusion',
      ],
      kind: 'unconditional',
    },
  ],
};
