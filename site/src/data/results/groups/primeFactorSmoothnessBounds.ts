import type { NarrativeGroup } from '../types';

export const primeFactorSmoothnessBoundsGroup: NarrativeGroup = {
  id: 'prime-factor-smoothness-bounds',
  title: 'Prime-Factor Count & Smoothness Bounds',
  subtitle: 'Lower bounds on omega(N), largest and second-largest prime factors of N, and smoothness of sigma(N)',
  summary:
    'Kernel-verified lower bounds on the number of distinct prime factors omega(N) across divisibility partitions, plus smoothness exclusions on both N and sigma(N) = 2N + 1.',
  kind: 'unconditional',
  entries: [
    {
      id: 'omega-lower-bounds',
      title: 'Distinct Prime-Factor Bounds on omega(N)',
      whatItSays:
        'Every quasiperfect number has omega(N) >= {{bound:omega_hagis1982}} unconditionally, omega(N) >= {{bound:omega_not_div_15}} when 15 does not divide N, omega(N) >= {{bound:omega_div_5_coprime_3}} when 3 does not divide N, and omega(N) >= {{bound:omega_prasad_sunitha}} when gcd(N, 15) = 1. Moreover, any quasiperfect number with omega(N) = {{bound:omega_hagis1982}} must satisfy 15 | N (p_1(N) = 3, p_2(N) = 5) and 17 <= p_3(N) <= {{bound:omega_eq_7_third_prime_upper}}.',
      proofIntuition:
        'Because sigma(N)/N > 2 and each odd prime p contributes at most p/(p-1) to abundancy, too few distinct primes cannot reach 2. Pure-kernel reflective trees (Cert.liftExp) exhaustively close every low-omega prime-prefix configuration that approaches 2 from below.',
      whyItMatters:
        'These bounds formalize and strengthen Hagis-Cohen (1982) and Prasad-Sunitha (2017) inside Lean 4 with zero axioms beyond the standard logical core, isolating the 3-divisible omega(N) = {{bound:omega_hagis1982}} case as the sole minimal-omega frontier.',
      mathTex: String.raw`\omega(N) \ge {{bound:omega_hagis1982}}, \quad 15 \nmid N \implies \omega(N) \ge {{bound:omega_not_div_15}}, \quad 3 \nmid N \implies \omega(N) \ge {{bound:omega_div_5_coprime_3}}, \quad \gcd(N,15)=1 \implies \omega(N) \ge {{bound:omega_prasad_sunitha}}`,
      mathLabel: 'Partitioned lower bounds on the distinct prime-factor count omega of N',
      theorems: [
        'UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound',
        'UALBF.QPN.PrasadSunitha.qpn_not_div_15_omega_ge_8',
        'UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3',
        'UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_dvd_15',
        'UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_thirdPrime_ge_17',
        'UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10',
        'UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16',
      ],
      boundRefs: [
        { key: 'omega_hagis1982', label: 'Unconditional omega(N)' },
        { key: 'omega_not_div_15', label: '15 not dividing N' },
        { key: 'omega_div_5_coprime_3', label: 'Coprime-to-3 omega(N)' },
        { key: 'omega_prasad_sunitha', label: 'Coprime-to-15 omega(N)' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'largest-two-prime-factors-n',
      title: 'Largest Four Prime Factors of N',
      whatItSays:
        'Every quasiperfect number N has largest prime factor P^+(N) >= {{bound:lpf_n}}, second-largest P_2(N) >= {{bound:second_lpf_n}}, third-largest P_3(N) >= {{bound:third_lpf_n}}, fourth-largest P_4(N) >= {{bound:fourth_lpf_n}}, pair product P^+(N) * P_2(N) >= {{bound:lpf_product}}, triple product P^+(N) * P_2(N) * P_3(N) >= {{bound:lpf_triple_product}}, and quadruple product P^+(N) * P_2(N) * P_3(N) * P_4(N) >= {{bound:lpf_quad_product}}.',
      proofIntuition:
        'If all prime factors of N (or all prime factors remaining after stripping P^+(N), P_2(N), and P_3(N)) lay below the smoothness threshold, every prime power p^(2e) would be constrained by mod-8 obstructions on sigma(p^(2e)), two-sided cofactor abundancy trapping, and the finite pool of admissible primes. Pure-kernel smoothness certificates refute all combinations below the threshold.',
      whyItMatters:
        'Smoothness exclusions prevent quasiperfect numbers from being built solely from small primes and directly strengthen analytical lower bounds on N.',
      mathTex: String.raw`P^+(N) \ge {{bound:lpf_n}}, \quad P_2(N) \ge {{bound:second_lpf_n}}, \quad P_3(N) \ge {{bound:third_lpf_n}}, \quad P_4(N) \ge {{bound:fourth_lpf_n}}, \quad \prod_{i=1}^{4} P_i(N) \ge {{bound:lpf_quad_product}}`,
      mathLabel: 'Lower bounds on the largest four prime factors of N and their product',
      theorems: [
        'UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_107',
        'UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor_ge_71',
        'UALBF.QPN.LargestPrimeFactor.thirdLargestPrimeFactor_ge_41',
        'UALBF.QPN.LargestPrimeFactor.fourthLargestPrimeFactor_ge_29',
        'UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_mul_secondLargestPrimeFactor_ge_7597',
        'UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_mul_second_mul_third_mul_fourth_ge_9032833',
      ],
      boundRefs: [
        { key: 'lpf_n', label: 'P^+(N)' },
        { key: 'second_lpf_n', label: 'P_2(N)' },
        { key: 'third_lpf_n', label: 'P_3(N)' },
        { key: 'fourth_lpf_n', label: 'P_4(N)' },
        { key: 'lpf_quad_product', label: 'P^+(N) * P_2(N) * P_3(N) * P_4(N)' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'sigma-smoothness-bound',
      title: 'Largest Prime Factor of sigma(N) = 2N + 1',
      whatItSays:
        'The divisor sum sigma(N) = 2N + 1 cannot be smooth: it must have a prime factor q >= {{bound:lpf_sigma}}.',
      proofIntuition:
        'Any prime q dividing sigma(N) satisfies q = 1 or 3 (mod 8) and divides sigma(p^(2e)) for some prime power p^(2e) || N. Combining BHV primitive-divisor exponent bounds, Ljunggren non-squareness, the chi_8 character filter on r = 1 (mod 4) Rankin buckets, exact exception valuations (v_3 = 4, v_17 = 2), and rational Pade fiber bounds (2 + S)/(2 - S) holds the 3 | N abundancy ceiling below 1999/1000 and eliminates all candidate factorizations whose sigma(N) is smooth below {{bound:lpf_sigma}}.',
      whyItMatters:
        'Ruling out smooth values of 2N + 1 constrains the prime support of sigma(N) in tandem with the prime support of N, tightening cyclotomic and Zsigmondy-style obstructions.',
      mathTex: String.raw`P^+(\sigma(N)) = P^+(2N + 1) \ge {{bound:lpf_sigma}}`,
      mathLabel: 'Lower bound on the largest prime factor of sigma(N) = 2N + 1',
      theorems: [
        'UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_367',
        'UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_367',
        'UALBF.QPN.SmoothnessBHVLjunggren.prime_exponent_bhv_reduction',
        'UALBF.QPN.SmoothnessBHVLjunggren.rankin_bucket_sum_le_non_square',
        'UALBF.QPN.SmoothnessBHVLjunggren.qpn_sigma_not_366_smooth_bhv_ljunggren',
      ],
      boundRefs: [{ key: 'lpf_sigma', label: 'Largest prime factor P^+(sigma(N))' }],
      kind: 'unconditional',
    },
  ],
};
