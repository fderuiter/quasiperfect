import type { NarrativeGroup } from '../types';

export const ellipticClosureAndBottlenecksGroup: NarrativeGroup = {
  id: 'elliptic-closure-and-bottlenecks',
  title: 'Elliptic & Z[sqrt(-2)] Infinite-Tail Closures and Bottleneck Certificates',
  subtitle: 'Unconditional one- and two-prime tail finiteness in Z[sqrt(-2)] and audited 3^4 * 5^6 prefix certificates',
  summary:
    'Unconditional algebraic-number-theoretic closure theorems in Quasiperfect/EllipticClosure.lean and QuadFormNeg2Bridge.lean paired with pure-kernel bottleneck certificates in Quasiperfect/Kernel/QuadFormNeg2BottleneckCerts.lean.',
  kind: 'unconditional',
  entries: [
    {
      id: 'one-and-two-prime-infinite-tail-closure',
      title: 'Unconditional One- and Two-Prime Infinite-Tail Closures in Z[sqrt(-2)]',
      whatItSays:
        'For any fixed exact square prefix m_0^2 || N, every one-prime completion N = m_0^2 * p^(2a) satisfies a Z[sqrt(-2)] norm-split factorization, p^(2a) | sigma(m_0^2) + p - 1, p(p - 1) < sigma(m_0^2), and p^(2a) < 2*sigma(m_0^2), making (p, a) unconditionally finite and reducible to a finite check. For two-prime completions N = m_0^2 * p^(2a) * q^(2b) (p <= q), the norm split couples with (2 m_0^2 - sigma(m_0^2)) * p < 4 m_0^2, bounds q when p is sub-critical, and proves finiteness of (q, b) for every fixed (m_0, p, a).',
      proofIntuition:
        'In the Euclidean domain Z[sqrt(-2)], sigma(m_0^2) | 2m^2 + 1 splits into conjugate norms dividing 1 +/- m sqrt(-2). Coupling this with the exact p-adic cofactor identity and Euler-product abundancy traps one-prime tails inside a finite box and reduces two-prime tails to explicit sub-critical bounds.',
      whyItMatters:
        'Eliminates infinite one-prime exponent towers over any fixed prefix unconditionally and reduces two-prime tails over bottleneck prefixes to finite decidable checks without heuristics.',
      mathTex: String.raw`p(p-1) < \sigma(m_0^2),\; p^{2a} < 2\sigma(m_0^2); \qquad (2m_0^2 - \sigma(m_0^2))p < 4m_0^2`,
      mathLabel: 'Unconditional one-prime and two-prime infinite-tail bounds in Z[sqrt(-2)]',
      theorems: [
        'UALBF.QPN.QuadFormNeg2Bridge.qpn_zsqrtd_norm_split',
        'UALBF.QPN.QuadFormNeg2Bridge.qpn_multiplier_residue_pinned',
        'UALBF.QPN.EllipticClosure.qpn_one_prime_tail_norm_split_cofactor',
        'UALBF.QPN.EllipticClosure.qpn_one_prime_tail_finite',
        'UALBF.QPN.EllipticClosure.qpn_one_prime_tail_closure_of_finite_check',
        'UALBF.QPN.EllipticClosure.qpn_two_prime_tail_norm_split_reduction',
        'UALBF.QPN.EllipticClosure.qpn_two_prime_tail_subcritical_q_bound',
        'UALBF.QPN.EllipticClosure.qpn_two_prime_tail_fixed_first_prime_finite',
        'UALBF.QPN.EllipticClosure.qpn_two_prime_tail_subcritical_closure_ge',
        'UALBF.QPN.EllipticClosure.qpn_two_prime_tail_subcritical_joint_finite',
        'UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeOverflow_sound',
        'UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeRange_sound',
        'UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_onePrimeFull_sound',
        'UALBF.Certificate.EllipticTailCert.checkEllipticTailCert_twoPrimeSubcritical_sound',
        'UALBF.Kernel.checkStandaloneLeafPlugin_ellipticTail_onePrimeOverflow_sound',
        'UALBF.Kernel.checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound',
        'UALBF.Kernel.checkStandaloneLeafPlugin_ellipticTail_onePrimeFull_sound',
        'UALBF.Kernel.checkStandaloneLeafPlugin_ellipticTail_twoPrimeSubcritical_sound',
        'UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_1125',
        'UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_19125',
        'UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_46125',
        'UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_784125',
        'UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_subcritical_closed_1125_31',
        'UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_subcritical_closed_19125_251',
        'UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_subcritical_closed_46125_53',
      ],
      kind: 'unconditional',
    },
    {
      id: 'quadform-neg2-bottleneck-certificates',
      title: 'Pure-Kernel 3^4 * 5^6 Bottleneck Prefix Certificates',
      whatItSays:
        'All 13 audited bottleneck prefixes extending 3^4 * 5^6 (m_0 = 1125) are certified by pure-kernel decide checks: 4 prefixes yield sharp CRT lower bounds (for m_0 in {1125, 19125, 46125, 784125}), 2 prefixes are refuted unconditionally by coprimality obstructions (m_0 in {7875, 34875}), and 7 single-prime extensions are refuted by mod-8 obstructions.',
      proofIntuition:
        'Each QuadFormNeg2Cert packages exact prime factorizations of m_0 and D = sigma(m_0^2) with Pocklington-verified prime witnesses, CRT square-root residues of -2 modulo D, or an explicit coprimality / mod-8 obstruction witness verified inside the Lean 4 kernel.',
      whyItMatters:
        'Demonstrates end-to-end pure-kernel certification on the hardest 3^4 * 5^6 bottleneck prefixes, pushing exact-prefix lower bounds up to 7.337 x 10^33 while refuting incompatible extensions outright.',
      mathTex: String.raw`m_0 \in \{7875, 34875\} \implies \bot, \qquad m_0 = 784125 \implies N > 7.336 \times 10^{33}`,
      mathLabel: 'Pure-kernel bottleneck prefix lower bounds and refutations for 3^4 * 5^6 extensions',
      theorems: [
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_1125',
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_19125',
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_46125',
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.qpn_lower_bound_prefix_784125',
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.no_qpn_exact_prefix_7875',
        'UALBF.Certificate.QuadFormNeg2BottleneckCerts.no_qpn_exact_prefix_34875',
        'UALBF.QPN.MultiplicityBounds.qpn_div15_small_prime_valuation_bump',
        'UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_15_of_small_prime',
      ],
      kind: 'unconditional',
    },
  ],
};
