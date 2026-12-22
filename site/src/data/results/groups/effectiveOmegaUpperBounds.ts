import type { NarrativeGroup } from '../types';

export const effectiveOmegaUpperBoundsGroup: NarrativeGroup = {
  id: 'effective-omega-upper-bounds',
  title: 'Effective Upper Bounds & Finiteness by omega(N)',
  subtitle: 'Nielsen-sharp doubly exponential upper bounds on N and omegaCeiling verifier pruning',
  summary:
    'Constructive finiteness theorems in Quasiperfect/UpperBoundByOmega.lean proving strict N < omegaUpperBound(k) with an explicit Nielsen-sharp formula and direct integration into the pure-kernel omegaCeiling verifier rule.',
  kind: 'unconditional',
  entries: [
    {
      id: 'effective-upper-bound-by-omega',
      title: 'Nielsen-Sharp Strict Upper Bound N < omegaUpperBound(k) & Finiteness',
      whatItSays:
        'For any quasiperfect number N with omega(N) = k (or omega(N) <= k), N satisfies the strict inequality N < omegaUpperBound(k), where omegaUpperBound(k) = 2^(4^k) for 1 <= k <= 8 ({{bound:omega_upper_k7_digits}} decimal digits at k = 7 and {{bound:omega_upper_k8_digits}} decimal digits at k = 8) and omegaUpperBound(k) = (4k)^(2^(2k-1)) for k >= 9. Consequently, {N : IsQuasiperfect N and omega(N) <= k} is finite for every k.',
      proofIntuition:
        'Pairing the universal p_i-adic cofactor identity with a gap-preserving Nielsen-Sylvester (U, V, W) induction on Euler-product abundancy representations bounds each successive prime factor by a squaring recurrence, yielding the exact closed-form 2^(4^k) ceiling for k <= 8 and (4k)^(2^(2k-1)) for k >= 9.',
      whyItMatters:
        'Replaces asymptotic existence with a sharp, computable strict ceiling verified inside Lean 4, proving that each fixed-omega slice (such as omega(N) = {{bound:omega_hagis1982}}) is decidable by a finite certificate.',
      mathTex: String.raw`\omega(N) \le k \implies N < \operatorname{omegaUpperBound}(k) = \begin{cases} 2^{4^k} & (1 \le k \le 8), \\ (4k)^{2^{2k-1}} & (k \ge 9) \end{cases}`,
      mathLabel: 'Nielsen-sharp strict upper bound on quasiperfect numbers with bounded omega(N)',
      theorems: [
        'UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_small',
        'UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_large',
        'UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_by_omega',
        'UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_of_omega_le',
        'UALBF.QPN.UpperBoundByOmega.qpn_finite_of_omega_le',
      ],
      boundRefs: [
        { key: 'omega_upper_k7_digits', label: 'k = 7 ceiling digits (2^(4^7))' },
        { key: 'omega_upper_k8_digits', label: 'k = 8 ceiling digits (2^(4^8))' },
      ],
      kind: 'unconditional',
    },
    {
      id: 'omega-ceiling-verifier-integration',
      title: 'Kernel omegaCeiling Branch-Closing Rule',
      whatItSays:
        'Any certificate branch with omega(N) <= k and a proven lower bound L <= N (or forced divisor ctx.forcedDiv >= omegaUpperBound(k)) closes immediately with False. Both the Div3Omega8 verifier (Quasiperfect/Kernel/Div3Omega8Verifier/Leaves.lean) and the bounded proof-tree verifier (Quasiperfect/Kernel/Soundness/LeafAbundancy.lean) wire this strict ceiling directly into the omegaCeiling leaf rule.',
      proofIntuition:
        'Because omegaUpperBound(k) is definitionally equal to the pure-Init kernel function omegaUpperBoundCore(k), a reflective leaf check omegaUpperBoundCore(k) <= L contradicts N < omegaUpperBound(k) in a single integer comparison.',
      whyItMatters:
        'Turns the abstract finiteness theorem into an executable, pure-kernel branch-closing tactic that prunes deep exponent towers inside sharded refutation certificates.',
      mathTex: String.raw`\omega(N) \le k \;\land\; \operatorname{omegaUpperBound}(k) \le L \le N \implies \bot`,
      mathLabel: 'Soundness of the omegaCeiling branch-closing rule in pure-kernel verifiers',
      theorems: [
        'UALBF.QPN.UpperBoundByOmega.qpn_omega_branch_close',
        'UALBF.QPN.UpperBoundByOmega.qpn_ctx_omega_branch_close',
        'UALBF.Certificate.Soundness.checkLeaf_omegaCeiling_sound',
      ],
      kind: 'unconditional',
    },
  ],
};
