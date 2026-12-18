import type { NarrativeGroup } from '../types';

export const effectiveOmegaUpperBoundsGroup: NarrativeGroup = {
  id: 'effective-omega-upper-bounds',
  title: 'Effective Upper Bounds & Finiteness by omega(N)',
  subtitle: 'Explicit upper bounds on N given a fixed bound on the number of distinct prime factors',
  summary:
    'Constructive finiteness theorems in Quasiperfect/UpperBoundByOmega.lean proving that for every fixed k, only finitely many quasiperfect numbers can have at most k distinct prime factors.',
  kind: 'unconditional',
  entries: [
    {
      id: 'effective-upper-bound-by-omega',
      title: 'Explicit Upper Bound & Finiteness for Bounded omega(N)',
      whatItSays:
        'For any quasiperfect number N with omega(N) = k (or omega(N) <= k), N is bounded above by an explicit computable function omegaUpperBound(k), and the set {N : IsQuasiperfect N and omega(N) <= k} is finite.',
      proofIntuition:
        'Using the Sylvester-type inductive bounding method on Egyptian-fraction abundancy representations, the smallest remaining prime factor at each step is bounded above by a doubly-exponential function of the remaining abundancy gap, yielding an explicit ceiling on N once omega(N) <= k is fixed.',
      whyItMatters:
        'This formalizes the classical finiteness principle for fixed omega(N) constructively in Lean 4, proving that each fixed-omega slice (such as omega(N) = {{bound:omega_hagis1982}}) is in principle decidable by a finite certificate.',
      mathTex: String.raw`\omega(N) \le k \implies N \le \operatorname{omegaUpperBound}(k), \qquad \{N : \operatorname{IsQuasiperfect}(N) \land \omega(N) \le k\} \text{ is finite}`,
      mathLabel: 'Effective upper bound and finiteness of quasiperfect numbers with bounded omega(N)',
      theorems: [
        'UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_by_omega',
        'UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_of_omega_le',
        'UALBF.QPN.UpperBoundByOmega.qpn_finite_of_omega_le',
      ],
      kind: 'unconditional',
    },
  ],
};
