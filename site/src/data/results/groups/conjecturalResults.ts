import type { NarrativeGroup } from '../types';

export const conjecturalResultsGroup: NarrativeGroup = {
  id: 'conjectural-conditional-results',
  title: 'Conjectural & Conditional Results (Isolated)',
  subtitle: 'Theorems parameterized explicitly by unproven hypotheses—never used for unconditional claims',
  summary:
    'Every theorem in this section carries the @[ualbf_conjectural_theorem] tag in Lean 4. Each proof is machine-checked relative to its explicit hypothesis parameter (such as the {{bound:conjecture_name}} or a conditional stem hypothesis) and is strictly quarantined from all unconditional results.',
  kind: 'conjectural',
  entries: [
    {
      id: 'abc-radical-and-powerful-finiteness',
      title: 'Conditional ABC Radical Bounds & Powerful-QPN Finiteness',
      whatItSays:
        'Assuming the {{bound:conjecture_name}} with parameters (epsilon, K), any quasiperfect number N satisfies a radical lower bound on sigma(N), any (alpha, beta)-powerful quasiperfect number with (1 + epsilon)(alpha + 2*beta) < 2 satisfies an effective upper bound and finiteness, and there are only finitely many 4-full quasiperfect numbers with squarefull sigma(N).',
      proofIntuition:
        'Applying the ABC triple (2m^2, 1, 2m^2 + 1) to N = m^2 and sigma(N) = 2m^2 + 1 bounds 2m^2 + 1 by K * rad(2 * m * sigma(N))^(1 + epsilon). Clearing rational denominators and extracting exact integer roots via natRootFloor produces an effective conditional ceiling.',
      whyItMatters:
        'Demonstrates how a standard open conjecture in Diophantine geometry interacts with the quasiperfect equation while keeping the unproven hypothesis explicitly parameterized in the theorem signature.',
      mathTex: String.raw`\text{ABC}(\varepsilon, K) \implies \text{only finitely many } (\alpha, \beta)\text{-powerful QPNs with } (1+\varepsilon)(\alpha + 2\beta) < 2`,
      mathLabel: 'Conditional finiteness of alpha-beta-powerful quasiperfect numbers under ABC',
      theorems: [
        'UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_effective_ceiling',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_finiteness',
      ],
      boundRefs: [{ key: 'conjecture_name', label: 'Explicit hypothesis family' }],
      kind: 'conjectural',
    },
    {
      id: 'conditional-div3-omega8-verifier',
      title: 'Conditional 7-Prime Refutation Verifier (Under Stem Hypothesis)',
      whatItSays:
        'Under the explicit side hypothesis ¬FermatStemHighExp(N), acceptance by checkDiv3Omega8Conditional implies no 3-divisible quasiperfect number with omega(N) = {{bound:omega_hagis1982}} satisfies that hypothesis.',
      proofIntuition:
        'Extends the unconditional Div3Omega8 partition checker with an extra conditional leaf rule gated on ¬FermatStemHighExp(N), kept strictly separate from checkDiv3Omega8_sound.',
      whyItMatters:
        'Allows experimental refutation trees for high-exponent Fermat stems to be checked cleanly in Lean 4 without ever contaminating unconditional theorem claims.',
      mathTex: String.raw`\operatorname{checkDiv3Omega8Conditional}(\text{root}, \text{specs}, \text{shards}) = \mathrm{true} \implies \forall N,\; \neg\operatorname{FermatStemHighExp}(N) \to \omega(N) \ne {{bound:omega_hagis1982}}`,
      mathLabel: 'Conditional 7-prime refutation soundness under non-high-exponent stem hypothesis',
      theorems: ['UALBF.QPN.Div3Omega8.checkDiv3Omega8_conditional_sound'],
      kind: 'conjectural',
    },
  ],
};
