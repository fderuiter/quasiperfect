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
      id: 'abc-cattaneo-primorial-frontiers-and-k-thresholds',
      title: 'Conditional Cattaneo Primorial Smoothness Frontiers & Explicit K-Thresholds',
      whatItSays:
        'Composing the Cattaneo mod-8 primorial radical bound with proven analytical lower bounds under the {{bound:conjecture_name}} gives P^+(2N+1) >= 83 unconditionally (epsilon = 1/10, K = 1), P^+(2N+1) >= 113 for gcd(N, 3) = 1 (epsilon = 1/100, K = 1), and P^+(2N+1) >= 313 for gcd(N, 15) = 1 (epsilon = 1/100, K = 1), and rules out 4-full quasiperfect numbers with squarefull sigma(N) for 0 < K <= 261821 (epsilon = 1/10) and 0 < K <= 926 (epsilon = 1/5), as well as (1, 1/3)-powerful quasiperfect numbers for 0 < K <= 340 (epsilon = 1/10).',
      proofIntuition:
        'Replacing the loose Chebyshev 4^P bound with the exact Cattaneo mod-8 primorial (over primes q = 1, 3 mod 8) tightens rad(2N+1) by over 3x in log-scale. Pairing the parameterized ABC composition lemmas with the proven analytical lower bounds discharges each frontier and K-threshold via cleared-integer kernel arithmetic.',
      whyItMatters:
        'Connects the conditional ABC library directly to live proven analytical floors, replacing qualitative finiteness statements with concrete kernel-verified smoothness frontiers and explicit K-thresholds while keeping every theorem strictly conjectural.',
      mathTex: String.raw`\text{ABC}\!\left(\tfrac{1}{100}, 1\right) \land \gcd(N, 15) = 1 \implies P^+(2N+1) \ge 313`,
      mathLabel: 'Conditional Cattaneo primorial smoothness frontier for coprime-15 quasiperfect numbers',
      theorems: [
        'UALBF.QPN.ABCBridge.qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound_excluding',
        'UALBF.QPN.ABCBridge.qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313',
        'UALBF.QPN.ABCBridge.qpn_abc_unconditional_largestPrimeFactor_sigma_ge_83',
        'UALBF.QPN.ABCBridge.qpn_abc_unconditional_largestPrimeFactor_sigma_ge_73',
        'UALBF.QPN.ABCBridge.qpn_abc_coprime_3_largestPrimeFactor_sigma_ge_113',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_not_exists_eps_1_10',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_not_exists_eps_1_5',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_1_1_3_not_exists_eps_1_10',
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
