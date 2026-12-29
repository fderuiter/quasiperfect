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
      title: 'Conditional ABC Radical Bounds, Cattaneo Primorial Frontiers & Explicit K-Thresholds',
      whatItSays:
        'Assuming the {{bound:conjecture_name}} with parameters (epsilon, K), any quasiperfect number N satisfies a radical lower bound on sigma(N), any (alpha, beta)-powerful N with (1 + epsilon)(alpha + 2*beta) < 2 satisfies an effective ceiling and finiteness, local prime-power squarefull sigma(p^(2e)) bounds hold up to epsilon < 1/4 (with unique hit (3, 2) in p <= 46, e <= 3 at epsilon = 1/10, K = 10), k-full sigma(N) (k >= 3) is finite for epsilon < (k - 2)/(k + 2), and 4-full N satisfy a power-law lower bound on the squarefree core s of 2N + 1 = s*y^2 for epsilon < 1/3. Composing with proven analytical floors gives P^+(2N+1) >= 83 unconditionally (epsilon = 1/10, K = 1), >= 113 for gcd(N, 3) = 1, and >= 313 for gcd(N, 15) = 1 (epsilon = 1/100, K = 1); rules out 4-full squarefull-sigma QPNs for K <= 261821 (epsilon = 1/10) and K <= 926 (epsilon = 1/5), 3-full sigma(N) for K <= 340 unconditionally, K <= 2760 (gcd(N, 3) = 1), and K <= 5944787848 (gcd(N, 15) = 1), and 4-full sigma(N) for K <= 316802 (epsilon = 1/10); and forces s >= 7094461917 for 4-full N at epsilon = 1/10, K = 1.',
      proofIntuition:
        'Applying the global ABC triple (2m^2, 1, 2m^2 + 1) and local triple ((p - 1)*sigma(p^(2e)), 1, p^(2e+1)) with exact natRootFloor extraction sharpens local ceilings to epsilon < 1/4 and yields (1, 1/k)-powerful and squarefree-core inequalities. Pairing the Cattaneo mod-8 primorial and parameterized composition lemmas with live analytical floors discharges every frontier, K-threshold, and core bound via cleared-integer kernel arithmetic.',
      whyItMatters:
        'Connects the conditional ABC library directly to proven analytical floors, turning qualitative finiteness into sharp local boxes, k-full non-existence thresholds, squarefree-core power laws, and smoothness frontiers while keeping the unproven hypothesis explicitly parameterized in every theorem signature.',
      mathTex: String.raw`\text{ABC}(\varepsilon, K) \implies (\alpha, \beta)\text{-powerful \& } k\text{-full } \sigma(N) \text{ bounds}, \quad P^+(2N+1) \ge 313 \; (\gcd(N, 15) = 1), \quad \text{unique local hit } (3, 2) \; (\varepsilon = \tfrac{1}{10},\, K = 10)`,
      mathLabel:
        'Conditional ABC sharp local box, k-full K-thresholds, squarefree-core bounds, and Cattaneo primorial frontiers',
      theorems: [
        'UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_kfull_sigma_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefree_core_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313',
        'UALBF.QPN.ABCBridge.qpn_abc_coprime_15_three_full_sigma_not_exists_eps_1_10',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_not_exists_eps_1_10',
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
