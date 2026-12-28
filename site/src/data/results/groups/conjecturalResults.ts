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
        'Assuming the {{bound:conjecture_name}} with parameters (epsilon, K), any quasiperfect number N satisfies a radical lower bound on sigma(N), any (alpha, beta)-powerful quasiperfect number with (1 + epsilon)(alpha + 2*beta) < 2 satisfies an effective ceiling and finiteness, and there are only finitely many 4-full quasiperfect numbers with squarefull sigma(N). Composing the Cattaneo mod-8 primorial bound with proven analytical lower bounds gives P^+(2N+1) >= 83 unconditionally (epsilon = 1/10, K = 1), P^+(2N+1) >= 113 for gcd(N, 3) = 1 (epsilon = 1/100, K = 1), and P^+(2N+1) >= 313 for gcd(N, 15) = 1 (epsilon = 1/100, K = 1), and rules out 4-full QPNs with squarefull sigma(N) for 0 < K <= 261821 (epsilon = 1/10) and 0 < K <= 926 (epsilon = 1/5), as well as (1, 1/3)-powerful QPNs for 0 < K <= 340 (epsilon = 1/10).',
      proofIntuition:
        'Applying the ABC triple (2m^2, 1, 2m^2 + 1) to N = m^2 and sigma(N) = 2m^2 + 1 bounds 2m^2 + 1 by K * rad(2 * m * sigma(N))^(1 + epsilon). Replacing the loose Chebyshev 4^P bound with the exact Cattaneo mod-8 primorial (primes q = 1, 3 mod 8) tightens rad(2N+1) by over 3x in log-scale, and pairing the parameterized composition lemmas with live proven analytical floors discharges each frontier and K-threshold via cleared-integer kernel arithmetic.',
      whyItMatters:
        'Connects the conditional ABC library directly to proven analytical floors, turning qualitative finiteness into concrete kernel-verified smoothness frontiers and explicit K-thresholds while keeping the unproven hypothesis explicitly parameterized in every theorem signature.',
      mathTex: String.raw`\text{ABC}(\varepsilon, K) \implies \text{effective } (\alpha, \beta)\text{-powerful ceilings, } K\text{-thresholds, and } P^+(2N+1) \ge 313 \;\; (\gcd(N, 15) = 1)`,
      mathLabel: 'Conditional ABC powerful ceilings, K-thresholds, and Cattaneo primorial smoothness frontiers',
      theorems: [
        'UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_powerful_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_finiteness',
        'UALBF.QPN.ABCBridge.qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound',
        'UALBF.QPN.ABCBridge.qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313',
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
