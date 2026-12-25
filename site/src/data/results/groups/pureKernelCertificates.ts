import type { NarrativeGroup } from '../types';

export const pureKernelCertificatesGroup: NarrativeGroup = {
  id: 'pure-kernel-certificates',
  title: 'Pure-Kernel Certificate Verifiers & TCB Soundness',
  subtitle: 'Reflective Lean 4 soundness theorems keeping external search generators outside the TCB',
  summary:
    'Kernel-verified soundness theorems in Quasiperfect/Kernel/ and NumberTheory/ that accept externally generated proof trees, primality certificates, and sharded 7-prime refutations only after pure-kernel checking.',
  kind: 'unconditional',
  entries: [
    {
      id: 'proof-tree-and-sharded-soundness',
      title: 'Bounded Proof-Tree & Sharded Certificate Soundness',
      whatItSays:
        'If the pure-kernel checker checkCert (or compositional sharded checker checkShardedCert) returns true for a bound B, then no quasiperfect number N <= B exists. Current highest verified sharded certificate bound: 10^{{bound:highest_sharded_cert_log10}}.',
      proofIntuition:
        'Each leaf of a certificate tree must justify pruning via a formally proven mathematical obstruction (abundancy overflow, starvation, mod-8 infeasibility, or prime-power exhaustion). Structural induction over the tree lifts local leaf soundness to global non-existence up to B.',
      whyItMatters:
        'Any bug in an untrusted search generator or certificate emitter can only cause verification to fail; it can never forge a false theorem, keeping the Trusted Computing Base strictly inside Lean 4.',
      mathTex: String.raw`\operatorname{checkShardedCert}(\text{root}, B) = \mathrm{true} \implies \forall N \le B,\; \neg \operatorname{IsQuasiperfect}(N)`,
      mathLabel: 'Soundness of sharded proof-tree certificate verification',
      theorems: ['UALBF.Certificate.Soundness.checkCert_sound', 'UALBF.Certificate.Soundness.checkShardedCert_sound'],
      boundRefs: [{ key: 'highest_sharded_cert_log10', label: 'Highest verified sharded certificate log10 bound' }],
      kind: 'unconditional',
    },
    {
      id: 'witness-and-pocklington-soundness',
      title: 'Primality & Compositeness Witness Soundness',
      whatItSays:
        'Verified Pocklington-Lehmer primality certificates and explicit factor compositeness witnesses are sound inside the Lean 4 kernel without relying on unverified probabilistic primality tests.',
      proofIntuition:
        'A compositeness witness supplies an explicit non-trivial factor checked by exact multiplication; a primality witness supplies a Pocklington-style witness base and factored partial divisor of p - 1 checked by modular exponentiation inside Lean.',
      whyItMatters:
        'Eliminates probabilistic Miller-Rabin assumptions from the Trusted Computing Base when verifying prime factors of sigma(p^(2e)) during certificate replay.',
      mathTex: String.raw`\operatorname{checkPrimalityCert}(p, w) = \mathrm{true} \implies \operatorname{Nat.Prime}(p)`,
      mathLabel: 'Soundness of kernel-checked primality witnesses',
      theorems: [
        'UALBF.Certificate.WitnessSoundness.checkPrimalityCert_sound',
        'UALBF.Certificate.WitnessSoundness.checkCompositenessWitness_sound',
        'NumberTheory.Arithmetic.lemma_pocklington_certificate',
      ],
      kind: 'unconditional',
    },
    {
      id: 'div3-omega8-verifier-soundness',
      title: 'Unconditional 3-Divisible 7-Prime Refutation Verifier',
      whatItSays:
        'If the pure-kernel verifier checkDiv3Omega8 accepts a root skeleton and all referenced shard trees, then no quasiperfect number N divisible by 3 can have omega(N) = {{bound:omega_hagis1982}}.',
      proofIntuition:
        'Partition states track chosen prime factors, lower bounds on exponents, and remaining abundancy budgets. Every branch either splits on the next admissible prime or closes via a verified leaf rule (abundancy ceiling, starvation, mod-8 obstruction, or forced minimum exponent).',
      whyItMatters:
        'Provides the machine-checked verification kernel needed to attack the remaining omega(N) = {{bound:omega_hagis1982}} case with sharded certificates audited exclusively under standard Lean axioms.',
      mathTex: String.raw`\operatorname{checkDiv3Omega8}(\text{root}, \text{specs}, \text{shards}) = \mathrm{true} \implies \forall N,\; \operatorname{IsQuasiperfect}(N) \to 3 \mid N \to \omega(N) \ne {{bound:omega_hagis1982}}`,
      mathLabel: 'Soundness of the unconditional 3-divisible 7-prime refutation verifier',
      theorems: ['UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound'],
      kind: 'unconditional',
    },
    {
      id: 'farkas-dual-lp-frontier-soundness',
      title: 'Pure-Kernel Farkas-Dual LP Discharging & Frontier Bounds',
      whatItSays:
        'If the pure-kernel checker checkQPNFarkasCert accepts a prime basis B, typed QPN linear constraints R (abundancy, cardinality, unit bounds, pairwise cyclotomic exclusions, and discharging cuts), and non-negative rational dual multipliers y, then no quasiperfect number N satisfies those constraints. This yields single-certificate proofs of omega(N) >= 9 when 5, 7, 11, 13 do not divide N, omega(N) >= 9 when 3 does not divide N and not (5 | N and 7 | N), and omega(N) >= 15 when gcd(N, 15) = 1.',
      proofIntuition:
        'Using 9-digit lower bounds on log 2 and tight Padé rational upper bounds on log(p / (p - 1)), every justified QPN row reduces to a real linear inequality satisfied by the prime-factor indicator vector of N. Taking the y-weighted non-negative linear combination produces a strict rational contradiction checked directly by pure-kernel decide.',
      whyItMatters:
        'Compresses deep branch-and-bound prime-factor refutations into compact, auditable exact-rational dual certificates produced outside the Trusted Computing Base and verified inside Lean 4 under standard axioms alone.',
      mathTex: String.raw`\operatorname{checkQPNFarkasCert}(B, R, y) = \mathrm{true} \implies \neg \operatorname{IsQuasiperfect}(N)`,
      mathLabel: 'Soundness of pure-kernel Farkas-dual LP certificates for quasiperfect numbers',
      theorems: [
        'UALBF.Certificate.FarkasLP.qpn_general_farkas_sound',
        'UALBF.QPN.FarkasFrontier.farkas_div3_tail_omega_ge_9',
        'UALBF.QPN.FarkasFrontier.farkas_coprime3_pair_excl_omega_ge_9',
        'UALBF.QPN.FarkasFrontier.coprime3PairExclOmega9_not_qpn',
        'UALBF.QPN.FarkasFrontierCert.farkas_coprime15_omega_ge_15',
      ],
      kind: 'unconditional',
    },
  ],
};
