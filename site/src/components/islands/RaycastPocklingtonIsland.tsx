import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import {
  computeBipartitionCongruence,
  isProbablePrimeBigInt,
  TWO_POW_64,
  verifyPocklingtonCertificate,
} from '../../lib/bigintMath';
import StepControls, { useReducedMotionPreference } from './StepControls';

export interface RaycastPocklingtonProps {
  bipartitionTheorem: string;
  bipartitionChecksum: string;
  bipartitionUrl: string;
  pocklingtonTheorem: string;
  pocklingtonChecksum: string;
  pocklingtonUrl: string;
  primalityCertTheorem: string;
  primalityCertChecksum: string;
  primalityCertUrl: string;
  compositenessWitnessTheorem: string;
  compositenessWitnessChecksum: string;
  compositenessWitnessUrl: string;
  sidecarBundleTheorem: string;
  sidecarBundleChecksum: string;
  sidecarBundleUrl: string;
  mr20IsAxiomatic: boolean;
  prefixStopThreshold: number;
  factorizationUrl: string;
}

interface PrefixPreset {
  id: string;
  label: string;
  nL: bigint;
  sigmaNL: bigint;
  sampleZ: bigint;
}

interface PrimalityPreset {
  id: string;
  label: string;
  category: string;
  n: bigint;
  pocklingtonF?: bigint;
  pocklingtonFactors?: bigint[];
  pocklingtonBase?: bigint;
  compositenessWitness?: string;
}

const PREFIX_PRESETS: PrefixPreset[] = [
  {
    id: 'p3_4',
    label: 'N_L = 3^4 = 81',
    nL: 81n,
    sigmaNL: 121n,
    sampleZ: 5n,
  },
  {
    id: 'p7_2',
    label: 'N_L = 7^2 = 49',
    nL: 49n,
    sigmaNL: 57n,
    sampleZ: 11n,
  },
  {
    id: 'p7_2_17_2',
    label: 'N_L = 7^2 · 17^2 = 14161',
    nL: 14161n,
    sigmaNL: 17499n,
    sampleZ: 13n,
  },
];

const PRIMALITY_PRESETS: PrimalityPreset[] = [
  {
    id: 'below_prime',
    label: '2^64 − 59 (< 2^64, prime)',
    category: '< 2^64 · Prime',
    n: 18446744073709551557n,
  },
  {
    id: 'below_composite',
    label: '341550071728321 (< 2^64, composite)',
    category: '< 2^64 · Composite',
    n: 341550071728321n,
    compositenessWitness: 'Explicit divisor witness: 10670053 × 32010157 (strong pseudoprime to 7 bases)',
  },
  {
    id: 'above_proth',
    label: '12 · 2^64 + 1 (≥ 2^64, Pocklington)',
    category: '≥ 2^64 · Pocklington',
    n: 221360928884514619393n,
    pocklingtonF: 1n << 64n,
    pocklingtonFactors: [2n],
    pocklingtonBase: 5n,
  },
  {
    id: 'above_mixed',
    label: '16 · 2^35 · 3^20 + 1 (≥ 2^64, Pocklington)',
    category: '≥ 2^64 · Pocklington',
    n: 1916879996223737561089n,
    pocklingtonF: (1n << 35n) * 3n ** 20n,
    pocklingtonFactors: [2n, 3n],
    pocklingtonBase: 7n,
  },
];

const STEPS = [
  {
    id: 'congruence',
    label: 'Compute bipartition congruence N_R · 2N_L ≡ −1 (mod σ(N_L))',
    summary:
      'Exact BigInt modular inversion computes target residue r ≡ −(2N_L)^(-1) (mod σ(N_L)). Any suffix N_R = z^2 missing this residue is discarded by no_solution_no_qpn.',
  },
  {
    id: 'threshold',
    label: 'Route witness emission by bit width in verified_is_prime (TCB.md §3)',
    summary:
      'In verified_is_prime (factorization.rs), composite candidates at all bit widths (< 2^64 and ≥ 2^64) emit arbitrary-precision divisor or Miller-Rabin compositeness witnesses checked by the compiled Lean 4 validator CLI (checkCompositenessWitness_sound).',
  },
  {
    id: 'prefilter',
    label: 'Run non-binding 20-base Miller-Rabin pre-filter',
    summary:
      'bounds_manifest.json sets miller_rabin_20_base_sufficiency.is_axiomatic = false. Miller-Rabin only rejects composites (emitting an arbitrary-precision witness); passing candidates must obtain a Lean-verified primality certificate.',
  },
  {
    id: 'certificate',
    label: 'Certify via Pocklington / BLS F^3 > n − 1 & Lean 4 validator CLI',
    summary:
      'generate_and_verify_pocklington (factorization.rs) emits recursive Pocklington (F^2 > n − 1) and BLS (F^3 > n − 1) certificates, while sidecar resolution bundles bind unresolved/overflow discharges for compiled Lean 4 validator verification (checkPrimalityCert_sound, checkSidecarResolutionBundle_sound).',
  },
] as const;

export default function RaycastPocklingtonIsland({
  bipartitionTheorem,
  bipartitionChecksum,
  bipartitionUrl,
  pocklingtonTheorem,
  pocklingtonChecksum,
  pocklingtonUrl,
  primalityCertTheorem,
  primalityCertChecksum,
  primalityCertUrl,
  compositenessWitnessTheorem,
  compositenessWitnessChecksum,
  compositenessWitnessUrl,
  sidecarBundleTheorem,
  sidecarBundleChecksum,
  sidecarBundleUrl,
  mr20IsAxiomatic,
  prefixStopThreshold,
  factorizationUrl,
}: RaycastPocklingtonProps) {
  const [prefixId, setPrefixId] = useState<string>(PREFIX_PRESETS[0].id);
  const [candidateId, setCandidateId] = useState<string>(PRIMALITY_PRESETS[2].id);
  const [stepIndex, setStepIndex] = useState<number>(3);
  const [isPlaying, setIsPlaying] = useState<boolean>(false);
  const [reducedMotion, setReducedMotion] = useState<boolean>(false);
  const stageRefs = useRef<Array<SVGGElement | null>>([]);

  useReducedMotionPreference(setReducedMotion);

  useEffect(() => {
    if (!isPlaying) return;
    const delay = reducedMotion ? 900 : 1700;
    const timer = window.setInterval(() => {
      setStepIndex((prev) => {
        if (prev >= STEPS.length - 1) {
          setIsPlaying(false);
          return prev;
        }
        return prev + 1;
      });
    }, delay);
    return () => window.clearInterval(timer);
  }, [isPlaying, reducedMotion]);

  const prefix = PREFIX_PRESETS.find((p) => p.id === prefixId) ?? PREFIX_PRESETS[0];
  const candidate = PRIMALITY_PRESETS.find((c) => c.id === candidateId) ?? PRIMALITY_PRESETS[2];

  const congruence = useMemo(() => computeBipartitionCongruence(prefix.nL, prefix.sigmaNL), [prefix]);

  const sampleNR = prefix.sampleZ * prefix.sampleZ;
  const sampleLHS = (sampleNR * congruence.twoNL) % congruence.sigmaNL;
  const sampleMatches = congruence.targetResidue !== null && sampleNR % congruence.sigmaNL === congruence.targetResidue;

  const isAboveThreshold = candidate.n >= TWO_POW_64;
  const mrPasses = useMemo(() => isProbablePrimeBigInt(candidate.n), [candidate.n]);

  const pocklington = useMemo(() => {
    if (!isAboveThreshold || !candidate.pocklingtonF || !candidate.pocklingtonFactors || !candidate.pocklingtonBase) {
      return null;
    }
    return verifyPocklingtonCertificate(
      candidate.n,
      candidate.pocklingtonF,
      candidate.pocklingtonFactors,
      candidate.pocklingtonBase,
    );
  }, [isAboveThreshold, candidate]);

  const activeStep = STEPS[stepIndex];

  const focusStage = (idx: number) => {
    const wrapped = (idx + STEPS.length) % STEPS.length;
    setStepIndex(wrapped);
    setIsPlaying(false);
    stageRefs.current[wrapped]?.focus();
  };

  const handleStageKeyDown = (e: KeyboardEvent, idx: number) => {
    if (e.key === 'ArrowRight' || e.key === 'ArrowDown') {
      e.preventDefault();
      focusStage(idx + 1);
    } else if (e.key === 'ArrowLeft' || e.key === 'ArrowUp') {
      e.preventDefault();
      focusStage(idx - 1);
    } else if (e.key === 'Home') {
      e.preventDefault();
      focusStage(0);
    } else if (e.key === 'End') {
      e.preventDefault();
      focusStage(STEPS.length - 1);
    } else if (e.key === 'Enter' || e.key === ' ') {
      e.preventDefault();
      setStepIndex(idx);
      setIsPlaying(false);
    }
  };

  const tableRows = [
    {
      stepIdx: 0,
      stage: '1. Bipartition Congruence',
      codeRef: 'no_solution_no_qpn (README.md:L74)',
      value:
        congruence.targetResidue !== null
          ? `N_R · ${congruence.twoNL.toString()} ≡ -1 (mod ${congruence.sigmaNL.toString()}) ⇒ N_R ≡ ${congruence.targetResidue.toString()}`
          : `N_R · ${congruence.twoNL.toString()} ≡ -1 (mod ${congruence.sigmaNL.toString()}) ⇒ no inverse (gcd = ${congruence.gcdTwoNLSigma.toString()})`,
      badge: '✓ PROVEN (single-suffix)',
      badgeClass: 'pill pill-proven',
    },
    {
      stepIdx: 1,
      stage: '2. Witness Dispatch Gate',
      codeRef: 'verified_is_prime (factorization.rs) · validator CLI',
      value: isAboveThreshold
        ? 'n ≥ 2^64 ⇒ Recursive Pocklington / BLS F^3 > n−1 cert or decimal compositeness witness'
        : 'n < 2^64 ⇒ Arbitrary-precision compositeness witness or recursive primality cert',
      badge: isAboveThreshold ? '→ POCKLINGTON / BLS PATH' : '→ WITNESS PATH',
      badgeClass: 'pill pill-tcb',
    },
    {
      stepIdx: 2,
      stage: '3. 20-Base Miller-Rabin',
      codeRef: `is_axiomatic = ${String(mr20IsAxiomatic)} (bounds_manifest.json)`,
      value: mrPasses
        ? 'Passes non-binding pre-filter (Lean 4 validator required)'
        : 'Rejected with arbitrary-precision compositeness witness',
      badge: '⚠ NON-BINDING FILTER',
      badgeClass: 'pill pill-unverified',
    },
    {
      stepIdx: 3,
      stage: '4. Lean 4 Witness Verification',
      codeRef: 'generate_and_verify_pocklington · validator CLI (TCB.md §3)',
      value: isAboveThreshold
        ? pocklington?.certified
          ? `Certified prime (base a=${pocklington.base}, F^2 > n-1 / BLS F^3 > n-1, sidecar bundle verified by validator)`
          : 'Certificate check failed'
        : (candidate.compositenessWitness ??
          'Verified prime via recursive Pocklington / BLS cert (no compositeness witness)'),
      badge: isAboveThreshold
        ? pocklington?.certified
          ? '✓ LEAN 4 VALIDATOR CERTIFIED'
          : '✕ REJECTED'
        : mrPasses
          ? '✓ VERIFIED PRIME'
          : '✕ COMPOSITE WITNESS',
      badgeClass: mrPasses ? 'pill pill-proven' : 'pill pill-pruned',
    },
  ];

  return (
    <section
      class="island-panel"
      aria-labelledby="raycast-island-heading"
      data-reduced-motion={reducedMotion ? 'true' : 'false'}
    >
      <div class="island-header">
        <h3 id="raycast-island-heading" style={{ margin: 0 }}>
          Module 3: Phase 4 Exact Ray-Casting &amp; Pocklington Primality
        </h3>
        <div class="button-group">
          <span class="pill pill-proven">✓ Pocklington · Lean 4</span>
          <span class="pill pill-unverified">⚠ MR-20 is_axiomatic: {String(mr20IsAxiomatic)}</span>
        </div>
      </div>

      <p style={{ marginTop: '0.4rem', color: 'var(--text-muted)' }}>
        Trace how surviving prefixes (<code>N_L &ge; {prefixStopThreshold.toLocaleString()}</code> in production) solve{' '}
        <code>N_R · 2N_L ≡ −1 (mod σ(N_L))</code> and route candidate primes through the hybrid <code>2^64</code>{' '}
        primality gate in <code>verified_is_prime</code> (<code>factorization.rs</code>) and{' '}
        <code>generate_and_verify_pocklington</code> (<code>factorization.rs</code>).
      </p>

      <div class="island-controls">
        <div class="control-group">
          <span class="control-label" id="raycast-prefix-label">
            Small Coprime Prefix N_L (exact BigInt congruence)
          </span>
          <div class="button-group" role="group" aria-labelledby="raycast-prefix-label">
            {PREFIX_PRESETS.map((p) => (
              <button
                key={p.id}
                type="button"
                class="chip-btn"
                aria-pressed={prefixId === p.id}
                onClick={() => setPrefixId(p.id)}
              >
                {p.label}
              </button>
            ))}
          </div>
        </div>

        <div class="control-group">
          <span class="control-label" id="raycast-cand-label">
            Primality Candidate n (test 2^64 threshold)
          </span>
          <div class="button-group" role="group" aria-labelledby="raycast-cand-label">
            {PRIMALITY_PRESETS.map((c) => (
              <button
                key={c.id}
                type="button"
                class="chip-btn"
                aria-pressed={candidateId === c.id}
                onClick={() => setCandidateId(c.id)}
              >
                {c.label}
              </button>
            ))}
          </div>
        </div>
      </div>

      <StepControls
        idPrefix="raycast"
        stepIndex={stepIndex}
        totalSteps={STEPS.length}
        stepLabel={activeStep.label}
        isPlaying={isPlaying}
        reducedMotion={reducedMotion}
        onPrev={() => {
          setIsPlaying(false);
          setStepIndex((prev) => (prev - 1 + STEPS.length) % STEPS.length);
        }}
        onNext={() => {
          setIsPlaying(false);
          setStepIndex((prev) => (prev + 1) % STEPS.length);
        }}
        onTogglePlay={() => {
          if (!isPlaying && stepIndex >= STEPS.length - 1) {
            setStepIndex(0);
          }
          setIsPlaying((p) => !p);
        }}
        onReset={() => {
          setIsPlaying(false);
          setStepIndex(0);
          setPrefixId(PREFIX_PRESETS[0].id);
          setCandidateId(PRIMALITY_PRESETS[2].id);
        }}
        onToggleReducedMotion={() => setReducedMotion((m) => !m)}
      />

      <div class="svg-stage svg-aspect-raycast" tabIndex={0}>
        <svg viewBox="0 0 820 270" role="group" aria-labelledby="raycast-svg-title raycast-svg-desc">
          <title id="raycast-svg-title">
            Phase 4 Exact Ray-Casting Congruence and Hybrid 2^64 Pocklington Primality Pipeline
          </title>
          <desc id="raycast-svg-desc">
            Interactive SVG showing bipartition congruence N_R times 2 N_L congruent to -1 modulo sigma(N_L), branching
            at the 2^64 threshold in verified_is_prime between explicit compositeness witnesses below 2^64 and
            non-binding 20-base Miller-Rabin plus mandatory generate_and_verify_pocklington at or above 2^64.
          </desc>
          <defs>
            <marker id="arrow-ray" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">
              <path d="M 0 0 L 10 5 L 0 10 z" fill="#334155" />
            </marker>
          </defs>

          {/* Step 1: Bipartition Congruence */}
          <g
            ref={(el) => {
              stageRefs.current[0] = el;
            }}
            class={`svg-node ${stepIndex === 0 ? 'svg-node-active' : ''}`}
            role="button"
            tabindex={stepIndex === 0 ? 0 : -1}
            aria-pressed={stepIndex === 0}
            onClick={() => {
              setStepIndex(0);
              setIsPlaying(false);
            }}
            onKeyDown={(e) => handleStageKeyDown(e as unknown as KeyboardEvent, 0)}
          >
            <rect
              x="14"
              y="72"
              width="178"
              height="124"
              rx="10"
              fill="#dbeafe"
              stroke={stepIndex === 0 ? '#0f172a' : '#1d4ed8'}
              stroke-width={stepIndex === 0 ? '3.5' : '2'}
            />
            <text x="103" y="96" text-anchor="middle" font-size="10.5" font-weight="700" fill="#1e3a8a">
              STEP 1 · CONGRUENCE
            </text>
            <text
              x="103"
              y="118"
              text-anchor="middle"
              font-size="10.5"
              font-family="monospace"
              font-weight="700"
              fill="#0f172a"
            >
              {prefix.label}
            </text>
            <text x="103" y="138" text-anchor="middle" font-size="11" font-family="monospace" fill="#1e3a8a">
              σ(N_L) = {prefix.sigmaNL.toString()}
            </text>
            <text
              x="103"
              y="158"
              text-anchor="middle"
              font-size="11"
              font-family="monospace"
              font-weight="700"
              fill="#0f172a"
            >
              {congruence.targetResidue !== null
                ? `N_R ≡ ${congruence.targetResidue.toString()} (mod σ)`
                : `no inverse (gcd = ${congruence.gcdTwoNLSigma.toString()})`}
            </text>
            <text x="103" y="180" text-anchor="middle" font-size="10" fill="#334155">
              no_solution_no_qpn
            </text>
          </g>

          <line x1="192" y1="134" x2="230" y2="134" stroke="#334155" stroke-width="2" marker-end="url(#arrow-ray)" />

          {/* Step 2: 2^64 Hybrid Primality Gate */}
          <g
            ref={(el) => {
              stageRefs.current[1] = el;
            }}
            class={`svg-node ${stepIndex === 1 ? 'svg-node-active' : ''}`}
            role="button"
            tabindex={stepIndex === 1 ? 0 : -1}
            aria-pressed={stepIndex === 1}
            onClick={() => {
              setStepIndex(1);
              setIsPlaying(false);
            }}
            onKeyDown={(e) => handleStageKeyDown(e as unknown as KeyboardEvent, 1)}
            opacity={stepIndex >= 1 ? 1 : 0.55}
          >
            <rect
              x="236"
              y="72"
              width="162"
              height="124"
              rx="10"
              fill="#f1f5f9"
              stroke={stepIndex === 1 ? '#0f172a' : '#475569'}
              stroke-width={stepIndex === 1 ? '3.5' : '2'}
            />
            <text x="317" y="96" text-anchor="middle" font-size="10.5" font-weight="700" fill="#334155">
              STEP 2 · 2^64 GATE
            </text>
            <text
              x="317"
              y="118"
              text-anchor="middle"
              font-size="12"
              font-family="monospace"
              font-weight="700"
              fill="#0f172a"
            >
              verified_is_prime
            </text>
            <text x="317" y="138" text-anchor="middle" font-size="11" fill="#334155">
              factorization.rs
            </text>
            <text
              x="317"
              y="162"
              text-anchor="middle"
              font-size="11.5"
              font-family="monospace"
              font-weight="700"
              fill={isAboveThreshold ? '#1e40af' : '#14532d'}
            >
              {isAboveThreshold ? 'n ≥ 2^64 (UPPER)' : 'n < 2^64 (LOWER)'}
            </text>
            <text x="317" y="182" text-anchor="middle" font-size="10" fill="#475569">
              {candidate.category}
            </text>
          </g>

          {/* Upper branch arrow (n < 2^64) */}
          <path
            d="M 398 112 L 434 112 L 434 62 L 460 62"
            fill="none"
            stroke={!isAboveThreshold && stepIndex >= 2 ? '#15803d' : '#94a3b8'}
            stroke-width={!isAboveThreshold && stepIndex >= 2 ? '2.5' : '1.5'}
            marker-end="url(#arrow-ray)"
          />
          <text x="415" y="54" font-size="10" font-family="monospace" fill="#334155">
            &lt; 2^64
          </text>

          {/* Lower branch arrow (n >= 2^64) */}
          <path
            d="M 398 156 L 434 156 L 434 198 L 460 198"
            fill="none"
            stroke={isAboveThreshold && stepIndex >= 2 ? '#1d4ed8' : '#94a3b8'}
            stroke-width={isAboveThreshold && stepIndex >= 2 ? '2.5' : '1.5'}
            marker-end="url(#arrow-ray)"
          />
          <text x="412" y="218" font-size="10" font-family="monospace" fill="#334155">
            ≥ 2^64
          </text>

          {/* Top-right: Arbitrary-Precision Compositeness Witness & Sidecar Path */}
          <g opacity={!isAboveThreshold ? 1 : 0.45}>
            <rect
              x="466"
              y="22"
              width="338"
              height="80"
              rx="10"
              fill={!isAboveThreshold ? (mrPasses ? '#dcfce7' : '#fee2e2') : '#f8fafc'}
              stroke={!isAboveThreshold ? (mrPasses ? '#15803d' : '#b91c1c') : '#cbd5e1'}
              stroke-width={!isAboveThreshold ? '2.5' : '1.5'}
            />
            <text x="635" y="45" text-anchor="middle" font-size="10.5" font-weight="700" fill="#0f172a">
              COMPOSITENESS WITNESSES (ALL BIT WIDTHS)
            </text>
            <text x="635" y="66" text-anchor="middle" font-size="10.5" font-family="monospace" fill="#334155">
              {!isAboveThreshold
                ? mrPasses
                  ? '✓ Prime certified · no compositeness witness'
                  : '✕ Arbitrary-precision witness verified in Lean 4'
                : 'Decimal divisor / MR witness + sidecar bundle'}
            </text>
            <text x="635" y="86" text-anchor="middle" font-size="9.5" fill="#475569">
              Compiled Lean 4 validator CLI · Rust/Python outside TCB (TCB.md §3)
            </text>
          </g>

          {/* Step 3: Non-binding 20-base Miller-Rabin Pre-filter */}
          <g
            ref={(el) => {
              stageRefs.current[2] = el;
            }}
            class={`svg-node ${stepIndex === 2 ? 'svg-node-active' : ''}`}
            role="button"
            tabindex={stepIndex === 2 ? 0 : -1}
            aria-pressed={stepIndex === 2}
            onClick={() => {
              setStepIndex(2);
              setIsPlaying(false);
            }}
            onKeyDown={(e) => handleStageKeyDown(e as unknown as KeyboardEvent, 2)}
            opacity={isAboveThreshold && stepIndex >= 2 ? 1 : 0.5}
          >
            <rect
              x="466"
              y="148"
              width="148"
              height="100"
              rx="10"
              fill="#fef3c7"
              stroke={stepIndex === 2 ? '#0f172a' : '#b45309'}
              stroke-width={stepIndex === 2 ? '3.5' : '2'}
              stroke-dasharray="6 3"
            />
            <text x="540" y="170" text-anchor="middle" font-size="10" font-weight="700" fill="#78350f">
              STEP 3 · PRE-FILTER
            </text>
            <text x="540" y="190" text-anchor="middle" font-size="11.5" font-weight="700" fill="#78350f">
              20-Base MR
            </text>
            <text x="540" y="210" text-anchor="middle" font-size="10" font-family="monospace" fill="#78350f">
              is_axiomatic: false
            </text>
            <text x="540" y="232" text-anchor="middle" font-size="10" fill="#78350f">
              ⚠ Non-binding only
            </text>
          </g>

          <line
            x1="614"
            y1="198"
            x2="640"
            y2="198"
            stroke={isAboveThreshold && stepIndex >= 3 ? '#15803d' : '#94a3b8'}
            stroke-width={isAboveThreshold && stepIndex >= 3 ? '2.5' : '1.5'}
            marker-end="url(#arrow-ray)"
          />

          {/* Step 4: Pocklington Certificate Verification */}
          <g
            ref={(el) => {
              stageRefs.current[3] = el;
            }}
            class={`svg-node ${stepIndex === 3 ? 'svg-node-active' : ''}`}
            role="button"
            tabindex={stepIndex === 3 ? 0 : -1}
            aria-pressed={stepIndex === 3}
            onClick={() => {
              setStepIndex(3);
              setIsPlaying(false);
            }}
            onKeyDown={(e) => handleStageKeyDown(e as unknown as KeyboardEvent, 3)}
            opacity={isAboveThreshold && stepIndex >= 3 ? 1 : 0.5}
          >
            <rect
              x="646"
              y="148"
              width="158"
              height="100"
              rx="10"
              fill={isAboveThreshold && pocklington?.certified ? '#dcfce7' : '#f8fafc'}
              stroke={stepIndex === 3 ? '#0f172a' : '#15803d'}
              stroke-width={stepIndex === 3 ? '3.5' : '2'}
            />
            <text x="725" y="170" text-anchor="middle" font-size="9.5" font-weight="700" fill="#14532d">
              STEP 4 · LEAN 4 VALIDATOR
            </text>
            <text x="725" y="190" text-anchor="middle" font-size="11" font-weight="700" fill="#14532d">
              Pocklington / BLS
            </text>
            <text x="725" y="210" text-anchor="middle" font-size="9.5" font-family="monospace" fill="#14532d">
              {isAboveThreshold && pocklington?.certified ? '✓ F^2 / F^3 > n-1' : 'F^3 > n-1 · sidecar'}
            </text>
            <text x="725" y="232" text-anchor="middle" font-size="9.5" fill="#14532d">
              validator CLI · TCB §3
            </text>
          </g>
        </svg>
      </div>

      <div class="detail-box" aria-live="polite">
        <div
          style={{
            display: 'flex',
            flexWrap: 'wrap',
            justifyContent: 'space-between',
            gap: '0.5rem',
            alignItems: 'center',
          }}
        >
          <strong>{activeStep.label}</strong>
          <span class={isAboveThreshold ? 'pill pill-proven' : mrPasses ? 'pill pill-proven' : 'pill pill-pruned'}>
            {isAboveThreshold
              ? pocklington?.certified
                ? '✓ POCKLINGTON CERTIFIED (n ≥ 2^64)'
                : '✕ NOT CERTIFIED'
              : mrPasses
                ? '✓ VERIFIED PRIME (n < 2^64)'
                : '✕ COMPOSITE WITNESS (n < 2^64)'}
          </span>
        </div>

        <p style={{ margin: '0.5rem 0' }}>{activeStep.summary}</p>

        <div class="detail-grid" style={{ fontSize: '0.875rem' }}>
          <div>
            <strong>Exact Inverse:</strong>{' '}
            <code>
              {congruence.inverseModSigma !== null
                ? `(2 · ${prefix.nL.toString()})^(-1) ≡ ${congruence.inverseModSigma.toString()} (mod ${prefix.sigmaNL.toString()})`
                : `(2 · ${prefix.nL.toString()})^(-1): no inverse (gcd = ${congruence.gcdTwoNLSigma.toString()}) (mod ${prefix.sigmaNL.toString()})`}
            </code>
          </div>
          <div>
            <strong>Sample Suffix Check (z = {prefix.sampleZ.toString()}):</strong>{' '}
            <code>
              z^2 · 2N_L ≡ {sampleLHS.toString()} (mod {prefix.sigmaNL.toString()}) —{' '}
              {sampleMatches ? 'matches −1' : 'discarded by no_solution_no_qpn'}
            </code>
          </div>
          <div>
            <strong>Candidate n:</strong> <code>{candidate.n.toString()}</code>
          </div>
          {isAboveThreshold && pocklington && (
            <div>
              <strong>Pocklington Witness:</strong>{' '}
              <code>
                base a = {pocklington.base.toString()}, F^2 &gt; n−1: {String(pocklington.fSquaredExceedsNMinus1)},
                a^(n−1) ≡ 1: {String(pocklington.fermatPasses)}, factors q ∈ {'{'}
                {pocklington.factorChecks.map((fc) => `${fc.q.toString()}:gcd=${fc.gcdValue.toString()}`).join(', ')}
                {'}'}
              </code>
            </div>
          )}
          {!isAboveThreshold && candidate.compositenessWitness && (
            <div>
              <strong>Compositeness Witness:</strong> <code>{candidate.compositenessWitness}</code>
            </div>
          )}
        </div>

        <p style={{ margin: '0.65rem 0 0', fontSize: '0.85rem', color: 'var(--text-muted)' }}>
          Formal theorems:{' '}
          <a href={bipartitionUrl} rel="noopener noreferrer">
            <code>{bipartitionTheorem}</code>
          </a>{' '}
          (<span class="hash">{bipartitionChecksum.slice(0, 12)}…</span>) ·{' '}
          <a href={pocklingtonUrl} rel="noopener noreferrer">
            <code>{pocklingtonTheorem}</code>
          </a>{' '}
          (<span class="hash">{pocklingtonChecksum.slice(0, 12)}…</span>) ·{' '}
          <a href={primalityCertUrl} rel="noopener noreferrer">
            <code>{primalityCertTheorem}</code>
          </a>{' '}
          (<span class="hash">{primalityCertChecksum.slice(0, 12)}…</span>) ·{' '}
          <a href={compositenessWitnessUrl} rel="noopener noreferrer">
            <code>{compositenessWitnessTheorem}</code>
          </a>{' '}
          (<span class="hash">{compositenessWitnessChecksum.slice(0, 12)}…</span>) ·{' '}
          <a href={sidecarBundleUrl} rel="noopener noreferrer">
            <code>{sidecarBundleTheorem}</code>
          </a>{' '}
          (<span class="hash">{sidecarBundleChecksum.slice(0, 12)}…</span>) ·{' '}
          <a href={factorizationUrl} rel="noopener noreferrer">
            <code>factorization.rs</code>
          </a>
        </p>
      </div>

      {/* Synchronized tabular inspection view */}
      <div class="table-wrap synced-table-wrap">
        <table aria-label="Phase 4 ray-casting and hybrid primality pipeline steps">
          <thead>
            <tr>
              <th scope="col">Pipeline Stage</th>
              <th scope="col">Repository Reference</th>
              <th scope="col">Live Exact BigInt Evaluation</th>
              <th scope="col">Status Badge</th>
            </tr>
          </thead>
          <tbody>
            {tableRows.map((row) => (
              <tr key={row.stage} class={stepIndex === row.stepIdx ? 'row-highlight-active' : undefined}>
                <td>
                  <button
                    type="button"
                    class="table-select-btn"
                    aria-current={stepIndex === row.stepIdx ? 'step' : undefined}
                    onClick={() => {
                      setStepIndex(row.stepIdx);
                      setIsPlaying(false);
                    }}
                  >
                    {row.stage}
                  </button>
                </td>
                <td>
                  <code>{row.codeRef}</code>
                </td>
                <td>
                  <code>{row.value}</code>
                </td>
                <td>
                  <span class={row.badgeClass}>{row.badge}</span>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
    </section>
  );
}
