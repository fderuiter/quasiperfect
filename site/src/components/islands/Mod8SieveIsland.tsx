import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import { computeSigmaPrimePower, factorizeExact } from '../../lib/bigintMath';
import StepControls, { useReducedMotionPreference } from './StepControls';

export interface Mod8SieveProps {
  primes: number[];
  theoremName: string;
  theoremChecksum: string;
  theoremUrl: string;
}

const EXPONENTS = [2, 4, 6, 8];
const RESIDUES = [1, 3, 5, 7];

const STEPS = [
  {
    id: 'input',
    label: 'Select prime power p^(2e)',
    summary: 'Phase 1 evaluates each odd prime power p^(2e) candidate (since any QPN is an odd square).',
  },
  {
    id: 'sigma',
    label: 'Compute exact sigma(p^(2e))',
    summary: 'Exact BigInt Horner evaluation computes sigma(p^(2e)) = 1 + p + p^2 + ... + p^(2e) with zero rounding.',
  },
  {
    id: 'residues',
    label: 'Factorize and classify odd primes mod 8',
    summary: 'Every odd prime factor q | sigma(p^(2e)) is classified into residue classes 1, 3, 5, or 7 (mod 8).',
  },
  {
    id: 'verdict',
    label: 'Apply Legendre-Cattaneo obstruction verdict',
    summary: 'If any odd prime factor satisfies q = 5 or 7 (mod 8), the prime power is formally pruned.',
  },
] as const;

export default function Mod8SieveIsland({ primes, theoremName, theoremChecksum, theoremUrl }: Mod8SieveProps) {
  const selectablePrimes = useMemo(() => primes.slice(0, 16), [primes]);
  const [selectedPrime, setSelectedPrime] = useState<number>(selectablePrimes[0] ?? 3);
  const [selectedExp, setSelectedExp] = useState<number>(2);
  const [stepIndex, setStepIndex] = useState<number>(3);
  const [isPlaying, setIsPlaying] = useState<boolean>(false);
  const [reducedMotion, setReducedMotion] = useState<boolean>(false);
  const stageRefs = useRef<Array<SVGGElement | null>>([]);

  useReducedMotionPreference(setReducedMotion);

  useEffect(() => {
    if (!isPlaying) return;
    const delay = reducedMotion ? 900 : 1600;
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

  const analysis = useMemo(() => {
    const sigmaVal = computeSigmaPrimePower(BigInt(selectedPrime), selectedExp);
    const factors = factorizeExact(sigmaVal);
    const obstructing = factors.filter((f) => !f.validMod8);
    return {
      sigmaVal,
      factors,
      obstructing,
      pruned: obstructing.length > 0,
    };
  }, [selectedPrime, selectedExp]);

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

  const handlePrimeKeyDown = (e: KeyboardEvent, idx: number) => {
    if (e.key === 'ArrowRight' || e.key === 'ArrowDown') {
      e.preventDefault();
      setSelectedPrime(selectablePrimes[(idx + 1) % selectablePrimes.length]);
    } else if (e.key === 'ArrowLeft' || e.key === 'ArrowUp') {
      e.preventDefault();
      setSelectedPrime(selectablePrimes[(idx - 1 + selectablePrimes.length) % selectablePrimes.length]);
    }
  };

  const sigmaStr = analysis.sigmaVal.toString();
  const sigmaDisplay = sigmaStr.length > 18 ? `${sigmaStr.slice(0, 15)}...` : sigmaStr;

  return (
    <section
      class="island-panel"
      aria-labelledby="mod8-island-heading"
      data-reduced-motion={reducedMotion ? 'true' : 'false'}
    >
      <div class="island-header">
        <h3 id="mod8-island-heading" style={{ margin: 0 }}>
          Module 1: Phase 1 Legendre-Cattaneo Modulo-8 Sieve
        </h3>
        <span class="pill pill-proven">✓ PROVEN · Lean 4</span>
      </div>
      <p style={{ marginTop: '0.4rem', color: 'var(--text-muted)' }}>
        Select an odd prime <code>p</code> from <code>bounds_manifest.json</code> and even exponent <code>2e</code>.
        Exact client-side <code>BigInt</code> arithmetic computes <code>sigma(p^(2e))</code>, factorizes it, and tests
        whether any odd prime factor <code>q</code> satisfies <code>q ≡ 5 or 7 (mod 8)</code> (
        <code>ualbf-project/rust-engine/src/sieve.rs</code>).
      </p>

      <div class="island-controls">
        <div class="control-group">
          <span class="control-label" id="prime-select-label">
            Prime p (first 16 from prime_factor_list)
          </span>
          <div class="button-group" role="group" aria-labelledby="prime-select-label">
            {selectablePrimes.map((p, idx) => (
              <button
                key={p}
                type="button"
                class="chip-btn"
                aria-pressed={selectedPrime === p}
                onClick={() => setSelectedPrime(p)}
                onKeyDown={(e) => handlePrimeKeyDown(e as unknown as KeyboardEvent, idx)}
              >
                {p}
              </button>
            ))}
          </div>
        </div>

        <div class="control-group">
          <span class="control-label" id="exp-select-label">
            Even Exponent 2e
          </span>
          <div class="button-group" role="group" aria-labelledby="exp-select-label">
            {EXPONENTS.map((exp) => (
              <button
                key={exp}
                type="button"
                class="chip-btn"
                aria-pressed={selectedExp === exp}
                onClick={() => setSelectedExp(exp)}
              >
                {exp}
              </button>
            ))}
          </div>
        </div>
      </div>

      <StepControls
        idPrefix="mod8"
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
          setSelectedPrime(selectablePrimes[0] ?? 3);
          setSelectedExp(2);
        }}
        onToggleReducedMotion={() => setReducedMotion((m) => !m)}
      />

      <div class="svg-stage svg-aspect-mod8" tabIndex={0}>
        <svg viewBox="0 0 780 236" role="group" aria-labelledby="mod8-svg-title mod8-svg-desc">
          <title id="mod8-svg-title">
            Phase 1 Legendre-Cattaneo Modulo-8 Sieve for {selectedPrime}^{selectedExp}
          </title>
          <desc id="mod8-svg-desc">
            Four-stage declarative SVG pipeline evaluating sigma({selectedPrime}^{selectedExp}) = {sigmaStr},
            classifying odd prime factors modulo 8, and reporting verdict{' '}
            {analysis.pruned ? 'PRUNED (obstruction hit)' : 'ADMISSIBLE (passes Phase 1)'}.
          </desc>
          <defs>
            <marker
              id="arrow-mod8"
              viewBox="0 0 10 10"
              refX="9"
              refY="5"
              markerWidth="6"
              markerHeight="6"
              orient="auto"
            >
              <path d="M 0 0 L 10 5 L 0 10 z" fill="#334155" />
            </marker>
          </defs>

          {/* Stage 1: Input prime power */}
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
              x="16"
              y="66"
              width="148"
              height="92"
              rx="10"
              fill={stepIndex >= 0 ? '#dbeafe' : '#f8fafc'}
              stroke={stepIndex === 0 ? '#1e3a8a' : '#1d4ed8'}
              stroke-width={stepIndex === 0 ? '3.5' : '2'}
            />
            <text x="90" y="92" text-anchor="middle" font-size="11.5" font-weight="700" fill="#1e3a8a">
              STEP 1 · INPUT
            </text>
            <text
              x="90"
              y="122"
              text-anchor="middle"
              font-size="20"
              font-family="monospace"
              font-weight="700"
              fill="#0f172a"
            >
              {selectedPrime}^{selectedExp}
            </text>
            <text x="90" y="144" text-anchor="middle" font-size="11" fill="#334155">
              Odd prime power
            </text>
          </g>

          <line
            x1="164"
            y1="112"
            x2="206"
            y2="112"
            stroke={stepIndex >= 1 ? '#1d4ed8' : '#94a3b8'}
            stroke-width={stepIndex >= 1 ? '2.5' : '1.75'}
            marker-end="url(#arrow-mod8)"
          />

          {/* Stage 2: Sigma evaluation */}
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
              x="212"
              y="56"
              width="196"
              height="112"
              rx="10"
              fill="#f1f5f9"
              stroke={stepIndex === 1 ? '#1e3a8a' : '#475569'}
              stroke-width={stepIndex === 1 ? '3.5' : '2'}
            />
            <text x="310" y="80" text-anchor="middle" font-size="11.5" font-weight="700" fill="#334155">
              STEP 2 · EXACT BIGINT
            </text>
            <text x="310" y="102" text-anchor="middle" font-size="12.5" font-weight="700" fill="#0f172a">
              sigma({selectedPrime}^{selectedExp})
            </text>
            <text
              x="310"
              y="126"
              text-anchor="middle"
              font-size="13"
              font-family="monospace"
              font-weight="700"
              fill="#0f172a"
            >
              {sigmaDisplay}
            </text>
            <text x="310" y="150" text-anchor="middle" font-size="11.5" fill="#334155">
              {analysis.factors.length} distinct prime factor{analysis.factors.length === 1 ? '' : 's'}
            </text>
          </g>

          <line
            x1="408"
            y1="112"
            x2="448"
            y2="112"
            stroke={stepIndex >= 2 ? '#1d4ed8' : '#94a3b8'}
            stroke-width={stepIndex >= 2 ? '2.5' : '1.75'}
            marker-end="url(#arrow-mod8)"
          />

          {/* Stage 3: Residue classes mod 8 */}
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
            opacity={stepIndex >= 2 ? 1 : 0.55}
          >
            <rect
              x="454"
              y="12"
              width="156"
              height="212"
              rx="10"
              fill="#ffffff"
              stroke={stepIndex === 2 ? '#1e3a8a' : '#94a3b8'}
              stroke-width={stepIndex === 2 ? '3' : '1.5'}
            />
            <text x="532" y="30" text-anchor="middle" font-size="10.5" font-weight="700" fill="#334155">
              STEP 3 · MOD 8 CLASSES
            </text>
            {RESIDUES.map((r, i) => {
              const y = 40 + i * 44;
              const isAllowed = r === 1 || r === 3;
              const hit = stepIndex >= 2 && analysis.factors.some((f) => f.mod8 === r);
              const fill = hit ? (isAllowed ? '#dcfce7' : '#fee2e2') : '#f8fafc';
              const stroke = hit ? (isAllowed ? '#15803d' : '#b91c1c') : '#cbd5e1';
              const textColor = hit ? (isAllowed ? '#14532d' : '#7f1d1d') : '#334155';
              return (
                <g key={r}>
                  <rect
                    x="464"
                    y={y}
                    width="136"
                    height="35"
                    rx="6"
                    fill={fill}
                    stroke={stroke}
                    stroke-width={hit ? '2.5' : '1.25'}
                    stroke-dasharray={!isAllowed && hit ? '5 2' : undefined}
                  />
                  <text
                    x="532"
                    y={y + 22}
                    text-anchor="middle"
                    font-size="12"
                    font-family="monospace"
                    font-weight={hit ? '700' : '500'}
                    fill={textColor}
                  >
                    q ≡ {r} (mod 8) {isAllowed ? '✓' : '✕'}
                  </text>
                </g>
              );
            })}
          </g>

          <line
            x1="610"
            y1="112"
            x2="638"
            y2="112"
            stroke={stepIndex >= 3 ? '#1d4ed8' : '#94a3b8'}
            stroke-width={stepIndex >= 3 ? '2.5' : '1.75'}
            marker-end="url(#arrow-mod8)"
          />

          {/* Stage 4: Verdict box */}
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
            opacity={stepIndex >= 3 ? 1 : 0.55}
          >
            <rect
              x="644"
              y="62"
              width="120"
              height="100"
              rx="10"
              fill={analysis.pruned ? '#fee2e2' : '#dcfce7'}
              stroke={stepIndex === 3 ? '#0f172a' : analysis.pruned ? '#b91c1c' : '#15803d'}
              stroke-width={stepIndex === 3 ? '3.5' : '2.25'}
            />
            <text
              x="704"
              y="88"
              text-anchor="middle"
              font-size="10.5"
              font-weight="700"
              fill={analysis.pruned ? '#7f1d1d' : '#14532d'}
            >
              STEP 4 · VERDICT
            </text>
            <text
              x="704"
              y="116"
              text-anchor="middle"
              font-size="14"
              font-weight="700"
              fill={analysis.pruned ? '#7f1d1d' : '#14532d'}
            >
              {analysis.pruned ? '✕ PRUNED' : '✓ ADMISSIBLE'}
            </text>
            <text x="704" y="140" text-anchor="middle" font-size="11" fill={analysis.pruned ? '#7f1d1d' : '#14532d'}>
              {analysis.pruned ? 'Mod-8 obstruction' : 'Passes Phase 1'}
            </text>
          </g>
        </svg>
      </div>

      <div class="detail-box" aria-live="polite">
        <div
          style={{
            display: 'flex',
            flexWrap: 'wrap',
            gap: '0.5rem',
            alignItems: 'center',
            justifyContent: 'space-between',
          }}
        >
          <strong>
            sigma({selectedPrime}^{selectedExp}) = {sigmaStr}
          </strong>
          <span class={analysis.pruned ? 'pill pill-pruned' : 'pill pill-proven'}>
            {analysis.pruned
              ? `✕ PRUNED by q = ${analysis.obstructing.map((f) => `${f.prime} (${f.mod8} mod 8)`).join(', ')}`
              : '✓ ADMISSIBLE · All prime factors satisfy q ≡ 1 or 3 (mod 8)'}
          </span>
        </div>

        <p style={{ margin: '0.5rem 0', fontSize: '0.9rem' }}>
          <strong>{activeStep.label}:</strong> {activeStep.summary}
        </p>

        <p style={{ margin: '0 0 0.5rem', fontSize: '0.9rem' }}>
          Exact prime factorization:{' '}
          <code>{analysis.factors.map((f) => (f.exp > 1 ? `${f.prime}^${f.exp}` : `${f.prime}`)).join(' × ')}</code>
        </p>

        <p style={{ margin: 0, fontSize: '0.85rem', color: 'var(--text-muted)' }}>
          Formal theorem:{' '}
          <a href={theoremUrl} rel="noopener noreferrer">
            <code>{theoremName}</code>
          </a>{' '}
          (SHA-256: <span class="hash">{theoremChecksum.slice(0, 14)}…</span>)
        </p>
      </div>

      {/* Synchronized tabular inspection view */}
      <div class="table-wrap synced-table-wrap" tabIndex={0}>
        <table aria-label={`Prime factors of sigma(${selectedPrime}^${selectedExp}) modulo 8`}>
          <thead>
            <tr>
              <th scope="col">Prime Factor q</th>
              <th scope="col">Multiplicity</th>
              <th scope="col">q mod 8</th>
              <th scope="col">Legendre-Cattaneo Status</th>
            </tr>
          </thead>
          <tbody>
            {analysis.factors.map((f) => (
              <tr key={f.prime.toString()} class={!f.validMod8 ? 'row-highlight-danger' : undefined}>
                <td>
                  <code>{f.prime.toString()}</code>
                </td>
                <td>
                  <code>{f.exp}</code>
                </td>
                <td>
                  <code>{f.mod8} (mod 8)</code>
                </td>
                <td>
                  <span class={f.validMod8 ? 'pill pill-proven' : 'pill pill-pruned'}>
                    {f.validMod8 ? '✓ ALLOWED (1 or 3 mod 8)' : '✕ OBSTRUCTION (5 or 7 mod 8)'}
                  </span>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
    </section>
  );
}
