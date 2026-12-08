import { useMemo, useState } from 'preact/hooks';

export interface Mod8SieveProps {
  primes: number[];
  theoremName: string;
  theoremChecksum: string;
  theoremUrl: string;
}

interface FactorInfo {
  prime: bigint;
  exp: number;
  mod8: number;
  valid: boolean;
}

const EXPONENTS = [2, 4, 6, 8];

function computeSigmaPrimePower(p: number, exp: number): bigint {
  const bp = BigInt(p);
  let sum = 1n;
  let term = 1n;
  for (let i = 0; i < exp; i++) {
    term *= bp;
    sum += term;
  }
  return sum;
}

function factorizeSmall(n: bigint): FactorInfo[] {
  const factors: FactorInfo[] = [];
  let rem = n;
  let d = 2n;
  while (d * d <= rem && d <= 200000n) {
    if (rem % d === 0n) {
      let count = 0;
      while (rem % d === 0n) {
        rem /= d;
        count++;
      }
      const mod8 = Number(d % 8n);
      factors.push({
        prime: d,
        exp: count,
        mod8,
        valid: d === 2n || mod8 === 1 || mod8 === 3,
      });
    }
    d = d === 2n ? 3n : d + 2n;
  }
  if (rem > 1n) {
    const mod8 = Number(rem % 8n);
    factors.push({
      prime: rem,
      exp: 1,
      mod8,
      valid: rem === 2n || mod8 === 1 || mod8 === 3,
    });
  }
  return factors;
}

export default function Mod8SieveIsland({ primes, theoremName, theoremChecksum, theoremUrl }: Mod8SieveProps) {
  const selectablePrimes = useMemo(() => primes.slice(0, 16), [primes]);
  const [selectedPrime, setSelectedPrime] = useState<number>(selectablePrimes[0] ?? 3);
  const [selectedExp, setSelectedExp] = useState<number>(2);

  const analysis = useMemo(() => {
    const sigmaVal = computeSigmaPrimePower(selectedPrime, selectedExp);
    const factors = factorizeSmall(sigmaVal);
    const obstructing = factors.filter((f) => !f.valid);
    return {
      sigmaVal,
      factors,
      obstructing,
      pruned: obstructing.length > 0,
    };
  }, [selectedPrime, selectedExp]);

  const residues = [1, 3, 5, 7];

  const handlePrimeKeyDown = (e: KeyboardEvent, idx: number) => {
    if (e.key === 'ArrowRight' || e.key === 'ArrowDown') {
      e.preventDefault();
      const next = selectablePrimes[(idx + 1) % selectablePrimes.length];
      setSelectedPrime(next);
    } else if (e.key === 'ArrowLeft' || e.key === 'ArrowUp') {
      e.preventDefault();
      const prev = selectablePrimes[(idx - 1 + selectablePrimes.length) % selectablePrimes.length];
      setSelectedPrime(prev);
    }
  };

  return (
    <section class="island-panel" aria-labelledby="mod8-island-heading">
      <h3 id="mod8-island-heading" style={{ marginTop: 0 }}>
        Interactive Legendre-Cattaneo Modulo-8 Sieve (Phase 1)
      </h3>
      <p style={{ marginTop: 0, color: 'var(--text-muted)' }}>
        Select a prime <code>p</code> from <code>bounds_manifest.json</code> and even exponent <code>2e</code> to
        evaluate <code>sigma(p^(2e))</code> and test whether any odd prime factor <code>q</code> violates{' '}
        <code>q = 1 or 3 (mod 8)</code>.
      </p>

      <div class="island-controls">
        <div class="control-group">
          <span class="control-label" id="prime-select-label">
            Prime p (from prime_factor_list)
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

      <div class="svg-stage" tabIndex={0}>
        <svg
          viewBox="0 0 760 220"
          role="img"
          aria-label={`Modulo-8 sieve flow for p=${selectedPrime}, 2e=${selectedExp}: ${analysis.pruned ? 'Pruned' : 'Admissible'}`}
        >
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
              <path d="M 0 0 L 10 5 L 0 10 z" fill="#475569" />
            </marker>
          </defs>

          {/* Input prime power */}
          <rect x="16" y="64" width="150" height="84" rx="10" fill="#dbeafe" stroke="#1d4ed8" stroke-width="2" />
          <text x="91" y="96" text-anchor="middle" font-size="13" font-weight="700" fill="#0f172a">
            Prime Power
          </text>
          <text
            x="91"
            y="122"
            text-anchor="middle"
            font-size="18"
            font-family="monospace"
            font-weight="700"
            fill="#1e40af"
          >
            {selectedPrime}^{selectedExp}
          </text>

          <line x1="166" y1="106" x2="210" y2="106" stroke="#475569" stroke-width="2" marker-end="url(#arrow-mod8)" />

          {/* Sigma evaluation */}
          <rect x="216" y="54" width="190" height="104" rx="10" fill="#f1f5f9" stroke="#64748b" stroke-width="2" />
          <text x="311" y="82" text-anchor="middle" font-size="13" font-weight="700" fill="#0f172a">
            Evaluate sigma(p^(2e))
          </text>
          <text x="311" y="108" text-anchor="middle" font-size="13" font-family="monospace" fill="#0f172a">
            {analysis.sigmaVal.toString().length > 18
              ? `${analysis.sigmaVal.toString().slice(0, 15)}...`
              : analysis.sigmaVal.toString()}
          </text>
          <text x="311" y="136" text-anchor="middle" font-size="11.5" fill="#475569">
            {analysis.factors.length} distinct prime factor{analysis.factors.length === 1 ? '' : 's'}
          </text>

          <line x1="406" y1="106" x2="450" y2="106" stroke="#475569" stroke-width="2" marker-end="url(#arrow-mod8)" />

          {/* Residue classes mod 8 */}
          {residues.map((r, i) => {
            const y = 18 + i * 48;
            const isAllowed = r === 1 || r === 3;
            const hit = analysis.factors.some((f) => f.mod8 === r);
            const fill = hit ? (isAllowed ? '#dcfce7' : '#fee2e2') : '#ffffff';
            const stroke = hit ? (isAllowed ? '#15803d' : '#b91c1c') : '#cbd5e1';
            const textColor = hit ? (isAllowed ? '#14532d' : '#7f1d1d') : '#475569';
            return (
              <g key={r}>
                <rect
                  x="456"
                  y={y}
                  width="135"
                  height="36"
                  rx="7"
                  fill={fill}
                  stroke={stroke}
                  stroke-width={hit ? '2.5' : '1.5'}
                />
                <text
                  x="523"
                  y={y + 22}
                  text-anchor="middle"
                  font-size="12.5"
                  font-family="monospace"
                  font-weight={hit ? '700' : '500'}
                  fill={textColor}
                >
                  q = {r} (mod 8) {isAllowed ? 'OK' : 'X'}
                </text>
              </g>
            );
          })}

          <line x1="591" y1="106" x2="622" y2="106" stroke="#475569" stroke-width="2" marker-end="url(#arrow-mod8)" />

          {/* Verdict box */}
          <rect
            x="628"
            y="64"
            width="116"
            height="84"
            rx="10"
            fill={analysis.pruned ? '#fee2e2' : '#dcfce7'}
            stroke={analysis.pruned ? '#b91c1c' : '#15803d'}
            stroke-width="2.5"
          />
          <text
            x="686"
            y="100"
            text-anchor="middle"
            font-size="14"
            font-weight="700"
            fill={analysis.pruned ? '#7f1d1d' : '#14532d'}
          >
            {analysis.pruned ? 'PRUNED' : 'ADMISSIBLE'}
          </text>
          <text x="686" y="124" text-anchor="middle" font-size="11.5" fill={analysis.pruned ? '#7f1d1d' : '#14532d'}>
            {analysis.pruned ? 'Obstruction hit' : 'Passes Phase 1'}
          </text>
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
            sigma({selectedPrime}^{selectedExp}) = {analysis.sigmaVal.toString()}
          </strong>
          <span class={analysis.pruned ? 'pill pill-pruned' : 'pill pill-proven'}>
            {analysis.pruned
              ? `Pruned by q = ${analysis.obstructing.map((f) => `${f.prime} (${f.mod8} mod 8)`).join(', ')}`
              : 'All prime factors satisfy q = 1 or 3 (mod 8)'}
          </span>
        </div>

        <p style={{ margin: '0.6rem 0 0.4rem', fontSize: '0.9rem' }}>
          Factorization:{' '}
          <code>{analysis.factors.map((f) => (f.exp > 1 ? `${f.prime}^${f.exp}` : `${f.prime}`)).join(' * ')}</code>
        </p>

        <p style={{ margin: 0, fontSize: '0.85rem', color: 'var(--text-muted)' }}>
          Formal justification:{' '}
          <a href={theoremUrl} rel="noopener noreferrer">
            <code>{theoremName}</code>
          </a>{' '}
          (SHA-256: <span class="hash">{theoremChecksum.slice(0, 14)}…</span>)
        </p>
      </div>
    </section>
  );
}
