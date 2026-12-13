import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import { compareRational, formatRationalDecimal, makeRational, type Rational } from '../../lib/bigintMath';
import { buildDfsTreeNodes, type DfsTreeNode, type VerificationBadge } from '../../lib/dfsTree';
import StepControls, { useReducedMotionPreference } from './StepControls';

export interface BipartitionTreeProps {
  prefixStopThreshold: number;
  eulerCeilingNum: number;
  eulerCeilingDen: number;
  eulerCeilingDiv3Num: number;
  eulerCeilingDiv3Den: number;
  overflowNum: number;
  overflowDen: number;
  prasadSunithaBound: number;
  div5Coprime3Bound: number;
  hagis1982Bound: number;
  conjecturalCeilingLog10: number;
  conjecturalActive: boolean;
  bipartitionTheorem: string;
  bipartitionChecksum: string;
  bipartitionUrl: string;
}

export default function BipartitionTreeIsland({
  prefixStopThreshold,
  eulerCeilingNum,
  eulerCeilingDen,
  eulerCeilingDiv3Num,
  eulerCeilingDiv3Den,
  overflowNum,
  overflowDen,
  prasadSunithaBound,
  div5Coprime3Bound,
  hagis1982Bound,
  conjecturalCeilingLog10,
  conjecturalActive,
  bipartitionTheorem,
  bipartitionChecksum,
  bipartitionUrl,
}: BipartitionTreeProps) {
  const eulerCeiling: Rational = useMemo(
    () => makeRational(BigInt(eulerCeilingNum), BigInt(eulerCeilingDen)),
    [eulerCeilingNum, eulerCeilingDen],
  );
  const eulerCeilingDiv3: Rational = useMemo(
    () => makeRational(BigInt(eulerCeilingDiv3Num), BigInt(eulerCeilingDiv3Den)),
    [eulerCeilingDiv3Num, eulerCeilingDiv3Den],
  );
  const overflowThreshold: Rational = useMemo(
    () => makeRational(BigInt(overflowNum), BigInt(overflowDen)),
    [overflowNum, overflowDen],
  );

  const eulerDecimal = formatRationalDecimal(eulerCeiling, 4);
  const eulerDiv3Decimal = formatRationalDecimal(eulerCeilingDiv3, 4);
  const overflowDecimal = formatRationalDecimal(overflowThreshold, 6);

  const allNodes: DfsTreeNode[] = useMemo(
    () =>
      buildDfsTreeNodes({
        prefixStopThreshold,
        eulerCeilingNum,
        eulerCeilingDen,
        eulerCeilingDiv3Num,
        eulerCeilingDiv3Den,
        overflowNum,
        overflowDen,
        prasadSunithaBound,
        div5Coprime3Bound,
        hagis1982Bound,
        conjecturalCeilingLog10,
        conjecturalActive,
        bipartitionTheorem,
      }),
    [
      hagis1982Bound,
      prasadSunithaBound,
      div5Coprime3Bound,
      eulerCeilingNum,
      eulerCeilingDen,
      eulerCeilingDiv3Num,
      eulerCeilingDiv3Den,
      overflowNum,
      overflowDen,
      conjecturalCeilingLog10,
      conjecturalActive,
      prefixStopThreshold,
      bipartitionTheorem,
    ],
  );

  // Expanded by default so SSR static SVG shows the complete tree with JS disabled
  const [collapsedIds, setCollapsedIds] = useState<string[]>([]);
  const [selectedIndex, setSelectedIndex] = useState<number>(0);
  const [isPlaying, setIsPlaying] = useState<boolean>(false);
  const [reducedMotion, setReducedMotion] = useState<boolean>(false);
  const nodeRefs = useRef<Array<SVGGElement | null>>([]);

  useReducedMotionPreference(setReducedMotion);

  const visibleNodes = useMemo(() => {
    const collapsed = new Set(collapsedIds);
    const parentMap = new Map(allNodes.map((n) => [n.id, n.parent]));
    return allNodes.filter((n) => {
      let cur = n.parent;
      while (cur) {
        if (collapsed.has(cur)) return false;
        cur = parentMap.get(cur);
      }
      return true;
    });
  }, [allNodes, collapsedIds]);

  const safeIndex = Math.min(selectedIndex, visibleNodes.length - 1);
  const selected = visibleNodes[safeIndex] ?? visibleNodes[0];
  const nodeMap = useMemo(() => new Map(visibleNodes.map((n) => [n.id, n])), [visibleNodes]);

  useEffect(() => {
    if (!isPlaying) return;
    const delay = reducedMotion ? 900 : 1700;
    const timer = window.setInterval(() => {
      setSelectedIndex((prev) => {
        if (prev >= visibleNodes.length - 1) {
          setIsPlaying(false);
          return prev;
        }
        return prev + 1;
      });
    }, delay);
    return () => window.clearInterval(timer);
  }, [isPlaying, reducedMotion, visibleNodes.length]);

  const toggleCollapse = (id: string) => {
    setCollapsedIds((prev) => (prev.includes(id) ? prev.filter((item) => item !== id) : [...prev, id]));
  };

  const focusNode = (idx: number) => {
    const wrapped = (idx + visibleNodes.length) % visibleNodes.length;
    setSelectedIndex(wrapped);
    setIsPlaying(false);
    nodeRefs.current[wrapped]?.focus();
  };

  const getNodeStyle = (badge: VerificationBadge, isSelected: boolean) => {
    switch (badge) {
      case 'proven':
        return {
          fill: '#dcfce7',
          stroke: isSelected ? '#0f172a' : '#15803d',
          text: '#14532d',
          dash: undefined,
        };
      case 'unverified':
        return {
          fill: '#fef3c7',
          stroke: isSelected ? '#0f172a' : '#b45309',
          text: '#78350f',
          dash: '6 3',
        };
      case 'conjectural':
        return {
          fill: '#f3e8ff',
          stroke: isSelected ? '#0f172a' : '#7e22ce',
          text: '#581c87',
          dash: '4 3',
        };
      case 'handoff':
        return {
          fill: '#dbeafe',
          stroke: isSelected ? '#0f172a' : '#1d4ed8',
          text: '#1e3a8a',
          dash: undefined,
        };
      default:
        return {
          fill: '#f1f5f9',
          stroke: isSelected ? '#0f172a' : '#475569',
          text: '#0f172a',
          dash: undefined,
        };
    }
  };

  const pillClassFor = (badge: VerificationBadge) => {
    if (badge === 'proven') return 'pill pill-proven';
    if (badge === 'unverified') return 'pill pill-unverified';
    if (badge === 'conjectural') return 'pill pill-conjectural';
    if (badge === 'handoff') return 'pill pill-tcb';
    return 'pill pill-neutral';
  };

  const cmpOverflow = selected.kind === 'concrete' ? compareRational(selected.abundancy, overflowThreshold) : null;
  const selectedEulerTarget = selected.kind === 'concrete' ? selected.eulerTarget : null;
  const selectedEulerCeiling = selectedEulerTarget === 'euler_div_3' ? eulerCeilingDiv3 : eulerCeiling;
  const selectedEulerLabel =
    selectedEulerTarget === 'euler_div_3' ? `Euler div_3 (${eulerDiv3Decimal})` : `Euler 3 ∤ N (${eulerDecimal})`;
  const cmpEuler = selected.kind === 'concrete' ? compareRational(selected.abundancy, selectedEulerCeiling) : null;

  return (
    <section
      class="island-panel"
      aria-labelledby="bipartition-island-heading"
      data-reduced-motion={reducedMotion ? 'true' : 'false'}
    >
      <div class="island-header">
        <h3 id="bipartition-island-heading" style={{ margin: 0 }}>
          Module 2: Phase 2 Prefix DFS &amp; Pruning Bounds
        </h3>
        <div class="button-group">
          <span class="pill pill-proven">✓ PROVEN · Lean 4</span>
          <span class="pill pill-unverified">⚠ UNVERIFIED rules labeled</span>
        </div>
      </div>

      <p style={{ marginTop: '0.4rem', color: 'var(--text-muted)' }}>
        Expand or collapse DFS prefix branches to inspect exact <code>BigInt</code> rational abundancy checks against{' '}
        <code>bounds_manifest.json</code> (<code>omega(N) &ge; {prasadSunithaBound}</code> for{' '}
        <code>gcd(N, 15) = 1</code>, <code>omega(N) &ge; {hagis1982Bound}</code> unconditionally, Euler ceilings{' '}
        <code>
          {eulerCeilingNum}/{eulerCeilingDen}
        </code>{' '}
        for <code>3 ∤ N</code> and{' '}
        <code>
          {eulerCeilingDiv3Num}/{eulerCeilingDiv3Den}
        </code>{' '}
        for <code>3 | N</code> / unconditional). Proven Lean rules are distinguished from unverified or removed legacy
        heuristics rejected via <code>LeafReason.unsound</code>.
      </p>

      <div class="island-controls">
        <div class="control-group">
          <span class="control-label">Expand / collapse DFS subtrees</span>
          <div class="button-group" role="group" aria-label="Expand or collapse DFS subtrees">
            {allNodes
              .filter((n) => n.expandable)
              .map((n) => {
                const isCollapsed = collapsedIds.includes(n.id);
                return (
                  <button
                    key={n.id}
                    type="button"
                    class="chip-btn"
                    aria-expanded={!isCollapsed}
                    onClick={() => toggleCollapse(n.id)}
                  >
                    {isCollapsed ? `+ Expand ${n.title}` : `− Collapse ${n.title}`}
                  </button>
                );
              })}
          </div>
        </div>
      </div>

      <StepControls
        idPrefix="dfs"
        stepIndex={safeIndex}
        totalSteps={visibleNodes.length}
        stepLabel={selected.title}
        isPlaying={isPlaying}
        reducedMotion={reducedMotion}
        onPrev={() => {
          setIsPlaying(false);
          setSelectedIndex((prev) => (prev - 1 + visibleNodes.length) % visibleNodes.length);
        }}
        onNext={() => {
          setIsPlaying(false);
          setSelectedIndex((prev) => (prev + 1) % visibleNodes.length);
        }}
        onTogglePlay={() => {
          if (!isPlaying && safeIndex >= visibleNodes.length - 1) {
            setSelectedIndex(0);
          }
          setIsPlaying((p) => !p);
        }}
        onReset={() => {
          setIsPlaying(false);
          setCollapsedIds([]);
          setSelectedIndex(0);
        }}
        onToggleReducedMotion={() => setReducedMotion((m) => !m)}
      />

      <div class="svg-stage svg-aspect-dfs" tabIndex={0}>
        <svg viewBox="0 0 820 314" role="group" aria-labelledby="dfs-svg-title dfs-svg-desc">
          <title id="dfs-svg-title">Phase 2 Prefix DFS Tree with Omega Lower Bounds and Verification Badges</title>
          <desc id="dfs-svg-desc">
            Interactive prefix tree grounded in bounds_manifest.json showing unconditional omega(N) &gt;={' '}
            {hagis1982Bound}, coprime-to-15 omega(N) &gt;= {prasadSunithaBound}, Euler ceilings {eulerCeilingNum}/
            {eulerCeilingDen} (3 ∤ N) and {eulerCeilingDiv3Num}/{eulerCeilingDiv3Den} (3 | N / unconditional), proven
            overflow/starvation prunes, unverified/removed heuristic rejection, and Phase 4 handoff.
          </desc>

          {/* Edges */}
          {visibleNodes
            .filter((n) => n.parent)
            .map((n) => {
              const p = nodeMap.get(n.parent!);
              if (!p) return null;
              const isHighlighted = selected.id === n.id || selected.id === p.id;
              return (
                <line
                  key={`${p.id}-${n.id}`}
                  x1={p.x}
                  y1={p.y + 30}
                  x2={n.x}
                  y2={n.y - 30}
                  stroke={isHighlighted ? '#1d4ed8' : '#94a3b8'}
                  stroke-width={isHighlighted ? '2.5' : '1.75'}
                  stroke-dasharray={n.badge === 'unverified' ? '6 3' : undefined}
                />
              );
            })}

          {/* Nodes */}
          {visibleNodes.map((node, idx) => {
            const isSelected = idx === safeIndex;
            const c = getNodeStyle(node.badge, isSelected);
            const isCollapsed = collapsedIds.includes(node.id);
            return (
              <g
                key={node.id}
                ref={(el) => {
                  nodeRefs.current[idx] = el;
                }}
                class={`svg-node ${isSelected ? 'svg-node-active' : ''}`}
                role="button"
                tabIndex={isSelected ? 0 : -1}
                aria-pressed={isSelected}
                onClick={() => {
                  setSelectedIndex(idx);
                  setIsPlaying(false);
                }}
                onKeyDown={(e) => {
                  const ev = e as unknown as KeyboardEvent;
                  if (ev.key === 'Enter' || ev.key === ' ') {
                    ev.preventDefault();
                    setSelectedIndex(idx);
                    if (node.expandable) toggleCollapse(node.id);
                  } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                    ev.preventDefault();
                    focusNode(idx + 1);
                  } else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowUp') {
                    ev.preventDefault();
                    focusNode(idx - 1);
                  } else if (ev.key === 'Home') {
                    ev.preventDefault();
                    focusNode(0);
                  } else if (ev.key === 'End') {
                    ev.preventDefault();
                    focusNode(visibleNodes.length - 1);
                  }
                }}
              >
                <rect
                  x={node.x - 90}
                  y={node.y - 30}
                  width="180"
                  height="60"
                  rx="9"
                  fill={c.fill}
                  stroke={c.stroke}
                  stroke-width={isSelected ? '3.25' : '1.75'}
                  stroke-dasharray={c.dash}
                />
                <text x={node.x} y={node.y - 12} text-anchor="middle" font-size="10" font-weight="700" fill={c.text}>
                  {node.badgeLabel}
                  {node.expandable ? (isCollapsed ? ' [+]' : ' [−]') : ''}
                </text>
                <text x={node.x} y={node.y + 4} text-anchor="middle" font-size="12" font-weight="700" fill={c.text}>
                  {node.title}
                </text>
                <text
                  x={node.x}
                  y={node.y + 20}
                  text-anchor="middle"
                  font-size="10.5"
                  font-family="monospace"
                  fill={c.text}
                >
                  {node.subtitle}
                </text>
              </g>
            );
          })}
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
          <strong>{selected.title}</strong>
          <span class={pillClassFor(selected.badge)}>{selected.badgeLabel}</span>
        </div>

        <p style={{ margin: '0.55rem 0' }}>{selected.explanation}</p>

        <div class="detail-grid" style={{ fontSize: '0.875rem' }}>
          <div>
            <strong>Prefix N_L:</strong> <code>{selected.nL}</code>
          </div>
          <div>
            <strong>Exact Rational Abundancy:</strong>{' '}
            {selected.kind === 'concrete' ? (
              <code>
                {selected.abundancy.num.toString()}/{selected.abundancy.den.toString()} (≈{' '}
                {formatRationalDecimal(selected.abundancy, 6)})
              </code>
            ) : (
              <span class="pill pill-neutral">{selected.illustrativeLabel}</span>
            )}
          </div>
          <div>
            <strong>Exact Comparisons:</strong>{' '}
            {selected.kind === 'concrete' && cmpOverflow !== null && cmpEuler !== null ? (
              <code>
                {cmpOverflow > 0 ? '>' : cmpOverflow < 0 ? '<' : '='} overflow ({overflowDecimal}),{' '}
                {cmpEuler > 0 ? '>' : cmpEuler < 0 ? '<' : '='} {selectedEulerLabel}
              </code>
            ) : (
              <span>{selected.kind === 'schematic' ? selected.illustrativeComparison : ''}</span>
            )}
          </div>
          <div>
            <strong>omega(N) Bound:</strong> <span>{selected.omegaRule}</span>
          </div>
          <div>
            <strong>Theorem / Verification Status:</strong> <code>{selected.theoremOrStatus}</code>
          </div>
        </div>

        <p style={{ margin: '0.65rem 0 0', fontSize: '0.85rem', color: 'var(--text-muted)' }}>
          Bipartition handoff theorem:{' '}
          <a href={bipartitionUrl} rel="noopener noreferrer">
            <code>{bipartitionTheorem}</code>
          </a>{' '}
          (SHA-256: <span class="hash">{bipartitionChecksum.slice(0, 14)}…</span>)
        </p>
      </div>

      {/* Synchronized tabular inspection view */}
      <div class="table-wrap synced-table-wrap">
        <table aria-label="Phase 2 DFS nodes, exact rational abundancies, and verification status">
          <thead>
            <tr>
              <th scope="col">DFS Node</th>
              <th scope="col">Exact Rational sigma(N_L)/N_L</th>
              <th scope="col">Verification Badge</th>
              <th scope="col">Lean Theorem or Unverified Rule</th>
            </tr>
          </thead>
          <tbody>
            {visibleNodes.map((node, idx) => {
              const isCurrent = idx === safeIndex;
              return (
                <tr key={node.id} class={isCurrent ? 'row-highlight-active' : undefined}>
                  <td>
                    <button
                      type="button"
                      class="table-select-btn"
                      aria-current={isCurrent ? 'step' : undefined}
                      onClick={() => {
                        setSelectedIndex(idx);
                        setIsPlaying(false);
                      }}
                    >
                      {node.title}
                    </button>
                  </td>
                  <td>
                    {node.kind === 'concrete' ? (
                      <code>
                        {node.abundancy.num.toString()}/{node.abundancy.den.toString()} (
                        {formatRationalDecimal(node.abundancy, 6)})
                      </code>
                    ) : (
                      <span class="pill pill-neutral">{node.illustrativeLabel}</span>
                    )}
                  </td>
                  <td>
                    <span class={pillClassFor(node.badge)}>{node.badgeLabel}</span>
                  </td>
                  <td>
                    <code>{node.theoremOrStatus}</code>
                  </td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>
    </section>
  );
}
