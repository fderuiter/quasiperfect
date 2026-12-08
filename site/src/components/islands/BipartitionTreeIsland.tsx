import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import { compareRational, formatRationalDecimal, makeRational, type Rational } from '../../lib/bigintMath';
import StepControls, { useReducedMotionPreference } from './StepControls';

export interface BipartitionTreeProps {
  prefixStopThreshold: number;
  eulerCeilingNum: number;
  eulerCeilingDen: number;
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

type VerificationBadge = 'proven' | 'unverified' | 'conjectural' | 'active' | 'handoff';

interface DfsTreeNode {
  id: string;
  parent?: string;
  x: number;
  y: number;
  title: string;
  subtitle: string;
  badge: VerificationBadge;
  badgeLabel: string;
  nL: string;
  sigmaNum: bigint;
  sigmaDen: bigint;
  omegaRule: string;
  rule: string;
  theoremOrStatus: string;
  explanation: string;
  expandable?: boolean;
}

export default function BipartitionTreeIsland({
  prefixStopThreshold,
  eulerCeilingNum,
  eulerCeilingDen,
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
  const overflowThreshold: Rational = useMemo(
    () => makeRational(BigInt(overflowNum), BigInt(overflowDen)),
    [overflowNum, overflowDen],
  );

  const eulerDecimal = formatRationalDecimal(eulerCeiling, 4);
  const overflowDecimal = formatRationalDecimal(overflowThreshold, 6);

  const allNodes: DfsTreeNode[] = useMemo(
    () => [
      {
        id: 'root',
        x: 410,
        y: 44,
        title: 'Root: N_L = 1',
        subtitle: 'omega(N) >= ' + hagis1982Bound + ' (all QPN)',
        badge: 'active',
        badgeLabel: '● ACTIVE',
        nL: '1',
        sigmaNum: 1n,
        sigmaDen: 1n,
        omegaRule: `Unconditional: omega(N) >= ${hagis1982Bound} (Hagis & Cohen, 1982)`,
        rule: 'Odd-square prefix root; expands coprime admissible prime powers p^(2e)',
        theoremOrStatus: 'UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound',
        explanation: `Phase 2 DFS begins at N_L = 1 with the unconditional Hagis-Cohen lower bound omega(N) >= ${hagis1982Bound} (manifest key hagis1982). Branching splits on whether 3 or 5 divides N.`,
        expandable: true,
      },
      {
        id: 'branch_3_4',
        parent: 'root',
        x: 205,
        y: 142,
        title: '3^4 = 81 (3 | N)',
        subtitle: 'sigma(81)/81 = 121/81',
        badge: 'active',
        badgeLabel: '● ACTIVE',
        nL: '81 (3^4)',
        sigmaNum: 121n,
        sigmaDen: 81n,
        omegaRule: `3 | N branch: omega(N) >= ${hagis1982Bound} (baseline_component_bound_qpn)`,
        rule: 'Admissible: 121 = 11^2 (11 ≡ 3 mod 8); expands children',
        theoremOrStatus: 'UALBF.Engine.baseline_component_bound_qpn',
        explanation:
          '3^2 = 9 is already pruned in Phase 1 (sigma(9) = 13 ≡ 5 mod 8), so the smallest 3-divisible prefix is 3^4 = 81 with exact rational abundancy 121/81.',
        expandable: true,
      },
      {
        id: 'branch_coprime_15',
        parent: 'root',
        x: 615,
        y: 142,
        title: 'gcd(N, 15) = 1: 7^2',
        subtitle: 'omega(N) >= ' + prasadSunithaBound + ' · 57/49',
        badge: 'active',
        badgeLabel: '● ACTIVE',
        nL: '49 (7^2)',
        sigmaNum: 57n,
        sigmaDen: 49n,
        omegaRule: `gcd(N, 15) = 1: omega(N) >= ${prasadSunithaBound} (Prasad & Sunitha, 2017); div_5_coprime_3 >= ${div5Coprime3Bound}`,
        rule: `Prasad-Sunitha omega(N) >= ${prasadSunithaBound} & Euler ceiling ${eulerCeilingNum}/${eulerCeilingDen}`,
        theoremOrStatus: 'UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound',
        explanation: `When gcd(N, 15) = 1, Lean proves omega(N) >= ${prasadSunithaBound} and head-tail totient bound N/phi(N) < ${eulerCeilingNum}/${eulerCeilingDen} (${eulerDecimal}). Note: sigma(7^2) = 57 = 3 * 19 (19 ≡ 3 mod 8).`,
        expandable: true,
      },
      {
        id: 'overflow_kill',
        parent: 'branch_3_4',
        x: 92,
        y: 256,
        title: 'Overflow Kill',
        subtitle: '> ' + overflowNum + '/' + overflowDen,
        badge: 'proven',
        badgeLabel: '✓ PROVEN PRUNE',
        nL: '3^4 * 5^4 * 7^2 * 11^2',
        sigmaNum: 725209561n,
        sigmaDen: 300125025n,
        omegaRule: `Exceeds exact overflow_threshold ${overflowNum}/${overflowDen}`,
        rule: `Exact BigInt abundancy > ${overflowDecimal} (monotonicity kill)`,
        theoremOrStatus: 'UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound',
        explanation: `Adding coprime factors strictly increases sigma(N)/N. Exact rational comparison proves 725209561/300125025 > ${overflowNum}/${overflowDen}, so no suffix can satisfy sigma(N) = 2N + 1.`,
      },
      {
        id: 'unverified_cdg',
        parent: 'branch_3_4',
        x: 278,
        y: 256,
        title: 'CDG / Rule B Prune',
        subtitle: 'Rejected by checkCert',
        badge: 'unverified',
        badgeLabel: '⚠ UNVERIFIED',
        nL: 'Prototype-only branch',
        sigmaNum: 121n,
        sigmaDen: 81n,
        omegaRule: 'No Lean proof for engine forced-cascade / Rule B elimination',
        rule: 'Unverified prototype heuristic (rejected unconditionally by checkCert)',
        theoremOrStatus: 'UNVERIFIED (TCB.md:L10, Schema.lean LeafReason.unsound)',
        explanation:
          'CDG forced-cascade treats primes dividing sigma(N) as forced into N, and Rule B pruning lacks proof-tree soundness. Both are explicitly marked unverified and unconditionally rejected by checkCert.',
      },
      {
        id: 'starvation_prune',
        parent: 'branch_coprime_15',
        x: 472,
        y: 256,
        title: 'Starvation + Euler',
        subtitle: 'Ceiling ' + eulerCeilingNum + '/' + eulerCeilingDen,
        badge: 'proven',
        badgeLabel: '✓ PROVEN PRUNE',
        nL: 'Sparse coprime-15 prefix',
        sigmaNum: 19n,
        sigmaDen: 10n,
        omegaRule: `Cannot reach abundancy 2 under Fixed64 tail & Euler ceiling ${eulerCeilingNum}/${eulerCeilingDen}`,
        rule: 'Abundancy starvation + Prasad-Sunitha component lower bound',
        theoremOrStatus: 'UALBF.QPN.AbundancyBound.abundancy_starvation',
        explanation: `Exact rational comparison against the conservative Fixed64 static suffix upper bound proves prefix * tail < 2, eliminating the subtree soundly. (ABC conjectural ceiling 10^${conjecturalCeilingLog10} is active=${String(conjecturalActive)} and excluded.)`,
      },
      {
        id: 'phase4_handoff',
        parent: 'branch_coprime_15',
        x: 688,
        y: 256,
        title: 'Phase 4 Handoff',
        subtitle: 'N_L >= ' + prefixStopThreshold.toExponential(0),
        badge: 'handoff',
        badgeLabel: '→ PHASE 4',
        nL: `>= ${prefixStopThreshold.toLocaleString()}`,
        sigmaNum: 199n,
        sigmaDen: 100n,
        omegaRule: `Survives omega(N) >= ${prasadSunithaBound} & abundancy window`,
        rule: 'Hands surviving coprime prefix N_L to Phase 4 exact ray-casting',
        theoremOrStatus: bipartitionTheorem,
        explanation: `Once N_L crosses prefix_stop_threshold (${prefixStopThreshold.toLocaleString()}), Phase 2 stops expanding and emits N_L to Phase 4 ray-casting. Note: prototype coverage is incomplete and does not establish a lower bound on N.`,
      },
    ],
    [
      hagis1982Bound,
      prasadSunithaBound,
      div5Coprime3Bound,
      eulerCeilingNum,
      eulerCeilingDen,
      eulerDecimal,
      overflowNum,
      overflowDen,
      overflowDecimal,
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

  const selectedRational = makeRational(selected.sigmaNum, selected.sigmaDen);
  const cmpOverflow = compareRational(selectedRational, overflowThreshold);
  const cmpEuler = compareRational(selectedRational, eulerCeiling);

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
        <code>gcd(N, 15) = 1</code>, <code>omega(N) &ge; {hagis1982Bound}</code> unconditionally, Euler ceiling{' '}
        <code>
          {eulerCeilingNum}/{eulerCeilingDen}
        </code>
        ). Proven Lean rules are distinguished from unverified prototype heuristics (CDG forced-cascade, Rule B).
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
            {hagis1982Bound}, coprime-to-15 omega(N) &gt;= {prasadSunithaBound}, Euler ceiling {eulerCeilingNum}/
            {eulerCeilingDen}, proven overflow/starvation prunes, unverified CDG/Rule B heuristics, and Phase 4 handoff.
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
            <code>
              {selectedRational.num.toString()}/{selectedRational.den.toString()} (≈{' '}
              {formatRationalDecimal(selectedRational, 6)})
            </code>
          </div>
          <div>
            <strong>Exact Comparisons:</strong>{' '}
            <code>
              {cmpOverflow > 0 ? '>' : cmpOverflow < 0 ? '<' : '='} overflow ({overflowDecimal}),{' '}
              {cmpEuler > 0 ? '>' : cmpEuler < 0 ? '<' : '='} Euler ({eulerDecimal})
            </code>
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
              const r = makeRational(node.sigmaNum, node.sigmaDen);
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
                    <code>
                      {r.num.toString()}/{r.den.toString()} ({formatRationalDecimal(r, 4)})
                    </code>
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
