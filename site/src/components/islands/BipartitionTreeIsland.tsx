import { useState } from 'preact/hooks';

export interface BipartitionTreeProps {
  prefixStopThreshold: number;
  eulerCeilingNum: number;
  eulerCeilingDen: number;
  overflowNum: number;
  overflowDen: number;
  bipartitionTheorem: string;
  bipartitionChecksum: string;
  bipartitionUrl: string;
}

interface TreeNode {
  id: string;
  x: number;
  y: number;
  title: string;
  subtitle: string;
  status: 'active' | 'pruned' | 'raycast';
  parent?: string;
  nL: string;
  sigmaNL: string;
  abundancy: string;
  rule: string;
  theorem: string;
  explanation: string;
}

export default function BipartitionTreeIsland({
  prefixStopThreshold,
  eulerCeilingNum,
  eulerCeilingDen,
  overflowNum,
  overflowDen,
  bipartitionTheorem,
  bipartitionChecksum,
  bipartitionUrl,
}: BipartitionTreeProps) {
  const eulerRatio = (eulerCeilingNum / eulerCeilingDen).toFixed(4);
  const overflowRatio = (overflowNum / overflowDen).toFixed(6);

  const nodes: TreeNode[] = [
    {
      id: 'root',
      x: 380,
      y: 42,
      title: 'Root: N_L = 1',
      subtitle: 'sigma(N_L) = 1',
      status: 'active',
      nL: '1',
      sigmaNL: '1',
      abundancy: '1.000000',
      rule: 'Initial prefix state (odd perfect square components only)',
      theorem: 'UALBF.QPN.BasicProperties.qpn_is_odd_square',
      explanation:
        'DFS starts from the empty odd-square prefix N_L = 1 and multiplies admissible prime-power components p^(2e) that survived the Phase 1 Legendre-Cattaneo sieve.',
    },
    {
      id: 'p3',
      x: 190,
      y: 132,
      title: 'Branch: 3^2',
      subtitle: 'sigma(9) = 13',
      status: 'pruned',
      parent: 'root',
      nL: '9',
      sigmaNL: '13',
      abundancy: '1.444444',
      rule: 'Pruned by Phase 1 Mod-8 Obstruction (13 = 5 mod 8)',
      theorem: 'UALBF.QPN.Obstruction.legendre_cattaneo_obstruction',
      explanation:
        'Because sigma(3^2) = 13 and 13 = 5 (mod 8), no quasiperfect number can have 3^2 as an exact prime power factor. The branch is eliminated before DFS expansion.',
    },
    {
      id: 'p3_4',
      x: 380,
      y: 132,
      title: 'Branch: 3^4 = 81',
      subtitle: 'sigma(81) = 121 = 11^2',
      status: 'active',
      parent: 'root',
      nL: '81',
      sigmaNL: '121',
      abundancy: '1.493827',
      rule: 'Admissible: 11 = 3 (mod 8), continues prefix DFS',
      theorem: 'UALBF.Engine.Bipartition.prefix_sigma_coprime',
      explanation:
        'sigma(3^4) = 121 = 11^2 has only prime factor 11 = 3 (mod 8). Abundancy 1.4938 < 2.000001 and suffix budget remains feasible.',
    },
    {
      id: 'p5_2',
      x: 575,
      y: 132,
      title: 'Branch: 5^2 = 25',
      subtitle: 'sigma(25) = 31',
      status: 'pruned',
      parent: 'root',
      nL: '25',
      sigmaNL: '31',
      abundancy: '1.240000',
      rule: 'Pruned by Phase 1 Mod-8 Obstruction (31 = 7 mod 8)',
      theorem: 'UALBF.QPN.Obstruction.legendre_cattaneo_obstruction',
      explanation: 'sigma(5^2) = 31 is prime with 31 = 7 (mod 8), violating the Legendre-Cattaneo obstruction.',
    },
    {
      id: 'overflow',
      x: 220,
      y: 230,
      title: 'Overflow Kill',
      subtitle: 'sigma(N_L)/N_L > ' + overflowRatio,
      status: 'pruned',
      parent: 'p3_4',
      nL: '3^4 * 5^4 * 7^2 * ...',
      sigmaNL: 'Abundancy > ' + overflowRatio,
      abundancy: '> ' + overflowRatio,
      rule: `Pruned by Abundancy Overflow (${overflowNum}/${overflowDen})`,
      theorem: 'UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound',
      explanation:
        'Any extension of N_L can only increase sigma(N)/N. Once prefix abundancy exceeds the verified overflow threshold, no coprime suffix N_R can yield sigma(N) = 2N + 1.',
    },
    {
      id: 'starved',
      x: 380,
      y: 230,
      title: 'Starvation Prune',
      subtitle: 'Max tail < 2',
      status: 'pruned',
      parent: 'p3_4',
      nL: 'Large sparse prefix',
      sigmaNL: 'Prefix * tail_bound < 2',
      abundancy: `< 2.000000 (Euler ceiling ${eulerRatio})`,
      rule: 'Pruned by Abundancy Starvation (static suffix upper bound)',
      theorem: 'UALBF.QPN.AbundancyBound.abundancy_starvation',
      explanation:
        'Even multiplying by the conservative Fixed64 static suffix bound from bounds_manifest.json cannot reach abundancy 2, so the subtree is pruned.',
    },
    {
      id: 'raycast',
      x: 560,
      y: 230,
      title: 'Phase 4: Ray-Cast',
      subtitle: `N_L >= ${prefixStopThreshold.toLocaleString()}`,
      status: 'raycast',
      parent: 'p3_4',
      nL: `Prefix >= ${prefixStopThreshold.toExponential(0)}`,
      sigmaNL: 's_L = sigma(N_L)',
      abundancy: '1.99 < sigma(N_L)/N_L < 2',
      rule: 'Solve N_R * 2 N_L = -1 (mod s_L) via Tonelli-Shanks + CRT',
      theorem: bipartitionTheorem,
      explanation:
        'Once N_L crosses prefix_stop_threshold, the suffix N_R = z^2 must satisfy z^2 = -(2 N_L)^(-1) (mod sigma(N_L)). Note: no_solution_no_qpn justifies discarding individual suffixes, but the prototype ray-casting stage has not run to completion.',
    },
  ];

  const [selectedId, setSelectedId] = useState<string>('raycast');
  const selected = nodes.find((n) => n.id === selectedId) ?? nodes[0];
  const nodeMap = new Map(nodes.map((n) => [n.id, n]));

  const selectByOffset = (delta: number) => {
    const idx = nodes.findIndex((n) => n.id === selectedId);
    const nextIdx = (idx + delta + nodes.length) % nodes.length;
    setSelectedId(nodes[nextIdx].id);
  };

  const getColors = (status: TreeNode['status'], isSelected: boolean) => {
    if (status === 'pruned') {
      return { fill: '#fee2e2', stroke: isSelected ? '#7f1d1d' : '#dc2626', text: '#7f1d1d' };
    }
    if (status === 'raycast') {
      return { fill: '#dcfce7', stroke: isSelected ? '#14532d' : '#16a34a', text: '#14532d' };
    }
    return { fill: '#dbeafe', stroke: isSelected ? '#1e3a8a' : '#2563eb', text: '#1e3a8a' };
  };

  return (
    <section class="island-panel" aria-labelledby="bipartition-island-heading">
      <h3 id="bipartition-island-heading" style={{ marginTop: 0 }}>
        Interactive Prefix-Suffix Bipartition Tree (Phases 2 &amp; 4)
      </h3>
      <p style={{ marginTop: 0, color: 'var(--text-muted)' }}>
        Click any node or use the keyboard controls to inspect how <code>N = N_L * N_R</code> with{' '}
        <code>gcd(N_L, N_R) = 1</code> is expanded, pruned, or handed to the ray-casting congruence solver.
      </p>

      <div class="island-controls">
        <div class="button-group" role="group" aria-label="Select bipartition tree node">
          {nodes.map((node) => (
            <button
              key={node.id}
              type="button"
              class="chip-btn"
              aria-pressed={selectedId === node.id}
              onClick={() => setSelectedId(node.id)}
            >
              {node.title}
            </button>
          ))}
        </div>
      </div>

      <div class="svg-stage" tabIndex={0}>
        <svg
          viewBox="0 0 760 286"
          role="group"
          aria-label="Prefix-suffix bipartition tree diagram showing root, mod-8 pruned branches, abundancy pruning, and Phase 4 ray-casting"
        >
          {/* Edges */}
          {nodes
            .filter((n) => n.parent)
            .map((n) => {
              const p = nodeMap.get(n.parent!);
              if (!p) return null;
              const isHighlighted = selectedId === n.id || selectedId === p.id;
              return (
                <line
                  key={`${p.id}-${n.id}`}
                  x1={p.x}
                  y1={p.y + 26}
                  x2={n.x}
                  y2={n.y - 26}
                  stroke={isHighlighted ? '#1d4ed8' : '#94a3b8'}
                  stroke-width={isHighlighted ? '2.5' : '1.75'}
                />
              );
            })}

          {/* Nodes */}
          {nodes.map((node) => {
            const isSelected = node.id === selectedId;
            const c = getColors(node.status, isSelected);
            return (
              <g
                key={node.id}
                class="svg-node"
                role="button"
                tabIndex={0}
                aria-pressed={isSelected}
                onClick={() => setSelectedId(node.id)}
                onKeyDown={(e) => {
                  const ev = e as unknown as KeyboardEvent;
                  if (ev.key === 'Enter' || ev.key === ' ') {
                    ev.preventDefault();
                    setSelectedId(node.id);
                  } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                    ev.preventDefault();
                    selectByOffset(1);
                  } else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowUp') {
                    ev.preventDefault();
                    selectByOffset(-1);
                  }
                }}
              >
                <rect
                  x={node.x - 84}
                  y={node.y - 26}
                  width="168"
                  height="52"
                  rx="9"
                  fill={c.fill}
                  stroke={c.stroke}
                  stroke-width={isSelected ? '3' : '1.75'}
                />
                <text x={node.x} y={node.y - 5} text-anchor="middle" font-size="12.5" font-weight="700" fill={c.text}>
                  {node.title}
                </text>{' '}
                <text
                  x={node.x}
                  y={node.y + 14}
                  text-anchor="middle"
                  font-size="11"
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
          <span
            class={
              selected.status === 'pruned'
                ? 'pill pill-pruned'
                : selected.status === 'raycast'
                  ? 'pill pill-proven'
                  : 'pill pill-neutral'
            }
          >
            {selected.rule}
          </span>
        </div>

        <p style={{ margin: '0.6rem 0' }}>{selected.explanation}</p>

        <div class="detail-grid" style={{ fontSize: '0.875rem' }}>
          <div>
            <strong>Prefix N_L:</strong> <code>{selected.nL}</code>
          </div>
          <div>
            <strong>sigma(N_L):</strong> <code>{selected.sigmaNL}</code>
          </div>
          <div>
            <strong>Abundancy:</strong> <code>{selected.abundancy}</code>
          </div>
          <div>
            <strong>Linked Lean Theorem:</strong> <code>{selected.theorem}</code>
          </div>
        </div>

        <p style={{ margin: '0.65rem 0 0', fontSize: '0.85rem', color: 'var(--text-muted)' }}>
          Bipartition congruence theorem:{' '}
          <a href={bipartitionUrl} rel="noopener noreferrer">
            <code>{bipartitionTheorem}</code>
          </a>{' '}
          (SHA-256: <span class="hash">{bipartitionChecksum.slice(0, 14)}…</span>)
        </p>
      </div>
    </section>
  );
}
