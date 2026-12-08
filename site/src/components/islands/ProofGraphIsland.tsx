import { useState, useMemo } from 'preact/hooks';
import type { LeanModuleNode } from '../../lib/leanGraph';

export interface ProofGraphProps {
  nodes: LeanModuleNode[];
}

const COL_X = [88, 268, 456, 644, 830];
const ROW_Y = [64, 134, 204, 274, 344];
const NODE_HALF_W = 78;
const LAYER_HEADERS = [
  'Layer 0: Basic',
  'Layer 1: Pure',
  'Layer 2: QPN',
  'Layer 3: Engine',
  'FFI & Cert',
];

export default function ProofGraphIsland({ nodes }: ProofGraphProps) {
  const [selectedId, setSelectedId] = useState<string>('Obstruction');
  const nodeMap = useMemo(() => new Map(nodes.map((n) => [n.id, n])), [nodes]);
  const selected = nodeMap.get(selectedId) ?? nodes[0];

  const { upstream, downstream } = useMemo(() => {
    const up = new Set<string>(selected.imports);
    const down = new Set<string>(
      nodes.filter((n) => n.imports.includes(selected.id)).map((n) => n.id),
    );
    return { upstream: up, downstream: down };
  }, [nodes, selected]);

  const selectByOffset = (delta: number) => {
    const idx = nodes.findIndex((n) => n.id === selectedId);
    const nextIdx = (idx + delta + nodes.length) % nodes.length;
    setSelectedId(nodes[nextIdx].id);
  };

  return (
    <section class="island-panel" aria-labelledby="proof-graph-heading">
      <h3 id="proof-graph-heading" style={{ marginTop: 0 }}>
        Interactive Lean 4 Proof Dependency Graph
      </h3>
      <p style={{ marginTop: 0, color: 'var(--text-muted)' }}>
        Select a Lean 4 module node (click or arrow keys) to highlight its direct imports (blue) and downstream
        dependents (green), and inspect the verified theorems from <code>proof_manifest.json</code>.
      </p>

      <div class="island-controls">
        <div class="control-group">
          <label for="module-select">Jump to Lean module</label>
          <select
            id="module-select"
            class="control-select"
            value={selectedId}
            onChange={(e) => setSelectedId((e.target as HTMLSelectElement).value)}
          >
            {nodes.map((n) => (
              <option key={n.id} value={n.id}>
                {n.layer} — {n.label} ({n.theorems.length} theorems)
              </option>
            ))}
          </select>
        </div>
        <div style={{ display: 'flex', gap: '0.5rem', flexWrap: 'wrap', alignItems: 'center', fontSize: '0.82rem' }}>
          <span class="pill pill-neutral">Selected</span>
          <span class="pill" style={{ background: '#dbeafe', color: '#1e3a8a', borderColor: '#93c5fd' }}>
            Upstream Import
          </span>
          <span class="pill pill-proven">Downstream Dependent</span>
          <span class="pill pill-conjectural">Conjectural (Disabled)</span>
        </div>
      </div>

      <div class="svg-stage">
        <svg
          viewBox="0 0 920 392"
          role="img"
          aria-label="Lean 4 module dependency graph across layers Basic, Pure, QPN, Engine, and FFI"
        >
          {/* Layer headers */}
          {LAYER_HEADERS.map((hdr, idx) => (
            <text
              key={hdr}
              x={COL_X[idx]}
              y="26"
              text-anchor="middle"
              font-size="11.5"
              font-weight="700"
              fill="#334155"
            >
              {hdr}
            </text>
          ))}

          {/* Edges */}
          {nodes.flatMap((node) =>
            node.imports.map((impId) => {
              const src = nodeMap.get(impId);
              if (!src) return null;
              const x1 = COL_X[src.col] + NODE_HALF_W;
              const y1 = ROW_Y[src.row];
              const x2 = COL_X[node.col] - NODE_HALF_W;
              const y2 = ROW_Y[node.row];
              const isUp = node.id === selected.id;
              const isDown = src.id === selected.id;
              const stroke = isUp ? '#1d4ed8' : isDown ? '#15803d' : '#cbd5e1';
              const width = isUp || isDown ? 2.4 : 1.2;
              return (
                <path
                  key={`${src.id}->${node.id}`}
                  d={`M ${x1} ${y1} C ${(x1 + x2) / 2} ${y1}, ${(x1 + x2) / 2} ${y2}, ${x2} ${y2}`}
                  fill="none"
                  stroke={stroke}
                  stroke-width={width}
                  opacity={isUp || isDown ? 1 : 0.7}
                />
              );
            }),
          )}

          {/* Module Nodes */}
          {nodes.map((node) => {
            const x = COL_X[node.col];
            const y = ROW_Y[node.row];
            const isSelected = node.id === selected.id;
            const isUp = upstream.has(node.id);
            const isDown = downstream.has(node.id);
            const isConjectural = node.theorems.some((t) => t.status === 'conjectural');

            let fill = '#ffffff';
            let stroke = '#94a3b8';
            let textColor = '#0f172a';

            if (isConjectural) {
              fill = '#f3e8ff';
              stroke = '#7e22ce';
              textColor = '#581c87';
            }
            if (isUp) {
              fill = '#dbeafe';
              stroke = '#1d4ed8';
              textColor = '#1e3a8a';
            }
            if (isDown) {
              fill = '#dcfce7';
              stroke = '#15803d';
              textColor = '#14532d';
            }
            if (isSelected) {
              fill = '#1e293b';
              stroke = '#0f172a';
              textColor = '#ffffff';
            }

            return (
              <g
                key={node.id}
                class="svg-node"
                role="button"
                tabIndex={0}
                aria-label={`${node.label}, ${node.layer}, ${node.theorems.length} manifest theorems`}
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
                  x={x - NODE_HALF_W}
                  y={y - 22}
                  width={NODE_HALF_W * 2}
                  height="44"
                  rx="8"
                  fill={fill}
                  stroke={stroke}
                  stroke-width={isSelected ? '3' : '1.75'}
                />
                <text x={x} y={y - 3} text-anchor="middle" font-size="10.8" font-weight="700" fill={textColor}>
                  {node.label}
                </text>
                <text x={x} y={y + 13} text-anchor="middle" font-size="10" font-family="monospace" fill={textColor}>
                  {node.theorems.length} thm{node.theorems.length === 1 ? '' : 's'}
                </text>
              </g>
            );
          })}
        </svg>
      </div>

      <div class="detail-box" aria-live="polite">
        <div style={{ display: 'flex', flexWrap: 'wrap', justifyContent: 'space-between', gap: '0.5rem', alignItems: 'center' }}>
          <div>
            <strong>{selected.label}</strong>{' '}
            <a href={selected.sourceUrl} rel="noopener noreferrer">
              <code>{selected.file}</code>
            </a>
          </div>
          <span class="pill pill-neutral">{selected.layer}</span>
        </div>

        <p style={{ margin: '0.5rem 0 0.75rem' }}>{selected.summary}</p>

        {selected.fileChecksum && (
          <p style={{ margin: '0 0 0.75rem', fontSize: '0.85rem', color: 'var(--text-muted)' }}>
            File SHA-256: <span class="hash">{selected.fileChecksum}</span>
          </p>
        )}

        {selected.theorems.length > 0 ? (
          <ul style={{ margin: 0, paddingLeft: '1.2rem', fontSize: '0.88rem' }}>
            {selected.theorems.map((t) => (
              <li key={t.name} style={{ marginBottom: '0.3rem' }}>
                <code>{t.name}</code>{' '}
                <span class={t.status === 'proven' ? 'pill pill-proven' : 'pill pill-conjectural'}>
                  {t.status}
                </span>
                {t.hypothesis_dependency ? ` (depends on ${t.hypothesis_dependency})` : ''}
              </li>
            ))}
          </ul>
        ) : (
          <p style={{ margin: 0, fontSize: '0.88rem', color: 'var(--text-muted)' }}>
            Core definitions module imported across higher proof layers (no standalone theorem rows in{' '}
            <code>proof_manifest.json</code>).
          </p>
        )}
      </div>
    </section>
  );
}
