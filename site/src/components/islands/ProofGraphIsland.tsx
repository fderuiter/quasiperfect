import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import type { LeanModuleNode, ProofLayer, TheoremSummary } from '../../lib/leanGraph';
import { loadVerifiedTheorems, VERIFIED_MANIFESTS_URL } from '../../lib/proofsDataClient';
import { theoremSlug, theoremSourceUrl } from '../../lib/theoremUtils';
import StepControls, { useReducedMotionPreference } from './StepControls';

export type ArchitectureMode = 'proof-tree' | 'legacy-ffi';

export interface ProofGraphProps {
  /** Compact TSV lines: id\tlabel\tfile\tlayer\tcol\trow\tsummary\timports(csv)\tfileChecksum\ttheoremCount\thasConjectural(0|1)\ttheorems(name;p|c;hyp joined by |) */
  compactNodes: string;
  /** Newline-separated Lean files grouped into the FFI node */
  compactFfiFiles?: string;
  /** URL to the static verified-manifests.json bundle */
  manifestsUrl?: string;
  checkCertTheoremName: string;
  checkCertChecksum: string;
  checkCertUrl: string;
  checkShardedCertTheoremName: string;
  checkShardedCertChecksum: string;
  checkShardedCertUrl: string;
  witnessSoundnessChecksum: string;
  witnessSoundnessUrl: string;
  primalityCertTheoremName: string;
  compositenessWitnessTheoremName: string;
  schemaUrl: string;
  checkerUrl: string;
}

interface ParsedGraphNode extends LeanModuleNode {
  theoremCount: number;
  hasConjectural: boolean;
}

const CERT_SHARD_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert)Shard\d+\.lean$/;

const PROOF_LAYERS_LIST: readonly ProofLayer[] = [
  'Layer 0: Basic',
  'Layer 1: Pure',
  'Layer 2: QPN',
  'Layer 3: Engine',
  'FFI & Cert',
];

function decodeLayer(raw: string): ProofLayer {
  const idx = Number(raw);
  if (Number.isInteger(idx) && idx >= 0 && idx < PROOF_LAYERS_LIST.length) {
    return PROOF_LAYERS_LIST[idx];
  }
  return raw as ProofLayer;
}

const FOUR_LAYER_LABEL_RE = /^(?:NumberTheory|Quasiperfect|QuasiperfectCerts|Search)\./;

function parseCompactNodes(compactNodes: string): ParsedGraphNode[] {
  if (!compactNodes) return [];
  return compactNodes.split('\n').map((line) => {
    const [
      rawId,
      label,
      rawFile,
      rawLayer,
      colStr,
      rowStr,
      summary,
      importsStr,
      fileChecksum,
      countStr = '0',
      conjStr = '0',
      theoremsStr = '',
    ] = line.split('\t');
    const id = rawId || label.split('.').pop() || label;
    const defaultFile = FOUR_LAYER_LABEL_RE.test(label)
      ? `${label.replace(/\./g, '/')}.lean`
      : `UALBF/${label.replace(/\./g, '/')}.lean`;
    const file = rawFile || defaultFile;
    const layer = decodeLayer(rawLayer);
    const prefix = `UALBF.${label}.`;
    const theorems: TheoremSummary[] = theoremsStr
      ? theoremsStr.split('|').map((entry) => {
          const [rawName, statusCode = 'p', hyp] = entry.split(';');
          const name = rawName.startsWith('~')
            ? `${prefix}${rawName.slice(1)}`
            : rawName.startsWith('^')
              ? `UALBF.${rawName.slice(1)}`
              : rawName;
          return {
            name,
            status: statusCode === 'c' ? 'conjectural' : 'proven',
            ...(hyp ? { hypothesis_dependency: hyp } : {}),
          };
        })
      : [];
    const parsedCount = Number(countStr);
    const theoremCount = Number.isFinite(parsedCount) && parsedCount >= theorems.length ? parsedCount : theorems.length;
    const hasConjectural = conjStr === '1' || theorems.some((t) => t.status === 'conjectural');
    return {
      id,
      label,
      file,
      layer,
      col: Number(colStr),
      row: Number(rowStr),
      summary,
      imports: importsStr ? importsStr.split(',') : [],
      theorems,
      theoremCount,
      hasConjectural,
      fileChecksum,
      sourceUrl: theoremSourceUrl(file),
    };
  });
}

const COL_X = [86, 260, 444, 628, 822];
const ROW_START_Y = 78;
const ROW_STEP_Y = 66;
const getRowY = (row: number): number => ROW_START_Y + row * ROW_STEP_Y;
const NODE_HALF_W = 76;
const LAYER_HEADERS = ['Layer 0: Basic', 'Layer 1: Pure/', 'Layer 2: QPN/', 'Layer 3: Engine/', 'Cert & FFI Boundary'];

const CERT_TREE_CONSTRUCTORS = [
  {
    name: 'CertTree.splitPrimePower',
    detail: 'Exhaustive exact valuation split: ¬(p | N), p^(2e) || N, or p^(2e+2) | N',
    status: 'accepted' as const,
  },
  {
    name: 'CertTree.splitBipartition',
    detail: 'Exhaustive coprime odd-square suffix cases N_R = z^2 with N_L · z^2 ≤ B',
    status: 'accepted' as const,
  },
  {
    name: 'CertTree.shardRef',
    detail:
      'SHA-256-pinned sharded proof-tree bundle reference checked compositionally by checkShardedCert_sound (rejected in monolithic checkCert)',
    status: 'accepted' as const,
  },
  {
    name: 'CertTree.leaf (23 proven LeafReason)',
    detail:
      'targetBound, sieveMod8/3/5, touchardMod24/72, mod16Conservation, eulerCeiling, prasadSunitha, coprime3Omega8, div3Omega7, suffixCongruence, directCheck, …',
    status: 'accepted' as const,
  },
  {
    name: 'CertTree.leaf (LeafReason.unsound)',
    detail:
      'Removed legacy or unverified heuristics (e.g., removed CDG forced-cascade or Rule B pruning) — unconditionally rejected by checkCert',
    status: 'rejected' as const,
  },
];

export default function ProofGraphIsland({
  compactNodes,
  compactFfiFiles = '',
  manifestsUrl,
  checkCertTheoremName,
  checkCertChecksum,
  checkCertUrl,
  checkShardedCertTheoremName,
  checkShardedCertChecksum,
  checkShardedCertUrl,
  witnessSoundnessChecksum,
  witnessSoundnessUrl,
  primalityCertTheoremName,
  compositenessWitnessTheoremName,
  schemaUrl,
  checkerUrl,
}: ProofGraphProps) {
  const nodes = useMemo(() => parseCompactNodes(compactNodes), [compactNodes]);
  const ffiFileSet = useMemo(
    () => new Set(compactFfiFiles ? compactFfiFiles.split('\n').filter(Boolean) : []),
    [compactFfiFiles],
  );
  const resolvedManifestsUrl = manifestsUrl || VERIFIED_MANIFESTS_URL;
  const [mode, setMode] = useState<ArchitectureMode>('proof-tree');
  const [selectedIndex, setSelectedIndex] = useState<number>(() => {
    const certIdx = nodes.findIndex((n) => n.id === 'Soundness');
    return certIdx >= 0 ? certIdx : 0;
  });
  const [isPlaying, setIsPlaying] = useState<boolean>(false);
  const [reducedMotion, setReducedMotion] = useState<boolean>(false);
  const [hydratedTheoremsByNode, setHydratedTheoremsByNode] = useState<Map<string, TheoremSummary[]> | null>(null);
  const [loadState, setLoadState] = useState<'idle' | 'loading' | 'loaded' | 'error'>('idle');
  const nodeRefs = useRef<Array<SVGGElement | null>>([]);

  useReducedMotionPreference(setReducedMotion);

  useEffect(() => {
    let cancelled = false;
    setLoadState('loading');
    loadVerifiedTheorems(resolvedManifestsUrl)
      .then((allTheorems) => {
        if (cancelled) return;
        const fileToNodeId = new Map<string, string>();
        for (const node of nodes) {
          if (node.id !== 'FFI') {
            fileToNodeId.set(node.file, node.id);
          }
        }
        const byNode = new Map<string, TheoremSummary[]>();
        for (const t of allTheorems) {
          let targetNodeId = ffiFileSet.has(t.file) ? 'FFI' : fileToNodeId.get(t.file);
          if (!targetNodeId) {
            const shardMatch = t.file.match(CERT_SHARD_RE);
            if (shardMatch) {
              const stem = shardMatch[1];
              targetNodeId = fileToNodeId.get(`${stem}Assembly.lean`) ?? fileToNodeId.get(`${stem}.lean`);
            }
          }
          if (!targetNodeId) continue;
          const list = byNode.get(targetNodeId) ?? [];
          list.push(
            t.hypothesis_dependency
              ? { name: t.name, status: t.status, hypothesis_dependency: t.hypothesis_dependency }
              : { name: t.name, status: t.status },
          );
          byNode.set(targetNodeId, list);
        }
        setHydratedTheoremsByNode(byNode);
        setLoadState('loaded');
      })
      .catch(() => {
        if (!cancelled) {
          setLoadState('error');
        }
      });
    return () => {
      cancelled = true;
    };
  }, [nodes, ffiFileSet, resolvedManifestsUrl]);

  const nodeMap = useMemo(() => new Map(nodes.map((n) => [n.id, n])), [nodes]);
  const selected = nodes[selectedIndex] ?? nodes[0];
  const selectedTheorems = hydratedTheoremsByNode?.get(selected.id) ?? selected.theorems;
  const maxRow = useMemo(() => nodes.reduce((max, n) => Math.max(max, n.row), 4), [nodes]);
  const extraRowsHeight = Math.max(0, maxRow - 4) * ROW_STEP_Y;
  const svgHeight = 432 + extraRowsHeight;
  const proofTcbHeight = 344 + extraRowsHeight;
  const proofBannerY = 386 + extraRowsHeight;
  const proofBannerTextY = 409 + extraRowsHeight;
  const legacyTcbHeight = 390 + extraRowsHeight;
  const legacyBannerY = 384 + extraRowsHeight;
  const legacyBannerTextY = 404 + extraRowsHeight;

  useEffect(() => {
    if (!isPlaying) return;
    const delay = reducedMotion ? 900 : 1600;
    const timer = window.setInterval(() => {
      setSelectedIndex((prev) => {
        if (prev >= nodes.length - 1) {
          setIsPlaying(false);
          return prev;
        }
        return prev + 1;
      });
    }, delay);
    return () => window.clearInterval(timer);
  }, [isPlaying, reducedMotion, nodes.length]);

  const { upstream, downstream } = useMemo(() => {
    const up = new Set<string>(selected.imports);
    const down = new Set<string>(nodes.filter((n) => n.imports.includes(selected.id)).map((n) => n.id));
    return { upstream: up, downstream: down };
  }, [nodes, selected]);

  const isInTcb = (nodeId: string): boolean => {
    if (mode === 'proof-tree') {
      // Proof-Tree Certificate mode: only Lean 4 proof layers & checkCert/Soundness are trusted;
      // Legacy FFI & Rust engine are removed from the TCB!
      return nodeId !== 'FFI' && nodeId !== 'ABCConjecture' && nodeId !== 'ABCBridge';
    }
    // Legacy FFI mode: FFI & Rust runtime are inside the TCB; Soundness checker is bypassed
    return nodeId !== 'ABCConjecture' && nodeId !== 'ABCBridge';
  };

  const focusNode = (idx: number) => {
    const wrapped = (idx + nodes.length) % nodes.length;
    setSelectedIndex(wrapped);
    setIsPlaying(false);
    nodeRefs.current[wrapped]?.focus();
  };

  return (
    <section
      class="island-panel"
      aria-labelledby="proof-graph-heading"
      data-reduced-motion={reducedMotion ? 'true' : 'false'}
    >
      <div class="island-header">
        <h2 id="proof-graph-heading" style={{ margin: 0 }}>
          Module 4: Lean 4 Four-Layer Architecture &amp; <code>checkCert</code> TCB Boundary
        </h2>
        <span class={mode === 'proof-tree' ? 'pill pill-proven' : 'pill pill-unverified'}>
          {mode === 'proof-tree'
            ? '✓ Proof-Tree Mode · Rust & FFI OUTSIDE TCB'
            : '⚠ Legacy FFI Mode · Rust & FFI INSIDE TCB'}
        </span>
      </div>

      <p style={{ marginTop: '0.4rem', color: 'var(--text-muted)' }}>
        Toggle between <strong>Proof-Tree Certificate Mode</strong> and <strong>Legacy FFI Mode</strong> to audit which
        components belong to the Trusted Computing Base (TCB). In Proof-Tree mode, <code>checkCert</code> (
        <code>Checker.lean</code>), <code>{checkCertTheoremName}</code>, <code>{checkShardedCertTheoremName}</code>, and{' '}
        <code>WitnessSoundness</code> remove the Rust engine, Python verifier, and C-FFI from certified bounds and
        witness checks.
      </p>

      <div class="island-controls">
        <div class="control-group">
          <span class="control-label" id="tcb-mode-label">
            Verification Architecture Mode
          </span>
          <div class="button-group" role="group" aria-labelledby="tcb-mode-label">
            <button
              type="button"
              class="chip-btn"
              aria-pressed={mode === 'proof-tree'}
              onClick={() => setMode('proof-tree')}
            >
              ✓ Proof-Tree Certificate Mode (checkCert)
            </button>
            <button
              type="button"
              class="chip-btn"
              aria-pressed={mode === 'legacy-ffi'}
              onClick={() => setMode('legacy-ffi')}
            >
              ⚠ Legacy FFI Mode (Live Search)
            </button>
          </div>
        </div>

        <div class="control-group">
          <label for="module-select">Jump to Lean module</label>
          <select
            id="module-select"
            class="control-select"
            value={selected.id}
            onChange={(e) => {
              const targetId = (e.target as HTMLSelectElement).value;
              const idx = nodes.findIndex((n) => n.id === targetId);
              if (idx >= 0) {
                setSelectedIndex(idx);
                setIsPlaying(false);
              }
            }}
          >
            {nodes.map((n) => (
              <option key={n.id} value={n.id}>
                {n.layer} — {n.label} ({n.theoremCount} theorems)
              </option>
            ))}
          </select>
        </div>
      </div>

      <StepControls
        idPrefix="tcb"
        stepIndex={selectedIndex}
        totalSteps={nodes.length}
        stepLabel={`${selected.layer} · ${selected.label}`}
        isPlaying={isPlaying}
        reducedMotion={reducedMotion}
        onPrev={() => {
          setIsPlaying(false);
          setSelectedIndex((prev) => (prev - 1 + nodes.length) % nodes.length);
        }}
        onNext={() => {
          setIsPlaying(false);
          setSelectedIndex((prev) => (prev + 1) % nodes.length);
        }}
        onTogglePlay={() => {
          if (!isPlaying && selectedIndex >= nodes.length - 1) {
            setSelectedIndex(0);
          }
          setIsPlaying((p) => !p);
        }}
        onReset={() => {
          setIsPlaying(false);
          setMode('proof-tree');
          const certIdx = nodes.findIndex((n) => n.id === 'Soundness');
          setSelectedIndex(certIdx >= 0 ? certIdx : 0);
        }}
        onToggleReducedMotion={() => setReducedMotion((m) => !m)}
      />

      <div class="svg-stage svg-aspect-proof" tabIndex={0}>
        <svg viewBox={`0 0 920 ${svgHeight}`} role="group" aria-labelledby="proof-svg-title proof-svg-desc">
          <title id="proof-svg-title">
            Lean 4 Four-Layer Proof Architecture and TCB Boundary (
            {mode === 'proof-tree' ? 'Proof-Tree Certificate Mode' : 'Legacy FFI Mode'})
          </title>
          <desc id="proof-svg-desc">
            Interactive dependency graph of the four Lean 4 layers (Basic.lean, Pure/, QPN/, Engine/) plus FFI and
            Certificate.Soundness (checkCert), highlighting Trusted Computing Base boundaries in{' '}
            {mode === 'proof-tree'
              ? 'Proof-Tree Certificate mode (Rust engine untrusted)'
              : 'Legacy FFI mode (Rust engine and FFI inside TCB)'}
            .
          </desc>

          {/* TCB Boundary Highlight Box */}
          {mode === 'proof-tree' ? (
            <g>
              <rect
                x="6"
                y="34"
                width="908"
                height={proofTcbHeight}
                rx="12"
                fill="#f0fdf4"
                fill-opacity="0.35"
                stroke="#15803d"
                stroke-width="2"
              />
              <text x="18" y="24" font-size="10" font-weight="700" fill="#14532d">
                ✓ PROOF-TREE MODE: Sole TCB = Lean 4 Kernel + Mathlib4 (checkCert_sound · checkShardedCert_sound ·
                WitnessSoundness)
              </text>
              <rect
                x="6"
                y={proofBannerY}
                width="908"
                height="38"
                rx="8"
                fill="#f8fafc"
                stroke="#64748b"
                stroke-width="1.5"
                stroke-dasharray="6 3"
              />
              <text x="460" y={proofBannerTextY} text-anchor="middle" font-size="11.5" font-weight="700" fill="#334155">
                OUTSIDE TCB (Untrusted Producer): Rust Search Engine (--emit-proof-tree) · C-FFI · Ed25519 Telemetry
              </text>
            </g>
          ) : (
            <g>
              <rect
                x="6"
                y="34"
                width="908"
                height={legacyTcbHeight}
                rx="12"
                fill="#fffbeb"
                fill-opacity="0.45"
                stroke="#b45309"
                stroke-width="2"
                stroke-dasharray="8 4"
              />
              <text x="18" y="24" font-size="11.5" font-weight="700" fill="#78350f">
                ⚠ LEGACY FFI MODE: Expanded TCB includes Lean 4 + C-FFI Boundary + Rust Search Engine + Hash Primitives
              </text>
              <rect
                x="18"
                y={legacyBannerY}
                width="884"
                height="32"
                rx="7"
                fill="#fef3c7"
                stroke="#b45309"
                stroke-width="1.5"
              />
              <text
                x="460"
                y={legacyBannerTextY}
                text-anchor="middle"
                font-size="11.5"
                font-weight="700"
                fill="#78350f"
              >
                ⚠ INSIDE TCB: Rust Search Engine · Lean-to-Rust C-FFI (@[export]) · SHA-256 / FNV-1a Hash Primitives
              </text>
            </g>
          )}

          {/* Layer headers */}
          <g text-anchor="middle" font-size="11" font-weight="700" fill="#334155">
            {LAYER_HEADERS.map((hdr, idx) => (
              <text key={hdr} x={COL_X[idx]} y="50">
                {hdr}
              </text>
            ))}
          </g>

          {/* Edges */}
          <g class="pg-edges" fill="none" stroke="#cbd5e1" stroke-width="1.2">
            {nodes.flatMap((node) =>
              node.imports.map((impId) => {
                const src = nodeMap.get(impId);
                if (!src) return null;
                const x1 = src.col > node.col ? COL_X[src.col] - NODE_HALF_W : COL_X[src.col] + NODE_HALF_W;
                const y1 = getRowY(src.row);
                const x2 = src.col > node.col ? COL_X[node.col] + NODE_HALF_W : COL_X[node.col] - NODE_HALF_W;
                const y2 = getRowY(node.row);
                const isUp = node.id === selected.id;
                const isDown = src.id === selected.id;
                const highlighted = isUp || isDown;
                return (
                  <path
                    key={`${src.id}->${node.id}`}
                    d={`M ${x1} ${y1} C ${(x1 + x2) / 2} ${y1}, ${(x1 + x2) / 2} ${y2}, ${x2} ${y2}`}
                    stroke={isUp ? '#1d4ed8' : isDown ? '#15803d' : undefined}
                    stroke-width={highlighted ? 2.4 : undefined}
                  />
                );
              }),
            )}
          </g>

          {/* Module Nodes */}
          <g class="pg-nodes" text-anchor="middle">
            {nodes.map((node, idx) => {
              const x = COL_X[node.col];
              const y = getRowY(node.row);
              const isSelected = idx === selectedIndex;
              const isUp = upstream.has(node.id);
              const isDown = downstream.has(node.id);
              const isConjectural = node.hasConjectural;
              const nodeInTcb = isInTcb(node.id);
              const isFfiExcluded = mode === 'proof-tree' && node.id === 'FFI';

              let fill = '#ffffff';
              let stroke = '#64748b';
              let textColor = '#0f172a';
              let dash: string | undefined;

              if (isConjectural) {
                fill = '#f3e8ff';
                stroke = '#7e22ce';
                textColor = '#581c87';
                dash = '4 3';
              } else if (isFfiExcluded) {
                fill = '#f1f5f9';
                stroke = '#64748b';
                textColor = '#334155';
                dash = '5 3';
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
                fill = '#0f172a';
                stroke = '#1d4ed8';
                textColor = '#ffffff';
              }

              const statusTag = isConjectural
                ? '◆ CONJ'
                : isFfiExcluded
                  ? 'OUTSIDE TCB'
                  : node.id === 'Soundness'
                    ? '✓ checkCert'
                    : nodeInTcb
                      ? `${node.theoremCount} thm${node.theoremCount === 1 ? '' : 's'}`
                      : 'OUT';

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
                      setIsPlaying(false);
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
                      focusNode(nodes.length - 1);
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
                    stroke-dasharray={dash}
                  />
                  <text class="pg-lbl" x={x} y={y - 3} fill={textColor}>
                    {node.label}
                  </text>
                  <text class="pg-tag" x={x} y={y + 13} fill={textColor}>
                    {statusTag}
                  </text>
                </g>
              );
            })}
          </g>
        </svg>
      </div>

      {/* CertTree Schema & checkCert Soundness Summary Strip */}
      <div class="cert-schema-strip">
        <div
          style={{
            display: 'flex',
            flexWrap: 'wrap',
            justifyContent: 'space-between',
            gap: '0.5rem',
            alignItems: 'center',
            marginBottom: '0.5rem',
          }}
        >
          <strong>
            <code>CertTree</code> Schema, Sharded Bundles &amp; <code>WitnessSoundness</code> Boundary
          </strong>
          <span style={{ fontSize: '0.84rem' }}>
            <a href={schemaUrl} rel="noopener noreferrer">
              <code>Schema.lean</code>
            </a>{' '}
            ·{' '}
            <a href={checkerUrl} rel="noopener noreferrer">
              <code>Checker.lean</code>
            </a>{' '}
            ·{' '}
            <a href={checkCertUrl} rel="noopener noreferrer">
              <code>{checkCertTheoremName}</code>
            </a>{' '}
            (<span class="hash">{checkCertChecksum.slice(0, 12)}…</span>) ·{' '}
            <a href={checkShardedCertUrl} rel="noopener noreferrer">
              <code>{checkShardedCertTheoremName}</code>
            </a>{' '}
            (<span class="hash">{checkShardedCertChecksum.slice(0, 12)}…</span>) ·{' '}
            <a href={witnessSoundnessUrl} rel="noopener noreferrer">
              <code>WitnessSoundness</code>
            </a>{' '}
            (<span class="hash">{witnessSoundnessChecksum.slice(0, 12)}…</span>:{' '}
            <code>{primalityCertTheoremName.split('.').pop()}</code>,{' '}
            <code>{compositenessWitnessTheoremName.split('.').pop()}</code>)
          </span>
        </div>
        <div class="cert-grid">
          {CERT_TREE_CONSTRUCTORS.map((item) => (
            <div key={item.name} class="cert-card">
              <div style={{ display: 'flex', justifyContent: 'space-between', gap: '0.4rem', alignItems: 'center' }}>
                <code>{item.name}</code>
                <span class={item.status === 'accepted' ? 'pill pill-proven' : 'pill pill-pruned'}>
                  {item.status === 'accepted' ? '✓ CHECKED' : '✕ REJECTED'}
                </span>
              </div>
              <p style={{ margin: '0.35rem 0 0', fontSize: '0.82rem', color: 'var(--text-muted)' }}>{item.detail}</p>
            </div>
          ))}
        </div>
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
          <div>
            <strong>{selected.label}</strong>{' '}
            <a href={selected.sourceUrl} rel="noopener noreferrer">
              <code>{selected.file}</code>
            </a>
          </div>
          <div class="button-group">
            <span class="pill pill-neutral">{selected.layer}</span>
            <span class={isInTcb(selected.id) ? 'pill pill-tcb' : 'pill pill-neutral'}>
              {isInTcb(selected.id) ? '● IN TCB' : '○ OUTSIDE TCB'}
            </span>
          </div>
        </div>

        <p style={{ margin: '0.5rem 0 0.75rem' }}>{selected.summary}</p>

        {selected.fileChecksum && (
          <p style={{ margin: '0 0 0.75rem', fontSize: '0.85rem', color: 'var(--text-muted)' }}>
            File SHA-256: <span class="hash">{selected.fileChecksum}</span>
          </p>
        )}

        {selectedTheorems.length > 0 ? (
          <ul style={{ margin: 0, paddingLeft: '1.2rem', fontSize: '0.88rem' }}>
            {selectedTheorems.map((t) => (
              <li key={t.name} style={{ marginBottom: '0.3rem' }}>
                <a href={`#${theoremSlug(t.name)}`}>
                  <code>{t.name}</code>
                </a>{' '}
                <span class={t.status === 'proven' ? 'pill pill-proven' : 'pill pill-conjectural'}>
                  {t.status === 'proven' ? '✓ proven' : '◆ conjectural'}
                </span>
                {t.hypothesis_dependency ? ` (depends on ${t.hypothesis_dependency})` : ''}
              </li>
            ))}
          </ul>
        ) : selected.theoremCount === 0 ? (
          <p style={{ margin: 0, fontSize: '0.88rem', color: 'var(--text-muted)' }}>
            Core definitions module imported across higher proof layers (no standalone theorem rows in{' '}
            <code>proof_manifest.json</code>).
          </p>
        ) : loadState === 'error' ? (
          <p style={{ margin: 0, fontSize: '0.88rem', color: 'var(--danger-text)' }}>
            Unable to load theorem list for <code>{selected.label}</code>. View the full manifest directly at{' '}
            <a href={resolvedManifestsUrl}>
              <code>data/verified-manifests.json</code>
            </a>
            .
          </p>
        ) : (
          <p style={{ margin: 0, fontSize: '0.88rem', color: 'var(--text-muted)' }}>
            Loading {selected.theoremCount} theorem{selected.theoremCount === 1 ? '' : 's'} for{' '}
            <code>{selected.label}</code> from{' '}
            <a href={resolvedManifestsUrl}>
              <code>data/verified-manifests.json</code>
            </a>
            …
          </p>
        )}
      </div>

      {/* Synchronized tabular inspection view */}
      <div class="table-wrap synced-table-wrap">
        <table class="mod-tbl" aria-label="Lean 4 architecture modules and TCB boundary status">
          <thead>
            <tr>
              <th scope="col">Module</th>
              <th scope="col">Layer</th>
              <th scope="col">Manifest Theorems</th>
              <th scope="col">TCB Status ({mode === 'proof-tree' ? 'Proof-Tree' : 'Legacy FFI'})</th>
            </tr>
          </thead>
          <tbody>
            {nodes.map((node, idx) => {
              const isCurrent = idx === selectedIndex;
              const inTcb = isInTcb(node.id);
              const isConjectural = node.hasConjectural;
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
                      {node.label}
                    </button>
                  </td>
                  <td>{node.layer}</td>
                  <td>{node.theoremCount}</td>
                  <td>
                    {isConjectural ? (
                      <span class="pill pill-conjectural">◆ CONJECTURAL (DISABLED)</span>
                    ) : inTcb ? (
                      <span class="pill pill-proven">● IN TCB (Lean-verified)</span>
                    ) : (
                      <span class="pill pill-neutral">○ OUTSIDE TCB</span>
                    )}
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
