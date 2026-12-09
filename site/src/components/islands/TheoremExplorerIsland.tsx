import { useEffect, useMemo, useRef, useState } from 'preact/hooks';
import type { ModuleFilterOption, ProofLayer } from '../../lib/leanGraph';
import { theoremSlug, theoremSourceUrl } from '../../lib/theoremUtils';

export type StatusFilter = 'all' | 'proven' | 'conjectural';
export type SortKey = 'name' | 'file' | 'status';
export type SortDirection = 'asc' | 'desc';

export interface FileModuleInfo {
  file: string;
  moduleId: string;
  moduleLabel: string;
  layer: ProofLayer;
  checksum?: string;
}

export interface FfiBindingView {
  section: string;
  lean_symbols: string[];
  rust_functions: string[];
  lean_files: string[];
  rust_files: string[];
}

export interface TheoremExplorerProps {
  /** Compact TSV lines: name\tfileIdx\tstatusCode(p|c)\tchecksumOverride\thypothesisDependency */
  compactTheorems: string;
  /** Compact TSV lines: file\tmoduleId\tmoduleLabel\tlayer\tchecksum */
  compactFiles: string;
  /** Compact TSV lines: id\tlabel\tlayer\tcount */
  compactModuleOptions: string;
  /** Compact TSV lines: layer\tcount */
  compactLayers: string;
  /** Compact TSV lines: section\tlean_symbols(|)\trust_functions(|)\tlean_files(|)\trust_files(|) */
  compactFfiBindings: string;
}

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

function parseCompactFiles(compactFiles: string): FileModuleInfo[] {
  if (!compactFiles) return [];
  return compactFiles.split('\n').map((line) => {
    const [rawFile, rawModuleId, moduleLabel, rawLayer, checksum = ''] = line.split('\t');
    const file = rawFile || `UALBF/${moduleLabel.replace(/\./g, '/')}.lean`;
    const moduleId = rawModuleId || moduleLabel.split('.').pop() || moduleLabel;
    return { file, moduleId, moduleLabel, layer: decodeLayer(rawLayer), checksum };
  });
}

function parseCompactModuleOptions(compactModuleOptions: string): ModuleFilterOption[] {
  if (!compactModuleOptions) return [];
  return compactModuleOptions.split('\n').map((line) => {
    const [rawId, label, rawLayer, countStr] = line.split('\t');
    const id = rawId || label.split('.').pop() || label;
    return { id, label, layer: decodeLayer(rawLayer), count: Number(countStr) };
  });
}

function parseCompactLayers(compactLayers: string): Array<{ layer: ProofLayer; count: number }> {
  if (!compactLayers) return [];
  return compactLayers.split('\n').map((line) => {
    const [rawLayer, countStr] = line.split('\t');
    return { layer: decodeLayer(rawLayer), count: Number(countStr) };
  });
}

function parseCompactFfiBindings(compactFfiBindings: string): FfiBindingView[] {
  if (!compactFfiBindings) return [];
  const splitPipe = (val: string) => (val ? val.split('|') : []);
  return compactFfiBindings.split('\n').map((line) => {
    const [section, leanSyms = '', rustFns = '', leanFiles = '', rustFiles = ''] = line.split('\t');
    return {
      section,
      lean_symbols: splitPipe(leanSyms),
      rust_functions: splitPipe(rustFns),
      lean_files: splitPipe(leanFiles),
      rust_files: splitPipe(rustFiles),
    };
  });
}

interface ParsedTheorem {
  name: string;
  slug: string;
  file: string;
  sourceUrl: string;
  status: 'proven' | 'conjectural';
  checksum: string;
  hypothesisDependency: string;
  moduleId: string;
  moduleLabel: string;
  layer: ProofLayer;
  searchText: string;
}

function isEditableElement(target: EventTarget | null): boolean {
  if (!(target instanceof HTMLElement)) return false;
  const tag = target.tagName;
  return tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || target.isContentEditable;
}

function tokenizeQuery(raw: string): string[] {
  return raw.trim().toLowerCase().split(/\s+/).filter(Boolean);
}

function matchesModuleAndQuery(thm: ParsedTheorem, moduleFilter: string, queryTokens: string[]): boolean {
  if (moduleFilter) {
    if (moduleFilter.startsWith('layer:')) {
      if (thm.layer !== moduleFilter.slice(6)) return false;
    } else if (thm.moduleId !== moduleFilter) {
      return false;
    }
  }
  if (queryTokens.length > 0 && !queryTokens.every((tok) => thm.searchText.includes(tok))) {
    return false;
  }
  return true;
}

function matchesTheoremFilters(
  thm: ParsedTheorem,
  queryTokens: string[],
  statusFilter: StatusFilter,
  moduleFilter: string,
): boolean {
  if (statusFilter !== 'all' && thm.status !== statusFilter) {
    return false;
  }
  return matchesModuleAndQuery(thm, moduleFilter, queryTokens);
}

export default function TheoremExplorerIsland({
  compactTheorems,
  compactFiles,
  compactModuleOptions,
  compactLayers,
  compactFfiBindings,
}: TheoremExplorerProps) {
  const files = useMemo(() => parseCompactFiles(compactFiles), [compactFiles]);
  const moduleOptions = useMemo(() => parseCompactModuleOptions(compactModuleOptions), [compactModuleOptions]);
  const layerOptions = useMemo(() => parseCompactLayers(compactLayers), [compactLayers]);
  const ffiBindings = useMemo(() => parseCompactFfiBindings(compactFfiBindings), [compactFfiBindings]);
  const [query, setQuery] = useState<string>('');
  const [statusFilter, setStatusFilter] = useState<StatusFilter>('all');
  const [moduleFilter, setModuleFilter] = useState<string>('');
  const [sortKey, setSortKey] = useState<SortKey | null>(null);
  const [sortDir, setSortDir] = useState<SortDirection>('asc');
  const [highlightedSlug, setHighlightedSlug] = useState<string>('');
  const [hydrated, setHydrated] = useState<boolean>(false);

  const searchInputRef = useRef<HTMLInputElement | null>(null);
  const hydratedRef = useRef<boolean>(false);
  const pendingScrollSlugRef = useRef<string | null>(null);

  const theorems = useMemo<ParsedTheorem[]>(() => {
    if (!compactTheorems) return [];
    return compactTheorems.split('\n').map((line) => {
      const [rawName, fileIdxStr, statusCode = 'p', checksumOverride = '', hyp = ''] = line.split('\t');
      const fileInfo = files[Number(fileIdxStr)] ?? {
        file: '',
        moduleId: '',
        moduleLabel: '',
        layer: 'Layer 0: Basic' as ProofLayer,
      };
      const name = rawName.startsWith('~')
        ? `UALBF.${fileInfo.moduleLabel}.${rawName.slice(1)}`
        : rawName.startsWith('^')
          ? `UALBF.${rawName.slice(1)}`
          : rawName;
      const checksum = checksumOverride || fileInfo.checksum || '';
      const status: 'proven' | 'conjectural' = statusCode === 'c' ? 'conjectural' : 'proven';
      const searchText =
        `${name} ${fileInfo.file} ${hyp} ${fileInfo.moduleLabel} ${fileInfo.layer} ${status}`.toLowerCase();
      return {
        name,
        slug: theoremSlug(name),
        file: fileInfo.file,
        sourceUrl: theoremSourceUrl(fileInfo.file),
        status,
        checksum,
        hypothesisDependency: hyp,
        moduleId: fileInfo.moduleId,
        moduleLabel: fileInfo.moduleLabel,
        layer: fileInfo.layer,
        searchText,
      };
    });
  }, [compactTheorems, files]);

  const searchableFfi = useMemo(
    () =>
      ffiBindings.map((binding) => ({
        binding,
        searchText: [
          binding.section,
          ...binding.lean_symbols,
          ...binding.rust_functions,
          ...binding.lean_files,
          ...binding.rust_files,
        ]
          .join(' ')
          .toLowerCase(),
      })),
    [ffiBindings],
  );

  const validModuleValues = useMemo(() => {
    const map = new Map<string, string>();
    for (const opt of layerOptions) {
      const val = `layer:${opt.layer}`;
      map.set(val.toLowerCase(), val);
      map.set(opt.layer.toLowerCase(), val);
    }
    for (const opt of moduleOptions) {
      map.set(opt.id.toLowerCase(), opt.id);
      map.set(opt.label.toLowerCase(), opt.id);
    }
    return map;
  }, [layerOptions, moduleOptions]);

  // Hydrate initial filter state from URL query parameters and hash
  useEffect(() => {
    const params = new URLSearchParams(window.location.search);
    const urlQuery = params.get('q');
    const urlStatus = (params.get('status') || '').toLowerCase();
    const urlModule = (params.get('module') || '').toLowerCase();

    let nextQuery = '';
    if (urlQuery !== null) {
      nextQuery = urlQuery;
    } else if (searchInputRef.current?.value) {
      nextQuery = searchInputRef.current.value;
    }

    let nextStatus: StatusFilter = urlStatus === 'proven' || urlStatus === 'conjectural' ? urlStatus : 'all';

    let nextModule = '';
    if (urlModule) {
      const matched = validModuleValues.get(urlModule);
      if (matched) {
        nextModule = matched;
      }
    }

    const initialHash = window.location.hash.slice(1);
    if (initialHash.startsWith('thm-')) {
      const targetTheorem = theorems.find((thm) => thm.slug === initialHash);
      if (targetTheorem) {
        if (!matchesTheoremFilters(targetTheorem, tokenizeQuery(nextQuery), nextStatus, nextModule)) {
          nextQuery = '';
          nextStatus = 'all';
          nextModule = '';
        }
        pendingScrollSlugRef.current = initialHash;
        setHighlightedSlug(initialHash);
      }
    } else if (initialHash === 'theorem-search') {
      searchInputRef.current?.focus();
    }

    setQuery(nextQuery);
    setStatusFilter(nextStatus);
    setModuleFilter(nextModule);
    hydratedRef.current = true;
    setHydrated(true);
  }, [theorems, validModuleValues]);

  // Sync active search and filter values to URL query parameters
  useEffect(() => {
    if (!hydratedRef.current) return;
    const params = new URLSearchParams();
    const trimmed = query.trim();
    if (trimmed) params.set('q', trimmed);
    if (statusFilter !== 'all') params.set('status', statusFilter);
    if (moduleFilter) params.set('module', moduleFilter);

    const qs = params.toString();
    const nextUrl = `${window.location.pathname}${qs ? `?${qs}` : ''}${window.location.hash}`;
    const currentUrl = `${window.location.pathname}${window.location.search}${window.location.hash}`;
    if (nextUrl !== currentUrl) {
      window.history.replaceState(null, '', nextUrl);
    }
  }, [query, statusFilter, moduleFilter]);

  // Global keyboard shortcuts: `/` focuses search, `Escape` clears active query
  useEffect(() => {
    const handleKeyDown = (event: KeyboardEvent) => {
      if (event.key === '/' && !event.ctrlKey && !event.metaKey && !event.altKey) {
        if (!isEditableElement(event.target)) {
          event.preventDefault();
          searchInputRef.current?.focus();
          searchInputRef.current?.select();
        }
        return;
      }

      if (event.key === 'Escape') {
        const isSearchFocused = document.activeElement === searchInputRef.current;
        if (isSearchFocused || query.length > 0) {
          setQuery('');
          setHighlightedSlug('');
          pendingScrollSlugRef.current = null;
        }
      }
    };

    window.addEventListener('keydown', handleKeyDown);
    return () => window.removeEventListener('keydown', handleKeyDown);
  }, [query]);

  // Handle `#thm-...` and `#theorem-search` hash navigation
  useEffect(() => {
    const handleHashChange = () => {
      const hash = window.location.hash.slice(1);
      if (hash === 'theorem-search') {
        searchInputRef.current?.focus();
        return;
      }
      if (!hash.startsWith('thm-')) return;
      const targetTheorem = theorems.find((thm) => thm.slug === hash);
      if (!targetTheorem) return;

      setHighlightedSlug(hash);
      const targetRow = document.getElementById(hash);
      if (targetRow) {
        pendingScrollSlugRef.current = null;
        targetRow.scrollIntoView({ block: 'center' });
      } else {
        // Target theorem is currently hidden by filters — reset so it becomes visible
        pendingScrollSlugRef.current = hash;
        setQuery('');
        setStatusFilter('all');
        setModuleFilter('');
      }
    };

    window.addEventListener('hashchange', handleHashChange);
    return () => window.removeEventListener('hashchange', handleHashChange);
  }, [theorems]);

  // Scroll highlighted row into view once rendered
  useEffect(() => {
    const pendingSlug = pendingScrollSlugRef.current;
    if (!pendingSlug || highlightedSlug !== pendingSlug) return;
    const row = document.getElementById(pendingSlug);
    if (row) {
      pendingScrollSlugRef.current = null;
      row.scrollIntoView({ block: 'center' });
    }
  }, [highlightedSlug, query, statusFilter, moduleFilter]);

  const queryTokens = useMemo(() => tokenizeQuery(query), [query]);

  // Theorems matching query + module (used for live status pill counts)
  const moduleAndQueryTheorems = useMemo(() => {
    return theorems.filter((thm) => matchesModuleAndQuery(thm, moduleFilter, queryTokens));
  }, [theorems, moduleFilter, queryTokens]);

  const statusCounts = useMemo(() => {
    let proven = 0;
    let conjectural = 0;
    for (const thm of moduleAndQueryTheorems) {
      if (thm.status === 'conjectural') conjectural += 1;
      else proven += 1;
    }
    return { all: moduleAndQueryTheorems.length, proven, conjectural };
  }, [moduleAndQueryTheorems]);

  const visibleTheorems = useMemo(() => {
    const filtered =
      statusFilter === 'all'
        ? moduleAndQueryTheorems
        : moduleAndQueryTheorems.filter((thm) => thm.status === statusFilter);

    if (!sortKey) return filtered;
    const dir = sortDir === 'asc' ? 1 : -1;
    return [...filtered].sort((a, b) => {
      const cmp = a[sortKey].localeCompare(b[sortKey]);
      if (cmp !== 0) return cmp * dir;
      return a.name.localeCompare(b.name);
    });
  }, [moduleAndQueryTheorems, statusFilter, sortKey, sortDir]);

  const visibleFfi = useMemo(() => {
    if (queryTokens.length === 0) return ffiBindings;
    return searchableFfi
      .filter((entry) => queryTokens.every((tok) => entry.searchText.includes(tok)))
      .map((entry) => entry.binding);
  }, [ffiBindings, searchableFfi, queryTokens]);

  const hasActiveFilters = query.trim().length > 0 || statusFilter !== 'all' || moduleFilter !== '' || sortKey !== null;

  const handleSort = (column: SortKey) => {
    if (sortKey === column) {
      setSortDir((prev) => (prev === 'asc' ? 'desc' : 'asc'));
    } else {
      setSortKey(column);
      setSortDir('asc');
    }
  };

  const clearHighlight = () => {
    setHighlightedSlug('');
    pendingScrollSlugRef.current = null;
  };

  const handleReset = () => {
    setQuery('');
    setStatusFilter('all');
    setModuleFilter('');
    setSortKey(null);
    setSortDir('asc');
    clearHighlight();
  };

  const renderSortIndicator = (column: SortKey) => {
    if (sortKey !== column) return '↕';
    return sortDir === 'asc' ? '↑' : '↓';
  };

  const getAriaSort = (column: SortKey): 'ascending' | 'descending' | 'none' => {
    if (sortKey !== column) return 'none';
    return sortDir === 'asc' ? 'ascending' : 'descending';
  };

  return (
    <div>
      <section id="theorem-search" class="island-panel" aria-labelledby="theorem-explorer-heading">
        <div class="island-header">
          <div>
            <h2 id="theorem-explorer-heading" style={{ marginTop: 0 }}>
              Interactive Theorem &amp; FFI Explorer
            </h2>
            <p style={{ margin: '0.2rem 0 0.85rem', fontSize: '0.92rem', color: 'var(--text-muted)' }}>
              Filter all {theorems.length} Lean 4 theorems and {ffiBindings.length} FFI bridge sections instantly. Press{' '}
              <kbd class="kbd-hint">/</kbd> to focus search or <kbd class="kbd-hint">Esc</kbd> to clear.
            </p>
          </div>
        </div>

        <div class="island-controls">
          <div class="control-group control-group-grow">
            <label for="theorem-search-input">Search theorems, files, hypotheses, or FFI symbols</label>
            <input
              ref={searchInputRef}
              id="theorem-search-input"
              class="control-input"
              type="search"
              value={query}
              placeholder="e.g. checkCert, Obstruction.lean, ABCConjecture, rust_fn..."
              autocomplete="off"
              onInput={(e) => {
                setQuery(e.currentTarget.value);
                clearHighlight();
              }}
            />
          </div>

          <div class="control-group">
            <span class="control-label" id="status-filter-label">
              Verification status
            </span>
            <div class="button-group" role="group" aria-labelledby="status-filter-label">
              <button
                type="button"
                class="chip-btn"
                aria-pressed={statusFilter === 'all'}
                onClick={() => {
                  setStatusFilter('all');
                  clearHighlight();
                }}
              >
                All ({statusCounts.all})
              </button>
              <button
                type="button"
                class="chip-btn"
                aria-pressed={statusFilter === 'proven'}
                onClick={() => {
                  setStatusFilter('proven');
                  clearHighlight();
                }}
              >
                Proven ({statusCounts.proven})
              </button>
              <button
                type="button"
                class="chip-btn"
                aria-pressed={statusFilter === 'conjectural'}
                onClick={() => {
                  setStatusFilter('conjectural');
                  clearHighlight();
                }}
              >
                Conjectural ({statusCounts.conjectural})
              </button>
            </div>
          </div>

          <div class="control-group">
            <label for="theorem-module-select">Lean module or layer</label>
            <select
              id="theorem-module-select"
              class="control-select"
              value={moduleFilter}
              onChange={(e) => {
                setModuleFilter(e.currentTarget.value);
                clearHighlight();
              }}
            >
              <option value="">All modules &amp; layers ({theorems.length})</option>
              <optgroup label="Filter by Layer">
                {layerOptions.map((opt) => (
                  <option key={opt.layer} value={`layer:${opt.layer}`}>
                    {opt.layer} ({opt.count})
                  </option>
                ))}
              </optgroup>
              <optgroup label="Filter by Lean Module">
                {moduleOptions.map((opt) => (
                  <option key={opt.id} value={opt.id}>
                    {opt.label} ({opt.count})
                  </option>
                ))}
              </optgroup>
            </select>
          </div>
        </div>

        <div class="step-toolbar" style={{ marginBottom: 0 }}>
          <div class="step-status" aria-live="polite" aria-atomic="true">
            Showing <strong>{visibleTheorems.length}</strong> of {theorems.length} theorems and{' '}
            <strong>{visibleFfi.length}</strong> of {ffiBindings.length} FFI binding sections.
          </div>
          <button type="button" class="chip-btn" disabled={!hasActiveFilters} onClick={handleReset}>
            Reset filters
          </button>
        </div>
      </section>

      <section aria-labelledby="theorem-table-heading">
        <h2 id="theorem-table-heading">Complete Theorem Manifest ({theorems.length} Entries)</h2>
        <div class="table-wrap" tabindex={0}>
          <table>
            <thead>
              <tr>
                <th scope="col" aria-sort={getAriaSort('name')}>
                  <button
                    type="button"
                    class="sort-btn"
                    data-active={sortKey === 'name' ? 'true' : undefined}
                    onClick={() => handleSort('name')}
                  >
                    <span>Theorem Name</span>
                    <span class="sort-indicator" aria-hidden="true">
                      {renderSortIndicator('name')}
                    </span>
                  </button>
                </th>
                <th scope="col" aria-sort={getAriaSort('file')}>
                  <button
                    type="button"
                    class="sort-btn"
                    data-active={sortKey === 'file' ? 'true' : undefined}
                    onClick={() => handleSort('file')}
                  >
                    <span>Lean Source File</span>
                    <span class="sort-indicator" aria-hidden="true">
                      {renderSortIndicator('file')}
                    </span>
                  </button>
                </th>
                <th scope="col" aria-sort={getAriaSort('status')}>
                  <button
                    type="button"
                    class="sort-btn"
                    data-active={sortKey === 'status' ? 'true' : undefined}
                    onClick={() => handleSort('status')}
                  >
                    <span>Status</span>
                    <span class="sort-indicator" aria-hidden="true">
                      {renderSortIndicator('status')}
                    </span>
                  </button>
                </th>
                <th scope="col">SHA-256 Checksum</th>
              </tr>
            </thead>
            <tbody>
              {visibleTheorems.length > 0 ? (
                visibleTheorems.map((thm) => (
                  <tr
                    key={thm.name}
                    id={thm.slug}
                    class={highlightedSlug === thm.slug ? 'row-highlight-active' : undefined}
                  >
                    <td>
                      <code>{thm.name}</code>
                      <a
                        href={`#${thm.slug}`}
                        class="theorem-permalink"
                        aria-label={`Permalink to ${thm.name.split('.').pop() ?? thm.name}`}
                      >
                        #
                      </a>
                      {thm.hypothesisDependency && (
                        <div style={{ fontSize: '0.82rem', color: 'var(--purple-text)', marginTop: '0.2rem' }}>
                          Hypothesis: <code>{thm.hypothesisDependency}</code>
                        </div>
                      )}
                    </td>
                    <td>
                      <a href={thm.sourceUrl}>
                        <code>{thm.file}</code>
                      </a>
                    </td>
                    <td>
                      <span class={thm.status === 'proven' ? 'pill pill-proven' : 'pill pill-conjectural'}>
                        {thm.status}
                      </span>
                    </td>
                    <td>
                      <span class="hash" title={hydrated ? thm.checksum : undefined}>
                        {thm.checksum.slice(0, 16)}…
                      </span>
                    </td>
                  </tr>
                ))
              ) : (
                <tr>
                  <td colSpan={4} class="explorer-empty">
                    No theorems match the active search and filters.{' '}
                    <button type="button" class="table-select-btn" onClick={handleReset}>
                      Reset filters
                    </button>
                  </td>
                </tr>
              )}
            </tbody>
          </table>
        </div>
      </section>

      <section aria-labelledby="ffi-bindings-heading">
        <h2 id="ffi-bindings-heading">Cross-Language Lean ↔ Rust FFI Bindings</h2>
        <p>
          The entries below trace individual verified arithmetic and modular-obstruction routines compiled from Lean 4
          into C-FFI symbols called by the Rust prototype engine. As documented in the scope notice, these bridge
          theorems verify individual routines only—not global search completeness.
        </p>
        <div class="table-wrap" tabindex={0}>
          <table>
            <thead>
              <tr>
                <th scope="col">Binding Section</th>
                <th scope="col">Lean Symbols</th>
                <th scope="col">Rust Functions</th>
                <th scope="col">Files</th>
              </tr>
            </thead>
            <tbody>
              {visibleFfi.length > 0 ? (
                visibleFfi.map((binding) => (
                  <tr key={binding.section}>
                    <td>
                      <strong>{binding.section}</strong>
                    </td>
                    <td>
                      {binding.lean_symbols.map((sym) => (
                        <div key={sym}>
                          <code>{sym}</code>
                        </div>
                      ))}
                    </td>
                    <td>
                      {binding.rust_functions.map((fn) => (
                        <div key={fn}>
                          <code>{fn}</code>
                        </div>
                      ))}
                    </td>
                    <td>
                      {[...binding.lean_files, ...binding.rust_files].map((f) => (
                        <div key={f}>
                          <span class="hash">{f}</span>
                        </div>
                      ))}
                    </td>
                  </tr>
                ))
              ) : (
                <tr>
                  <td colSpan={4} class="explorer-empty">
                    No FFI binding sections match <code>{query.trim()}</code>.
                  </td>
                </tr>
              )}
            </tbody>
          </table>
        </div>
      </section>
    </div>
  );
}
