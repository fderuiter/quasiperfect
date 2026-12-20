import { useCallback, useEffect, useMemo, useRef, useState } from 'preact/hooks';
import type { ModuleFilterOption, ProofLayer } from '../../lib/leanGraph';
import {
  loadVerifiedTheorems,
  SSR_THEOREM_PAGE_SIZE,
  VERIFIED_MANIFESTS_URL,
  type VerifiedManifestTheorem,
} from '../../lib/proofsDataClient';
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
  /** Compact TSV lines (first SSR page): name\tfileIdx\tstatusCode(p|c)\tchecksumOverride\thypothesisDependency */
  compactTheorems: string;
  /** Compact TSV lines: file\tmoduleId\tmoduleLabel\tlayer\tchecksum */
  compactFiles: string;
  /** Compact TSV lines: id\tlabel\tlayer\tcount */
  compactModuleOptions: string;
  /** Compact TSV lines: layer\tcount */
  compactLayers: string;
  /** Compact TSV lines: section\tlean_symbols(|)\trust_functions(|)\tlean_files(|)\trust_files(|) */
  compactFfiBindings: string;
  /** Total theorem count across the full manifest (for accurate SSR counts before hydration) */
  totalTheoremCount: number;
  /** Total proven theorem count across the full manifest */
  provenCount: number;
  /** Total conjectural theorem count across the full manifest */
  conjecturalCount: number;
  /** URL to the static verified-manifests.json bundle */
  manifestsUrl?: string;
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

const FOUR_LAYER_LABEL_RE = /^(?:NumberTheory|Quasiperfect|QuasiperfectCerts|Search)\./;

function parseCompactFiles(compactFiles: string): FileModuleInfo[] {
  if (!compactFiles) return [];
  return compactFiles.split('\n').map((line) => {
    const [rawFile, rawModuleId, moduleLabel, rawLayer, checksum = ''] = line.split('\t');
    const defaultFile = FOUR_LAYER_LABEL_RE.test(moduleLabel)
      ? `${moduleLabel.replace(/\./g, '/')}.lean`
      : `UALBF/${moduleLabel.replace(/\./g, '/')}.lean`;
    const file = rawFile || defaultFile;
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

function inferLayerFromFile(file: string): ProofLayer {
  if (file.startsWith('UALBF/Pure/')) return 'Layer 1: Pure';
  if (file.startsWith('UALBF/QPN/')) return 'Layer 2: QPN';
  if (file.startsWith('UALBF/Engine/')) return 'Layer 3: Engine';
  if (file.startsWith('UALBF/Certificate/') || file.startsWith('UALBF/FFI')) return 'FFI & Cert';
  return 'Layer 0: Basic';
}

function buildParsedTheorem(
  name: string,
  fileInfo: FileModuleInfo,
  status: 'proven' | 'conjectural',
  checksum: string,
  hypothesisDependency: string,
): ParsedTheorem {
  const searchText =
    `${name} ${fileInfo.file} ${hypothesisDependency} ${fileInfo.moduleLabel} ${fileInfo.layer} ${status}`.toLowerCase();
  return {
    name,
    slug: theoremSlug(name),
    file: fileInfo.file,
    sourceUrl: theoremSourceUrl(fileInfo.file),
    status,
    checksum,
    hypothesisDependency,
    moduleId: fileInfo.moduleId,
    moduleLabel: fileInfo.moduleLabel,
    layer: fileInfo.layer,
    searchText,
  };
}

function mapManifestTheorem(raw: VerifiedManifestTheorem, fileMap: Map<string, FileModuleInfo>): ParsedTheorem {
  let fileInfo = fileMap.get(raw.file);
  if (!fileInfo) {
    const normalized = raw.file.replace(/^UALBF\//, '').replace(/\.lean$/, '');
    const parts = normalized.split('/');
    fileInfo = {
      file: raw.file,
      moduleId: parts[parts.length - 1] || normalized,
      moduleLabel: parts.join('.'),
      layer: inferLayerFromFile(raw.file),
      checksum: raw.checksum,
    };
  }
  const status: 'proven' | 'conjectural' = raw.status === 'conjectural' ? 'conjectural' : 'proven';
  return buildParsedTheorem(raw.name, fileInfo, status, raw.checksum, raw.hypothesis_dependency ?? '');
}

function sortTheorems(list: ParsedTheorem[], sortKey: SortKey | null, sortDir: SortDirection): ParsedTheorem[] {
  if (!sortKey) return list;
  const dir = sortDir === 'asc' ? 1 : -1;
  return [...list].sort((a, b) => {
    const cmp = a[sortKey].localeCompare(b[sortKey]);
    if (cmp !== 0) return cmp * dir;
    return a.name.localeCompare(b.name);
  });
}

export default function TheoremExplorerIsland({
  compactTheorems,
  compactFiles,
  compactModuleOptions,
  compactLayers,
  compactFfiBindings,
  totalTheoremCount,
  provenCount,
  conjecturalCount,
  manifestsUrl,
}: TheoremExplorerProps) {
  const resolvedManifestsUrl = manifestsUrl || VERIFIED_MANIFESTS_URL;
  const files = useMemo(() => parseCompactFiles(compactFiles), [compactFiles]);
  const fileInfoByPath = useMemo(() => new Map(files.map((f) => [f.file, f])), [files]);
  const moduleOptions = useMemo(() => parseCompactModuleOptions(compactModuleOptions), [compactModuleOptions]);
  const layerOptions = useMemo(() => parseCompactLayers(compactLayers), [compactLayers]);
  const ffiBindings = useMemo(() => parseCompactFfiBindings(compactFfiBindings), [compactFfiBindings]);
  const [query, setQuery] = useState<string>('');
  const [statusFilter, setStatusFilter] = useState<StatusFilter>('all');
  const [moduleFilter, setModuleFilter] = useState<string>('');
  const [sortKey, setSortKey] = useState<SortKey | null>(null);
  const [sortDir, setSortDir] = useState<SortDirection>('asc');
  const [currentPage, setCurrentPage] = useState<number>(1);
  const [showAll, setShowAll] = useState<boolean>(false);
  const [highlightedSlug, setHighlightedSlug] = useState<string>('');
  const [hydrated, setHydrated] = useState<boolean>(false);
  const [fullTheorems, setFullTheorems] = useState<ParsedTheorem[] | null>(null);
  const [loadStatus, setLoadStatus] = useState<'idle' | 'loading' | 'loaded' | 'error'>('idle');
  const [loadError, setLoadError] = useState<string>('');
  const [loadAttempt, setLoadAttempt] = useState<number>(0);

  const searchInputRef = useRef<HTMLInputElement | null>(null);
  const hydratedRef = useRef<boolean>(false);
  const pendingHashRef = useRef<string | null>(null);
  const pendingScrollSlugRef = useRef<string | null>(null);

  const ssrTheorems = useMemo<ParsedTheorem[]>(() => {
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
      return buildParsedTheorem(name, fileInfo, status, checksum, hyp);
    });
  }, [compactTheorems, files]);

  const theorems = fullTheorems ?? ssrTheorems;

  // Hydrate full theorem registry once from static verified-manifests.json
  useEffect(() => {
    let cancelled = false;
    setLoadStatus('loading');
    setLoadError('');
    loadVerifiedTheorems(resolvedManifestsUrl)
      .then((rawTheorems) => {
        if (cancelled) return;
        const mapped = rawTheorems.map((raw) => mapManifestTheorem(raw, fileInfoByPath));
        setFullTheorems(mapped);
        setLoadStatus('loaded');
      })
      .catch((error: unknown) => {
        if (cancelled) return;
        setLoadStatus('error');
        setLoadError(error instanceof Error ? error.message : String(error));
      });
    return () => {
      cancelled = true;
    };
  }, [resolvedManifestsUrl, fileInfoByPath, loadAttempt]);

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

  const navigateToTheoremHash = useCallback(
    (
      hash: string,
      dataset: ParsedTheorem[],
      curQuery: string,
      curStatus: StatusFilter,
      curModule: string,
      curSortKey: SortKey | null,
      curSortDir: SortDirection,
    ): boolean => {
      const targetTheorem = dataset.find((thm) => thm.slug === hash);
      if (!targetTheorem) return false;

      const tokens = tokenizeQuery(curQuery);
      const matchesCurrent = matchesTheoremFilters(targetTheorem, tokens, curStatus, curModule);
      let targetIdx: number;

      if (matchesCurrent) {
        const filtered = dataset.filter((thm) => matchesTheoremFilters(thm, tokens, curStatus, curModule));
        const ordered = sortTheorems(filtered, curSortKey, curSortDir);
        targetIdx = ordered.findIndex((thm) => thm.slug === hash);
      } else {
        setQuery('');
        setStatusFilter('all');
        setModuleFilter('');
        setSortKey(null);
        setSortDir('asc');
        targetIdx = dataset.findIndex((thm) => thm.slug === hash);
      }

      if (targetIdx >= 0) {
        setCurrentPage(Math.floor(targetIdx / SSR_THEOREM_PAGE_SIZE) + 1);
      }
      setHighlightedSlug(hash);
      pendingScrollSlugRef.current = hash;
      return true;
    },
    [],
  );

  // Hydrate initial filter state from URL query parameters and hash (runs once on mount)
  useEffect(() => {
    if (hydratedRef.current) return;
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
      const targetTheorem = ssrTheorems.find((thm) => thm.slug === initialHash);
      if (targetTheorem) {
        if (!matchesTheoremFilters(targetTheorem, tokenizeQuery(nextQuery), nextStatus, nextModule)) {
          nextQuery = '';
          nextStatus = 'all';
          nextModule = '';
        }
        pendingScrollSlugRef.current = initialHash;
        setHighlightedSlug(initialHash);
      } else {
        // Defer hash navigation until full verified-manifests.json resolves
        pendingHashRef.current = initialHash;
      }
    } else if (initialHash === 'theorem-search') {
      searchInputRef.current?.focus();
    }

    setQuery(nextQuery);
    setStatusFilter(nextStatus);
    setModuleFilter(nextModule);
    hydratedRef.current = true;
    setHydrated(true);
  }, [ssrTheorems, validModuleValues]);

  // Resolve deferred `#thm-...` hash once full JSON dataset is loaded
  useEffect(() => {
    if (!fullTheorems || !pendingHashRef.current) return;
    const hash = pendingHashRef.current;
    pendingHashRef.current = null;
    navigateToTheoremHash(hash, fullTheorems, query, statusFilter, moduleFilter, sortKey, sortDir);
  }, [fullTheorems, navigateToTheoremHash, query, statusFilter, moduleFilter, sortKey, sortDir]);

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
          setCurrentPage(1);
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

      const existingRow = document.getElementById(hash);
      if (existingRow) {
        setHighlightedSlug(hash);
        pendingScrollSlugRef.current = null;
        existingRow.scrollIntoView({ block: 'center' });
        return;
      }

      const activeDataset = fullTheorems ?? ssrTheorems;
      const found = navigateToTheoremHash(hash, activeDataset, query, statusFilter, moduleFilter, sortKey, sortDir);
      if (!found && !fullTheorems) {
        pendingHashRef.current = hash;
      }
    };

    window.addEventListener('hashchange', handleHashChange);
    return () => window.removeEventListener('hashchange', handleHashChange);
  }, [fullTheorems, ssrTheorems, navigateToTheoremHash, query, statusFilter, moduleFilter, sortKey, sortDir]);

  // Scroll highlighted row into view once rendered
  useEffect(() => {
    const pendingSlug = pendingScrollSlugRef.current;
    if (!pendingSlug || highlightedSlug !== pendingSlug) return;
    const row = document.getElementById(pendingSlug);
    if (row) {
      pendingScrollSlugRef.current = null;
      row.scrollIntoView({ block: 'center' });
    }
  }, [highlightedSlug, currentPage, showAll, query, statusFilter, moduleFilter, sortKey, sortDir, fullTheorems]);

  const queryTokens = useMemo(() => tokenizeQuery(query), [query]);

  // Theorems matching query + module (used for live status pill counts)
  const moduleAndQueryTheorems = useMemo(() => {
    return theorems.filter((thm) => matchesModuleAndQuery(thm, moduleFilter, queryTokens));
  }, [theorems, moduleFilter, queryTokens]);

  const computedStatusCounts = useMemo(() => {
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
    return sortTheorems(filtered, sortKey, sortDir);
  }, [moduleAndQueryTheorems, statusFilter, sortKey, sortDir]);

  const visibleFfi = useMemo(() => {
    if (queryTokens.length === 0) return ffiBindings;
    return searchableFfi
      .filter((entry) => queryTokens.every((tok) => entry.searchText.includes(tok)))
      .map((entry) => entry.binding);
  }, [ffiBindings, searchableFfi, queryTokens]);

  const hasActiveFilters = query.trim().length > 0 || statusFilter !== 'all' || moduleFilter !== '' || sortKey !== null;
  const totalRegistryCount = fullTheorems ? fullTheorems.length : totalTheoremCount;
  const isUnfilteredPreHydration = fullTheorems === null && !hasActiveFilters;
  const statusCounts = isUnfilteredPreHydration
    ? { all: totalTheoremCount, proven: provenCount, conjectural: conjecturalCount }
    : computedStatusCounts;

  const totalMatchingCount = isUnfilteredPreHydration ? totalTheoremCount : visibleTheorems.length;
  const totalPages = Math.max(1, Math.ceil(totalMatchingCount / SSR_THEOREM_PAGE_SIZE));
  const safePage = Math.min(Math.max(1, currentPage), totalPages);

  const paginatedTheorems = useMemo(() => {
    if (showAll && fullTheorems !== null) {
      return visibleTheorems;
    }
    const startIdx = (safePage - 1) * SSR_THEOREM_PAGE_SIZE;
    return visibleTheorems.slice(startIdx, startIdx + SSR_THEOREM_PAGE_SIZE);
  }, [showAll, fullTheorems, visibleTheorems, safePage]);

  const rangeStart =
    totalMatchingCount === 0 ? 0 : showAll && fullTheorems !== null ? 1 : (safePage - 1) * SSR_THEOREM_PAGE_SIZE + 1;
  const rangeEnd =
    totalMatchingCount === 0
      ? 0
      : showAll && fullTheorems !== null
        ? visibleTheorems.length
        : Math.min(rangeStart + paginatedTheorems.length - 1, totalMatchingCount);

  const handleSort = (column: SortKey) => {
    setCurrentPage(1);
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
    setCurrentPage(1);
    setShowAll(false);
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
              Filter all {totalRegistryCount} Lean 4 theorems and {ffiBindings.length} FFI bridge sections instantly.
              Press <kbd class="kbd-hint">/</kbd> to focus search or <kbd class="kbd-hint">Esc</kbd> to clear.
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
                setCurrentPage(1);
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
                  setCurrentPage(1);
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
                  setCurrentPage(1);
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
                  setCurrentPage(1);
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
                setCurrentPage(1);
                clearHighlight();
              }}
            >
              <option value="">All modules &amp; layers ({totalRegistryCount})</option>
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
            {totalMatchingCount === 0 ? (
              <>
                Showing <strong>0</strong> of {totalRegistryCount} theorems
              </>
            ) : showAll && fullTheorems !== null ? (
              <>
                Showing all <strong>{visibleTheorems.length}</strong> of {totalRegistryCount} theorems
              </>
            ) : (
              <>
                Showing{' '}
                <strong>
                  {rangeStart}–{rangeEnd}
                </strong>{' '}
                of {totalMatchingCount} theorems (page {safePage} of {totalPages})
              </>
            )}{' '}
            and <strong>{visibleFfi.length}</strong> of {ffiBindings.length} FFI binding sections.
            {loadStatus === 'loading' ? ' Loading full theorem registry…' : ''}
          </div>
          <button type="button" class="chip-btn" disabled={!hasActiveFilters} onClick={handleReset}>
            Reset filters
          </button>
        </div>
        {loadStatus === 'error' && (
          <div class="explorer-error" role="alert">
            <span>
              Could not load the full theorem registry ({loadError || 'network error'}). Showing the first{' '}
              {ssrTheorems.length} server-rendered theorems; inspect all {totalTheoremCount} entries directly in{' '}
              <a href={resolvedManifestsUrl}>
                <code>data/verified-manifests.json</code>
              </a>
              .
            </span>
            <button type="button" class="chip-btn" onClick={() => setLoadAttempt((n) => n + 1)}>
              Retry
            </button>
          </div>
        )}
      </section>

      <section aria-labelledby="theorem-table-heading">
        <h2 id="theorem-table-heading">Complete Theorem Manifest ({totalRegistryCount} Entries)</h2>
        <div class="table-wrap" tabindex={0}>
          <table class="thm-tbl">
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
              {paginatedTheorems.length > 0 ? (
                paginatedTheorems.map((thm) => (
                  <tr
                    key={thm.name}
                    id={thm.slug}
                    class={highlightedSlug === thm.slug ? 'row-highlight-active' : undefined}
                  >
                    <td>
                      {thm.name}
                      <a href={`#${thm.slug}`} aria-label={`Permalink to ${thm.name.split('.').pop() ?? thm.name}`}>
                        #
                      </a>
                      {thm.hypothesisDependency && (
                        <div style={{ fontSize: '0.82rem', color: 'var(--purple-text)', marginTop: '0.2rem' }}>
                          Hypothesis: <code>{thm.hypothesisDependency}</code>
                        </div>
                      )}
                    </td>
                    <td>
                      <a href={thm.sourceUrl}>{thm.file}</a>
                    </td>
                    <td>
                      <span class={thm.status === 'proven' ? 'p-ok' : 'p-cj'}>{thm.status}</span>
                    </td>
                    <td title={hydrated ? thm.checksum : undefined}>{thm.checksum.slice(0, 16)}…</td>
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
        <nav aria-label="Theorem table pagination" class="pagination-bar">
          <div class="pagination-controls">
            <button
              type="button"
              class="chip-btn"
              disabled={showAll || safePage <= 1 || fullTheorems === null}
              onClick={() => {
                setCurrentPage((prev) => Math.max(1, prev - 1));
                clearHighlight();
              }}
            >
              Previous
            </button>
            <span class="pagination-meta">
              {showAll && fullTheorems !== null
                ? `Showing all ${visibleTheorems.length} theorem${visibleTheorems.length === 1 ? '' : 's'}`
                : `Page ${safePage} of ${totalPages}`}
            </span>
            <button
              type="button"
              class="chip-btn"
              disabled={showAll || safePage >= totalPages || fullTheorems === null}
              onClick={() => {
                setCurrentPage((prev) => Math.min(totalPages, prev + 1));
                clearHighlight();
              }}
            >
              Next
            </button>
            <button
              type="button"
              class="chip-btn"
              aria-pressed={showAll}
              disabled={fullTheorems === null || visibleTheorems.length <= SSR_THEOREM_PAGE_SIZE}
              onClick={() => {
                setShowAll((prev) => !prev);
                setCurrentPage(1);
                clearHighlight();
              }}
            >
              Show all ({totalMatchingCount})
            </button>
          </div>
          <span class="pagination-meta">
            Full manifest ({totalRegistryCount} theorems):{' '}
            <a href={resolvedManifestsUrl}>
              <code>data/verified-manifests.json</code>
            </a>
          </span>
        </nav>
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
