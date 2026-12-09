#!/usr/bin/env node
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import zlib from 'node:zlib';
import ts from 'typescript';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');
const DIST_DIR = path.join(SITE_DIR, 'dist');
const UALBF_DIR = path.resolve(SITE_DIR, '../ualbf-project');
const LEAN_PROOFS_DIR = process.env.UALBF_LEAN_PROOFS_DIR || path.join(UALBF_DIR, 'lean4-proofs');
const BASE_PATH = (process.env.ASTRO_BASE || '/quasiperfect').replace(/\/$/, '');

const MAX_ISLAND_GZIP_BYTES = 30 * 1024;
const errors = [];

function fail(msg) {
  errors.push(msg);
}

if (!fs.existsSync(DIST_DIR)) {
  console.error(`Error: ${DIST_DIR} does not exist. Run "npm run build" first.`);
  process.exit(1);
}

// 1. Validate required pages exist
const requiredPages = ['index.html', 'foundations/index.html', 'proofs/index.html', 'bounds/index.html'];

const pageContents = new Map();
for (const rel of requiredPages) {
  const full = path.join(DIST_DIR, rel);
  if (!fs.existsSync(full)) {
    fail(`Missing built HTML page: ${rel}`);
  } else {
    pageContents.set(rel, fs.readFileSync(full, 'utf-8'));
  }
}

// 2. Load authoritative manifests and verify traceability
const proofManifestPath = process.env.UALBF_PROOF_MANIFEST_PATH || path.join(UALBF_DIR, 'proof_manifest.json');
const boundsManifestPath = process.env.UALBF_BOUNDS_MANIFEST_PATH || path.join(UALBF_DIR, 'bounds_manifest.json');

const proofManifest = JSON.parse(fs.readFileSync(proofManifestPath, 'utf-8'));
const boundsManifest = JSON.parse(fs.readFileSync(boundsManifestPath, 'utf-8'));

if (!proofManifest.theorems?.length) fail('proof_manifest.json has no theorems');
if (!boundsManifest.omega_bounds?.prasad_sunitha) fail('bounds_manifest.json missing prasad_sunitha');

// 2b. Verify build-time generated JSON manifest bundle matches authoritative manifests
const generatedDataPath = path.join(DIST_DIR, 'data', 'verified-manifests.json');
if (!fs.existsSync(generatedDataPath)) {
  fail('Missing build-time generated JSON bundle: dist/data/verified-manifests.json');
} else {
  const generated = JSON.parse(fs.readFileSync(generatedDataPath, 'utf-8'));
  if (generated.hashes?.verified_logic_hash !== proofManifest.verified_logic_hash) {
    fail('verified-manifests.json verified_logic_hash does not match proof_manifest.json');
  }
  if (generated.hashes?.bounds_manifest_hash !== proofManifest.bounds_manifest_hash) {
    fail('verified-manifests.json bounds_manifest_hash does not match proof_manifest.json');
  }
  if (generated.theorems?.length !== proofManifest.theorems.length) {
    fail(
      `verified-manifests.json theorem count (${generated.theorems?.length}) != proof_manifest.json (${proofManifest.theorems.length})`,
    );
  } else {
    const genMap = new Map(generated.theorems.map((t) => [t.name, t]));
    for (const thm of proofManifest.theorems) {
      const g = genMap.get(thm.name);
      if (!g || g.status !== thm.status || g.checksum !== thm.checksum) {
        fail(`Theorem mismatch in verified-manifests.json for ${thm.name}`);
      }
    }
  }
  if (
    generated.bounds?.omega_bounds?.prasad_sunitha?.proof_bound !==
      boundsManifest.omega_bounds.prasad_sunitha.proof_bound ||
    generated.bounds?.omega_bounds?.hagis1982?.proof_bound !== boundsManifest.omega_bounds.hagis1982.proof_bound ||
    generated.bounds?.euler_ceiling?.num !== boundsManifest.euler_ceiling.num ||
    generated.bounds?.euler_ceiling?.den !== boundsManifest.euler_ceiling.den ||
    generated.bounds?.miller_rabin_20_base_sufficiency?.is_axiomatic !==
      boundsManifest.miller_rabin_20_base_sufficiency.is_axiomatic
  ) {
    fail('verified-manifests.json bounds constants do not match bounds_manifest.json');
  }
}

const proofsHtml = pageContents.get('proofs/index.html') || '';
for (const thm of proofManifest.theorems) {
  if (!proofsHtml.includes(thm.name)) {
    fail(`Theorem from proof_manifest.json missing from proofs page: ${thm.name}`);
  }
}

const boundsHtml = pageContents.get('bounds/index.html') || '';
const expectedBoundTokens = [
  String(boundsManifest.omega_bounds.prasad_sunitha.proof_bound),
  String(boundsManifest.omega_bounds.hagis1982.proof_bound),
  String(boundsManifest.euler_ceiling.num),
  String(boundsManifest.overflow_threshold.num),
  String(boundsManifest.crt_obstruction.modulus_product),
  String(boundsManifest.touchard_mod_24.modulus),
  'prasad_sunitha',
  'hagis1982',
];
for (const token of expectedBoundTokens) {
  if (!boundsHtml.includes(token)) {
    fail(`Expected bounds_manifest.json value "${token}" missing from bounds/index.html`);
  }
}

// 3. Verify zero client JavaScript on static-only homepage
const indexHtml = pageContents.get('index.html') || '';
if (/<script\b/i.test(indexHtml)) {
  fail('Homepage index.html must ship zero client JavaScript (<script> tag detected)');
}

// 4. Verify all four declarative SVG modules render statically (JS-disabled readiness)
const foundationsHtml = pageContents.get('foundations/index.html') || '';
const foundationSvgTitles = ['id="mod8-svg-title"', 'id="dfs-svg-title"', 'id="raycast-svg-title"'];
for (const marker of foundationSvgTitles) {
  if (!foundationsHtml.includes(marker)) {
    fail(`Missing static SSR declarative SVG marker ${marker} in foundations/index.html`);
  }
}
if (!proofsHtml.includes('id="proof-svg-title"')) {
  fail('Missing static SSR declarative SVG marker id="proof-svg-title" in proofs/index.html');
}
for (const [page, html] of [
  ['foundations/index.html', foundationsHtml],
  ['proofs/index.html', proofsHtml],
]) {
  if (!html.includes('<desc id=')) {
    fail(`Missing SVG <desc> element in ${page}`);
  }
  if (!html.includes('aria-live="polite"')) {
    fail(`Missing aria-live="polite" region in ${page}`);
  }
  if (!html.includes('role="toolbar"')) {
    fail(`Missing step controls toolbar in ${page}`);
  }
}

// 5. Verify hydrated island JS bundle sizes stay under 30 KB gzipped
const astroAssetsDir = path.join(DIST_DIR, '_astro');
if (fs.existsSync(astroAssetsDir)) {
  for (const file of fs.readdirSync(astroAssetsDir)) {
    if (!file.endsWith('.js')) continue;
    const buf = fs.readFileSync(path.join(astroAssetsDir, file));
    const gzBytes = zlib.gzipSync(buf).length;
    if (gzBytes > MAX_ISLAND_GZIP_BYTES) {
      fail(`Client JS chunk ${file} exceeds 30 KB gzipped budget (${(gzBytes / 1024).toFixed(2)} KB)`);
    }
  }
}

// 6. Verify prototype caveats appear on overview, foundations, and bounds views
for (const page of ['index.html', 'foundations/index.html', 'bounds/index.html']) {
  const html = pageContents.get(page) || '';
  if (!html.includes('does not establish any lower bound on N')) {
    fail(`Prototype caveat summary missing from ${page}`);
  }
  if (!html.includes('sieve_limit = 0 and max_exponent = 0')) {
    fail(`Prototype dynamic bounds caveat missing from ${page}`);
  }
}

// 7. Verify KaTeX pre-rendering and zero KaTeX errors
for (const [page, html] of pageContents.entries()) {
  if (html.includes('katex-error')) {
    fail(`KaTeX rendering error detected in ${page}`);
  }
}
if (!indexHtml.includes('class="katex"')) {
  fail('Pre-rendered KaTeX markup not found in index.html');
}

// 8. Verify zero broken internal links & basic accessibility structure
const attrRegex = /\b(?:href|src)="([^"]+)"/g;
for (const [page, html] of pageContents.entries()) {
  if (!html.includes('<html lang="en">')) {
    fail(`Missing lang="en" attribute on <html> in ${page}`);
  }
  if (!html.includes('<main id="main-content"')) {
    fail(`Missing <main id="main-content"> landmark in ${page}`);
  }
  if (!html.includes('class="skip-link"')) {
    fail(`Missing skip-to-content link in ${page}`);
  }
  const h1Matches = html.match(/<h1\b/gi) || [];
  if (h1Matches.length !== 1) {
    fail(`Expected exactly 1 <h1> in ${page}, found ${h1Matches.length}`);
  }

  for (const match of html.matchAll(attrRegex)) {
    const rawTarget = match[1];
    if (
      rawTarget.startsWith('http://') ||
      rawTarget.startsWith('https://') ||
      rawTarget.startsWith('#') ||
      rawTarget.startsWith('mailto:') ||
      rawTarget.startsWith('data:')
    ) {
      continue;
    }

    const cleanTarget = rawTarget.split('#')[0].split('?')[0];
    if (!cleanTarget) continue;

    // Strip configured BASE_PATH if present
    let relPath = cleanTarget;
    if (BASE_PATH && relPath.startsWith(BASE_PATH + '/')) {
      relPath = relPath.slice(BASE_PATH.length);
    } else if (BASE_PATH && relPath === BASE_PATH) {
      relPath = '/';
    }

    // Allow main.pdf which is bundled from checks.latex-paper during GitHub Pages workflow
    if (relPath === '/main.pdf') {
      continue;
    }

    const fsPath = path.join(DIST_DIR, relPath.replace(/^\//, ''));
    const existsAsFile = fs.existsSync(fsPath) && fs.statSync(fsPath).isFile();
    const existsAsDirIndex = fs.existsSync(path.join(fsPath, 'index.html'));
    if (!existsAsFile && !existsAsDirIndex) {
      fail(`Broken internal link in ${page}: "${rawTarget}" (resolved to ${fsPath})`);
    }
  }
}

// 9. Validate Phase 2 DFS concrete nodes for Phase 1 mod-8 admissibility, exact BigInt abundancy, and threshold inequalities
async function loadDfsModules() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ualbf-dfs-check-'));
  try {
    const transpile = (srcPath) => {
      const source = fs.readFileSync(srcPath, 'utf-8');
      return ts.transpileModule(source, {
        compilerOptions: {
          module: ts.ModuleKind.ESNext,
          target: ts.ScriptTarget.ES2022,
        },
        fileName: path.basename(srcPath),
      }).outputText;
    };

    const bigintMathJs = transpile(path.join(SITE_DIR, 'src', 'lib', 'bigintMath.ts'));
    const dfsTreeJs = transpile(path.join(SITE_DIR, 'src', 'lib', 'dfsTree.ts')).replace(
      /from\s+['"]\.\/bigintMath['"]/g,
      "from './bigintMath.mjs'",
    );

    const bigintMathTmp = path.join(tmpDir, 'bigintMath.mjs');
    const dfsTreeTmp = path.join(tmpDir, 'dfsTree.mjs');
    fs.writeFileSync(bigintMathTmp, bigintMathJs, 'utf-8');
    fs.writeFileSync(dfsTreeTmp, dfsTreeJs, 'utf-8');

    const bigintMath = await import(pathToFileURL(bigintMathTmp).href);
    const dfsTree = await import(pathToFileURL(dfsTreeTmp).href);
    return { bigintMath, dfsTree };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

const { bigintMath, dfsTree } = await loadDfsModules();
const bipartitionThm = proofManifest.theorems.find((t) => t.name === 'UALBF.Engine.Bipartition.no_solution_no_qpn');
const dfsNodes = dfsTree.buildDfsTreeNodes({
  prefixStopThreshold: boundsManifest.search_bounds.prefix_stop_threshold.value,
  eulerCeilingNum: boundsManifest.euler_ceiling.num,
  eulerCeilingDen: boundsManifest.euler_ceiling.den,
  overflowNum: boundsManifest.overflow_threshold.num,
  overflowDen: boundsManifest.overflow_threshold.den,
  prasadSunithaBound: boundsManifest.omega_bounds.prasad_sunitha.proof_bound,
  div5Coprime3Bound: boundsManifest.omega_bounds.div_5_coprime_3.proof_bound,
  hagis1982Bound: boundsManifest.omega_bounds.hagis1982.proof_bound,
  conjecturalCeilingLog10: boundsManifest.conjectural_bounds.target_max_log10_ceiling,
  conjecturalActive: boundsManifest.conjectural_bounds.active,
  bipartitionTheorem: bipartitionThm ? bipartitionThm.name : 'UALBF.Engine.Bipartition.no_solution_no_qpn',
});

const overflowThreshold = bigintMath.makeRational(
  BigInt(boundsManifest.overflow_threshold.num),
  BigInt(boundsManifest.overflow_threshold.den),
);
const eulerCeiling = bigintMath.makeRational(
  BigInt(boundsManifest.euler_ceiling.num),
  BigInt(boundsManifest.euler_ceiling.den),
);

const concreteNodes = dfsNodes.filter((n) => n.kind === 'concrete');
const schematicNodes = dfsNodes.filter((n) => n.kind === 'schematic');

if (concreteNodes.length === 0) {
  fail('No concrete DFS nodes found in site/src/lib/dfsTree.ts');
}
if (schematicNodes.length === 0) {
  fail('No schematic DFS nodes found in site/src/lib/dfsTree.ts');
}

const operatorMatches = (cmp, op) => {
  if (op === '<') return cmp < 0;
  if (op === '=') return cmp === 0;
  if (op === '>') return cmp > 0;
  return false;
};

for (const node of concreteNodes) {
  const seenPrimes = new Set();
  let expectedNL = 1n;
  let expectedSigmaNL = 1n;
  let expectedAbundancy = bigintMath.makeRational(1n, 1n);

  for (const { prime, exp } of node.primePowers) {
    if (prime < 3n || !bigintMath.isProbablePrimeBigInt(prime)) {
      fail(`Concrete DFS node "${node.id}" contains non-odd-prime factor ${prime}`);
    }
    if (!Number.isInteger(exp) || exp < 2 || exp % 2 !== 0) {
      fail(`Concrete DFS node "${node.id}" prime ${prime} has non-positive-even exponent ${exp}`);
    }
    if (seenPrimes.has(prime)) {
      fail(`Concrete DFS node "${node.id}" repeats prime factor ${prime}`);
    }
    seenPrimes.add(prime);

    const value = prime ** BigInt(exp);
    const sigma = bigintMath.computeSigmaPrimePower(prime, exp);
    const sigmaFactors = bigintMath.factorizeExact(sigma);
    const invalidFactors = sigmaFactors.filter((f) => !f.validMod8);
    if (invalidFactors.length > 0) {
      const detail = invalidFactors.map((f) => `${f.prime} (mod 8 = ${f.mod8})`).join(', ');
      fail(`Concrete DFS node "${node.id}" fails Phase 1 mod-8 sieve at ${prime}^${exp}: invalid factor(s) ${detail}`);
    }

    expectedNL *= value;
    expectedSigmaNL *= sigma;
    expectedAbundancy = bigintMath.multiplyRational(expectedAbundancy, bigintMath.makeRational(sigma, value));
  }

  if (!node.evaluation.allAdmissibleMod8) {
    fail(`Concrete DFS node "${node.id}" reports allAdmissibleMod8 === false`);
  }
  if (node.evaluation.nL !== expectedNL) {
    fail(`Concrete DFS node "${node.id}" N_L mismatch: got ${node.evaluation.nL}, expected ${expectedNL}`);
  }
  if (node.evaluation.sigmaNL !== expectedSigmaNL) {
    fail(
      `Concrete DFS node "${node.id}" sigma(N_L) mismatch: got ${node.evaluation.sigmaNL}, expected ${expectedSigmaNL}`,
    );
  }
  if (node.abundancy.num !== expectedAbundancy.num || node.abundancy.den !== expectedAbundancy.den) {
    fail(
      `Concrete DFS node "${node.id}" abundancy mismatch: got ${node.abundancy.num}/${node.abundancy.den}, expected ${expectedAbundancy.num}/${expectedAbundancy.den}`,
    );
  }
  if (bigintMath.gcdBigInt(node.abundancy.num, node.abundancy.den) !== 1n) {
    fail(`Concrete DFS node "${node.id}" abundancy ${node.abundancy.num}/${node.abundancy.den} is not reduced`);
  }

  for (const expectation of node.expectedComparisons) {
    const threshold = expectation.target === 'overflow' ? overflowThreshold : eulerCeiling;
    const cmp = bigintMath.compareRational(node.abundancy, threshold);
    if (!operatorMatches(cmp, expectation.operator)) {
      fail(
        `Concrete DFS node "${node.id}" failed threshold check: expected abundancy ${node.abundancy.num}/${node.abundancy.den} ${expectation.operator} ${expectation.target} (${threshold.num}/${threshold.den})`,
      );
    }
  }

  const expectedRatioToken = `${expectedAbundancy.num}/${expectedAbundancy.den}`;
  const expectedDecimalToken = bigintMath.formatRationalDecimal(expectedAbundancy, 6);
  if (!foundationsHtml.includes(expectedRatioToken)) {
    fail(
      `Built foundations/index.html is missing exact abundancy "${expectedRatioToken}" for concrete DFS node "${node.id}"`,
    );
  }
  if (!foundationsHtml.includes(expectedDecimalToken)) {
    fail(
      `Built foundations/index.html is missing 6-decimal abundancy "${expectedDecimalToken}" for concrete DFS node "${node.id}"`,
    );
  }
}

const overflowNode = concreteNodes.find((n) => n.id === 'overflow_kill');
if (!overflowNode) {
  fail('Required concrete DFS node "overflow_kill" is missing');
} else {
  const hasOverflowPruneExpectation = overflowNode.expectedComparisons.some(
    (e) => e.target === 'overflow' && e.operator === '>',
  );
  if (!hasOverflowPruneExpectation) {
    fail('Concrete DFS node "overflow_kill" must declare an "> overflow" threshold expectation');
  }
  const overflowRatio = `${overflowNode.abundancy.num}/${overflowNode.abundancy.den}`;
  if (!overflowNode.explanation.includes(overflowRatio)) {
    fail(`Concrete DFS node "overflow_kill" explanation does not include computed ratio ${overflowRatio}`);
  }
}

for (const node of schematicNodes) {
  if (!node.illustrativeLabel) {
    fail(`Schematic DFS node "${node.id}" is missing illustrativeLabel`);
  }
  if ('primePowers' in node || 'abundancy' in node) {
    fail(`Schematic DFS node "${node.id}" must not define concrete primePowers or abundancy`);
  }
}

if (!foundationsHtml.includes('Schematic / Illustrative')) {
  fail('Built foundations/index.html is missing "Schematic / Illustrative" label for schematic DFS nodes');
}
for (const forbidden of ['725209561/300125025', '19/10 (', '199/100 (']) {
  if (foundationsHtml.includes(forbidden)) {
    fail(`Built foundations/index.html still contains forbidden legacy DFS ratio "${forbidden}"`);
  }
}

// 10. Validate Lean proof graph coverage, EXTRA_FFI_FILES classification, and MODULE_SPECS import edges against Lean sources
async function loadLeanGraphModule() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ualbf-lean-graph-check-'));
  try {
    const transpile = (srcPath) => {
      const source = fs.readFileSync(srcPath, 'utf-8');
      return ts.transpileModule(source, {
        compilerOptions: {
          module: ts.ModuleKind.ESNext,
          target: ts.ScriptTarget.ES2022,
        },
        fileName: path.basename(srcPath),
      }).outputText;
    };

    const theoremUtilsJs = transpile(path.join(SITE_DIR, 'src', 'lib', 'theoremUtils.ts'));
    const manifestsJs = transpile(path.join(SITE_DIR, 'src', 'lib', 'manifests.ts')).replace(
      /from\s+['"]\.\/theoremUtils['"]/g,
      "from './theoremUtils.mjs'",
    );
    const leanGraphJs = transpile(path.join(SITE_DIR, 'src', 'lib', 'leanGraph.ts')).replace(
      /from\s+['"]\.\/manifests['"]/g,
      "from './manifests.mjs'",
    );

    const theoremUtilsTmp = path.join(tmpDir, 'theoremUtils.mjs');
    const manifestsTmp = path.join(tmpDir, 'manifests.mjs');
    const leanGraphTmp = path.join(tmpDir, 'leanGraph.mjs');
    fs.writeFileSync(theoremUtilsTmp, theoremUtilsJs, 'utf-8');
    fs.writeFileSync(manifestsTmp, manifestsJs, 'utf-8');
    fs.writeFileSync(leanGraphTmp, leanGraphJs, 'utf-8');

    const prevManifestEnv = process.env.UALBF_PROOF_MANIFEST_PATH;
    process.env.UALBF_PROOF_MANIFEST_PATH = proofManifestPath;
    try {
      const leanGraph = await import(pathToFileURL(leanGraphTmp).href);
      const graphNodes = leanGraph.buildLeanProofGraph();
      return { leanGraph, graphNodes };
    } finally {
      if (prevManifestEnv === undefined) {
        delete process.env.UALBF_PROOF_MANIFEST_PATH;
      } else {
        process.env.UALBF_PROOF_MANIFEST_PATH = prevManifestEnv;
      }
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

const leanImportsCache = new Map();
function readLeanUalbfImports(relFile) {
  if (leanImportsCache.has(relFile)) {
    return leanImportsCache.get(relFile);
  }
  const fullPath = path.join(LEAN_PROOFS_DIR, relFile);
  if (!fs.existsSync(fullPath)) {
    fail(`Lean source file referenced by leanGraph.ts not found: ${fullPath}`);
    leanImportsCache.set(relFile, null);
    return null;
  }
  const imports = new Set();
  for (const line of fs.readFileSync(fullPath, 'utf-8').split(/\r?\n/)) {
    const match = line.match(/^\s*import\s+(UALBF(?:\.[A-Za-z0-9_']+)+)\b/);
    if (match) {
      imports.add(match[1]);
    }
  }
  leanImportsCache.set(relFile, imports);
  return imports;
}

function leanFileToModuleName(relFile) {
  return relFile.replace(/\.lean$/, '').replace(/\//g, '.');
}

const { leanGraph, graphNodes } = await loadLeanGraphModule();

// 10a. Every theorem in proof_manifest.json maps to exactly one node in buildLeanProofGraph()
const theoremOwners = new Map();
let totalGraphTheorems = 0;
for (const node of graphNodes) {
  for (const thm of node.theorems) {
    totalGraphTheorems += 1;
    const owners = theoremOwners.get(thm.name) ?? [];
    owners.push(node.id);
    theoremOwners.set(thm.name, owners);
  }
}
const manifestTheoremNames = new Set(proofManifest.theorems.map((t) => t.name));
for (const thm of proofManifest.theorems) {
  const owners = theoremOwners.get(thm.name) ?? [];
  if (owners.length === 0) {
    fail(
      `Manifest theorem "${thm.name}" (${thm.file}) is not mapped to any node in buildLeanProofGraph() (add a spec to MODULE_SPECS)`,
    );
  } else if (owners.length > 1) {
    fail(
      `Manifest theorem "${thm.name}" (${thm.file}) is mapped to multiple nodes in buildLeanProofGraph(): ${owners.join(', ')}`,
    );
  }
}
for (const [thmName, owners] of theoremOwners.entries()) {
  if (!manifestTheoremNames.has(thmName)) {
    fail(`Graph node(s) ${owners.join(', ')} contain theorem "${thmName}" not present in proof_manifest.json`);
  }
}
if (totalGraphTheorems !== proofManifest.theorems.length) {
  fail(
    `buildLeanProofGraph() total theorem count (${totalGraphTheorems}) != proof_manifest.json (${proofManifest.theorems.length})`,
  );
}

// 10b. Every file in EXTRA_FFI_FILES is either UALBF/FFI*.lean or directly imports UALBF.FFI
for (const ffiFile of leanGraph.EXTRA_FFI_FILES) {
  const imports = readLeanUalbfImports(ffiFile);
  if (!imports) continue;
  const isFfiCoreFile = /^UALBF\/FFI[^/]*\.lean$/.test(ffiFile);
  if (!isFfiCoreFile && !imports.has('UALBF.FFI')) {
    fail(`EXTRA_FFI_FILES entry "${ffiFile}" is neither an UALBF/FFI*.lean file nor directly imports UALBF.FFI`);
  }
}

// 10c. Every declared edge in MODULE_SPECS matches an `import UALBF.*` line in the corresponding Lean file
const specById = new Map();
for (const spec of leanGraph.MODULE_SPECS) {
  if (specById.has(spec.id)) {
    fail(`Duplicate MODULE_SPECS node id "${spec.id}"`);
  }
  specById.set(spec.id, spec);
}
for (const spec of leanGraph.MODULE_SPECS) {
  const sourceFiles = spec.id === 'FFI' ? [...leanGraph.EXTRA_FFI_FILES] : [spec.file];
  const actualImports = new Set();
  let missingSource = false;
  for (const srcFile of sourceFiles) {
    const fileImports = readLeanUalbfImports(srcFile);
    if (!fileImports) {
      missingSource = true;
      continue;
    }
    for (const imp of fileImports) {
      actualImports.add(imp);
    }
  }
  if (missingSource) continue;

  for (const impId of spec.imports) {
    const targetSpec = specById.get(impId);
    if (!targetSpec) {
      fail(`MODULE_SPECS node "${spec.id}" declares unknown import "${impId}"`);
      continue;
    }
    const expectedLeanModule = leanFileToModuleName(targetSpec.file);
    if (!actualImports.has(expectedLeanModule)) {
      fail(
        `MODULE_SPECS edge "${spec.id}" -> "${impId}" does not match any "import ${expectedLeanModule}" in ${sourceFiles.join(', ')}`,
      );
    }
  }
}

if (errors.length > 0) {
  console.error(`Site check failed with ${errors.length} error(s):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

console.log(
  `Site check passed: ${requiredPages.length} pages, 4 declarative SVG islands, ${graphNodes.length} Lean proof graph nodes (${totalGraphTheorems} theorems), ${concreteNodes.length} concrete + ${schematicNodes.length} schematic DFS nodes verified, verified-manifests.json synced (${proofManifest.theorems.length} theorems), all JS chunks < 30 KB gzipped, zero broken links, zero JS on index.html.`,
);
