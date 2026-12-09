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
const DEFAULT_SITE_DATA_PATH = path.resolve(SITE_DIR, '../site-data/verified_claims.json');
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

// 2. Load authoritative verified_claims.json bundle and verify traceability
const siteDataPath = process.env.UALBF_SITE_DATA_PATH || DEFAULT_SITE_DATA_PATH;
if (!fs.existsSync(siteDataPath)) {
  fail(`Missing authoritative verified claims bundle: ${siteDataPath}`);
  console.error(`Error: ${siteDataPath} does not exist.`);
  process.exit(1);
}

const siteDataRaw = fs.readFileSync(siteDataPath, 'utf-8');
const siteData = JSON.parse(siteDataRaw);
const allTheorems = [...(siteData.theorems?.proven || []), ...(siteData.theorems?.conjectural || [])];

if (!allTheorems.length) fail('verified_claims.json has no theorems');
if (!siteData.omega_bounds?.prasad_sunitha) fail('verified_claims.json missing prasad_sunitha');
if (!siteData.euler_ceiling?.div_3) fail('verified_claims.json missing euler_ceiling.div_3');
if (!siteData.verified_bounds?.milestones?.length) fail('verified_claims.json missing verified_bounds.milestones');
if (!siteData.tcb_files?.length) fail('verified_claims.json missing tcb_files');

// 2b. Verify build-time generated JSON endpoints match authoritative verified_claims.json identically
for (const relEndpoint of ['data/verified-manifests.json', 'data/verified-claims.json']) {
  const generatedDataPath = path.join(DIST_DIR, relEndpoint);
  if (!fs.existsSync(generatedDataPath)) {
    fail(`Missing build-time generated JSON bundle: dist/${relEndpoint}`);
  } else {
    const generatedRaw = fs.readFileSync(generatedDataPath, 'utf-8');
    if (generatedRaw !== siteDataRaw) {
      fail(`dist/${relEndpoint} does not match authoritative site-data/verified_claims.json`);
    }
  }
}

const proofsHtml = pageContents.get('proofs/index.html') || '';
for (const thm of allTheorems) {
  if (!proofsHtml.includes(thm.name)) {
    fail(`Theorem from verified_claims.json missing from proofs page: ${thm.name}`);
  }
}
for (const tcbEntry of siteData.tcb_files || []) {
  if (!proofsHtml.includes(tcbEntry.file)) {
    fail(`TCB file from verified_claims.json missing from proofs/index.html: ${tcbEntry.file}`);
  }
  if (!proofsHtml.includes(tcbEntry.checksum)) {
    fail(`TCB checksum from verified_claims.json missing from proofs/index.html for ${tcbEntry.file}`);
  }
}

const boundsHtml = pageContents.get('bounds/index.html') || '';
const expectedBoundTokens = [
  String(siteData.omega_bounds.prasad_sunitha.proof_bound),
  String(siteData.omega_bounds.hagis1982.proof_bound),
  String(siteData.euler_ceiling.num),
  String(siteData.euler_ceiling.den),
  `${siteData.euler_ceiling.div_3.num} / ${siteData.euler_ceiling.div_3.den}`,
  String(siteData.overflow_threshold.num),
  String(siteData.crt_obstruction.modulus_product),
  String(siteData.touchard_mod_24.modulus),
  'prasad_sunitha',
  'hagis1982',
  'euler_ceiling.div_3',
];
for (const token of expectedBoundTokens) {
  if (!boundsHtml.includes(token)) {
    fail(`Expected verified_claims.json value "${token}" missing from bounds/index.html`);
  }
}
const escapeHtml = (str) => String(str).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

for (const milestone of siteData.verified_bounds.milestones || []) {
  if (!boundsHtml.includes(escapeHtml(milestone.label))) {
    fail(`Expected verified_bounds.milestones label "${milestone.label}" missing from bounds/index.html`);
  }
  if (!boundsHtml.includes(escapeHtml(milestone.id))) {
    fail(`Expected verified_bounds.milestones id "${milestone.id}" missing from bounds/index.html`);
  }
  if (!boundsHtml.includes(escapeHtml(milestone.reference))) {
    fail(`Expected verified_bounds.milestones reference "${milestone.reference}" missing from bounds/index.html`);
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
const expectedDynamicBoundsClause = `sieve_limit = ${siteData.search_bounds.sieve_limit} and max_exponent = ${siteData.search_bounds.max_exponent}`;
for (const page of ['index.html', 'foundations/index.html', 'bounds/index.html']) {
  const html = pageContents.get(page) || '';
  if (!html.includes('does not establish any lower bound on N')) {
    fail(`Prototype caveat summary missing from ${page}`);
  }
  if (!html.includes(expectedDynamicBoundsClause)) {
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
const bipartitionThm = allTheorems.find((t) => t.name === 'UALBF.Engine.Bipartition.no_solution_no_qpn');
const dfsNodes = dfsTree.buildDfsTreeNodes({
  prefixStopThreshold: siteData.search_bounds.prefix_stop_threshold,
  eulerCeilingNum: siteData.euler_ceiling.num,
  eulerCeilingDen: siteData.euler_ceiling.den,
  overflowNum: siteData.overflow_threshold.num,
  overflowDen: siteData.overflow_threshold.den,
  prasadSunithaBound: siteData.omega_bounds.prasad_sunitha.proof_bound,
  div5Coprime3Bound: siteData.omega_bounds.div_5_coprime_3.proof_bound,
  hagis1982Bound: siteData.omega_bounds.hagis1982.proof_bound,
  conjecturalCeilingLog10: siteData.conjectural_bounds.target_max_log10_ceiling,
  conjecturalActive: siteData.conjectural_bounds.active,
  bipartitionTheorem: bipartitionThm ? bipartitionThm.name : 'UALBF.Engine.Bipartition.no_solution_no_qpn',
});

const overflowThreshold = bigintMath.makeRational(
  BigInt(siteData.overflow_threshold.num),
  BigInt(siteData.overflow_threshold.den),
);
const eulerCeiling = bigintMath.makeRational(BigInt(siteData.euler_ceiling.num), BigInt(siteData.euler_ceiling.den));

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

if (errors.length > 0) {
  console.error(`Site check failed with ${errors.length} error(s):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

console.log(
  `Site check passed: ${requiredPages.length} pages, 4 declarative SVG islands, ${concreteNodes.length} concrete + ${schematicNodes.length} schematic DFS nodes verified, verified-manifests.json & verified-claims.json synced (${allTheorems.length} theorems, ${siteData.tcb_files.length} TCB files, ${siteData.verified_bounds.milestones.length} milestones), all JS chunks < 30 KB gzipped, zero broken links, zero JS on index.html.`,
);
