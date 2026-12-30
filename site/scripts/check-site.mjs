#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import zlib from 'node:zlib';
import { loadDfsModules, verifyDfsTree } from './checks/dfs-tree.mjs';
import { checkLeanGraph } from './checks/lean-graph.mjs';
import { checkRaycastPresets } from './checks/raycast-presets.mjs';
import { checkResultsNarrative } from './checks/results-narrative.mjs';
import { loadOrComputeTcbManifest } from './checks/tcb-manifest.mjs';
import { validateJsonSchema } from './validate-json-schema.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');
const DIST_DIR = path.join(SITE_DIR, 'dist');
const REPO_ROOT = path.resolve(SITE_DIR, '..');
const UALBF_DIR = path.resolve(SITE_DIR, '../ualbf-project');
const LEAN_PROOFS_DIR = process.env.UALBF_LEAN_PROOFS_DIR || REPO_ROOT;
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
const requiredPages = [
  'index.html',
  'results/index.html',
  'explainer/index.html',
  'foundations/index.html',
  'proofs/index.html',
  'bounds/index.html',
];

const pageContents = new Map();
for (const rel of requiredPages) {
  const full = path.join(DIST_DIR, rel);
  if (!fs.existsSync(full)) {
    fail(`Missing built HTML page: ${rel}`);
  } else {
    pageContents.set(rel, fs.readFileSync(full, 'utf-8'));
  }
}

// 2. Load authoritative manifest.json and verify traceability
const manifestPath = process.env.UALBF_MANIFEST_PATH || path.join(REPO_ROOT, 'manifest.json');
if (!fs.existsSync(manifestPath)) {
  fail(`Missing authoritative manifest: ${manifestPath}`);
  console.error(`Error: ${manifestPath} does not exist.`);
  process.exit(1);
}

const rawManifest = JSON.parse(fs.readFileSync(manifestPath, 'utf-8'));
const proofManifest = {
  ...rawManifest,
  ghost_pruning_bindings: rawManifest.ghost_pruning_bindings ?? {},
};
const boundsManifest = rawManifest.bounds;
if (!boundsManifest || typeof boundsManifest !== 'object') {
  fail(`manifest.json at ${manifestPath} is missing required "bounds" object`);
  console.error(`Error: ${manifestPath} is missing required "bounds" object.`);
  process.exit(1);
}
const tcbManifest = loadOrComputeTcbManifest({
  ualbfDir: UALBF_DIR,
  manifestPath,
  tcbManifestPath: process.env.UALBF_TCB_MANIFEST_PATH,
});

if (!proofManifest.theorems?.length) fail('manifest.json has no theorems');
if (!tcbManifest.tcb_files?.length) fail('TCB manifest missing tcb_files');
if (!boundsManifest.omega_bounds?.prasad_sunitha) fail('manifest.json bounds missing prasad_sunitha');
if (!boundsManifest.euler_ceiling?.div_3) fail('manifest.json bounds missing euler_ceiling.div_3');
if (!boundsManifest.verified_bounds?.milestones?.length) {
  fail('manifest.json bounds missing verified_bounds.milestones');
}

// 2b. Verify build-time generated JSON manifest bundle against its formal schema and authoritative manifests
const generatedDataPath = path.join(DIST_DIR, 'data', 'verified-manifests.json');
const verifiedManifestsSchemaPath = path.join(SITE_DIR, 'schemas', 'verified-manifests.schema.json');
if (!fs.existsSync(verifiedManifestsSchemaPath)) {
  fail('Missing formal JSON Schema: schemas/verified-manifests.schema.json');
}
if (!fs.existsSync(generatedDataPath)) {
  fail('Missing build-time generated JSON bundle: dist/data/verified-manifests.json');
} else {
  const generated = JSON.parse(fs.readFileSync(generatedDataPath, 'utf-8'));
  if (fs.existsSync(verifiedManifestsSchemaPath)) {
    const schema = JSON.parse(fs.readFileSync(verifiedManifestsSchemaPath, 'utf-8'));
    const schemaBoundsProps = schema.properties?.bounds?.properties || {};
    const schemaBoundsRequired = new Set(schema.properties?.bounds?.required || []);
    for (const topKey of Object.keys(boundsManifest)) {
      if (!Object.hasOwn(schemaBoundsProps, topKey)) {
        fail(
          `Top-level key "${topKey}" in bounds_manifest.json is missing from site/schemas/verified-manifests.schema.json (properties.bounds.properties)`,
        );
      }
      if (!schemaBoundsRequired.has(topKey)) {
        fail(
          `Top-level key "${topKey}" in bounds_manifest.json is missing from site/schemas/verified-manifests.schema.json (properties.bounds.required)`,
        );
      }
    }
    const schemaErrors = validateJsonSchema(generated, schema);
    for (const err of schemaErrors) {
      fail(`verified-manifests.json schema violation: ${err}`);
    }
  }
  if (generated.hashes?.verified_logic_hash !== tcbManifest.verified_logic_hash) {
    fail('verified-manifests.json verified_logic_hash does not match build-time TCB manifest');
  }
  if (generated.hashes?.verified_extension_hash !== tcbManifest.verified_extension_hash) {
    fail('verified-manifests.json verified_extension_hash does not match build-time TCB manifest');
  }
  if (generated.hashes?.bounds_manifest_hash !== proofManifest.bounds_manifest_hash) {
    fail('verified-manifests.json bounds_manifest_hash does not match proof_manifest.json');
  }
  if (generated.proof_files_count !== proofManifest.proof_files.length) {
    fail(
      `verified-manifests.json proof_files_count (${generated.proof_files_count}) != proof_manifest.json (${proofManifest.proof_files.length})`,
    );
  }
  if (generated.theorems?.length !== proofManifest.theorems.length) {
    fail(
      `verified-manifests.json theorem count (${generated.theorems?.length}) != proof_manifest.json (${proofManifest.theorems.length})`,
    );
  }
  const generatedTheoremsByName = new Map();
  for (const genThm of generated.theorems || []) {
    if (generatedTheoremsByName.has(genThm.name)) {
      fail(`Duplicate theorem in verified-manifests.json: ${genThm.name}`);
    } else {
      generatedTheoremsByName.set(genThm.name, genThm);
    }
  }
  for (const thm of proofManifest.theorems) {
    const genThm = generatedTheoremsByName.get(thm.name);
    if (!genThm) {
      fail(`Theorem from proof_manifest.json missing from dist/data/verified-manifests.json: ${thm.name}`);
      continue;
    }
    if (genThm.file !== thm.file) {
      fail(`verified-manifests.json file mismatch for ${thm.name}: "${genThm.file}" != "${thm.file}"`);
    }
    if (genThm.checksum !== thm.checksum) {
      fail(`verified-manifests.json checksum mismatch for ${thm.name}: "${genThm.checksum}" != "${thm.checksum}"`);
    }
    if (genThm.status !== thm.status) {
      fail(`verified-manifests.json status mismatch for ${thm.name}: "${genThm.status}" != "${thm.status}"`);
    }
    if (genThm.module !== thm.module) {
      fail(`verified-manifests.json module mismatch for ${thm.name}: "${genThm.module}" != "${thm.module}"`);
    }
    if (genThm.target !== thm.target) {
      fail(`verified-manifests.json target mismatch for ${thm.name}: "${genThm.target}" != "${thm.target}"`);
    }
    if (genThm.pure_kernel !== thm.pure_kernel) {
      fail(
        `verified-manifests.json pure_kernel mismatch for ${thm.name}: "${String(genThm.pure_kernel)}" != "${String(thm.pure_kernel)}"`,
      );
    }
    if (genThm.uses_sorry !== thm.uses_sorry) {
      fail(
        `verified-manifests.json uses_sorry mismatch for ${thm.name}: "${String(genThm.uses_sorry)}" != "${String(thm.uses_sorry)}"`,
      );
    }
    if (genThm.uses_of_reduce_bool !== thm.uses_of_reduce_bool) {
      fail(
        `verified-manifests.json uses_of_reduce_bool mismatch for ${thm.name}: "${String(genThm.uses_of_reduce_bool)}" != "${String(thm.uses_of_reduce_bool)}"`,
      );
    }
    if (JSON.stringify(genThm.axioms) !== JSON.stringify(thm.axioms)) {
      fail(`verified-manifests.json axioms mismatch for ${thm.name}`);
    }
    if (JSON.stringify(genThm.custom_axioms) !== JSON.stringify(thm.custom_axioms)) {
      fail(`verified-manifests.json custom_axioms mismatch for ${thm.name}`);
    }
  }
  if (generated.tcb_files?.length !== tcbManifest.tcb_files.length) {
    fail(
      `verified-manifests.json tcb_files count (${generated.tcb_files?.length}) != TCB manifest (${tcbManifest.tcb_files.length})`,
    );
  }
  if (generated.bounds?.verified_bounds?.milestones?.length !== boundsManifest.verified_bounds.milestones.length) {
    fail(
      `verified-manifests.json milestones count (${generated.bounds?.verified_bounds?.milestones?.length}) != bounds_manifest.json (${boundsManifest.verified_bounds.milestones.length})`,
    );
  }
  if (
    generated.bounds?.verified_bounds?.highest_sharded_cert_log10 !==
    boundsManifest.verified_bounds.highest_sharded_cert_log10
  ) {
    fail(
      `verified-manifests.json highest_sharded_cert_log10 (${String(generated.bounds?.verified_bounds?.highest_sharded_cert_log10)}) != manifest.json (${String(boundsManifest.verified_bounds.highest_sharded_cert_log10)})`,
    );
  }
  if (
    generated.bounds?.verified_bounds?.highest_analytical_log10 !==
    boundsManifest.verified_bounds.highest_analytical_log10
  ) {
    fail(
      `verified-manifests.json highest_analytical_log10 (${String(generated.bounds?.verified_bounds?.highest_analytical_log10)}) != manifest.json (${String(boundsManifest.verified_bounds.highest_analytical_log10)})`,
    );
  }
}

const SSR_THEOREM_PAGE_SIZE = 25;
const theoremSlug = (name) => `thm-${name.toLowerCase().replace(/[^a-z0-9]+/g, '-')}`;
const proofsHtml = pageContents.get('proofs/index.html') || '';
const firstPageTheorems = proofManifest.theorems.slice(0, SSR_THEOREM_PAGE_SIZE);
for (const thm of firstPageTheorems) {
  const slug = theoremSlug(thm.name);
  if (!proofsHtml.includes(thm.name)) {
    fail(`First-page SSR theorem from proof_manifest.json missing from proofs page: ${thm.name}`);
  }
  if (!proofsHtml.includes(`id="${slug}"`)) {
    fail(`First-page SSR theorem row anchor id="${slug}" missing from proofs page: ${thm.name}`);
  }
  if (!proofsHtml.includes(`href="#${slug}"`)) {
    fail(`First-page SSR theorem permalink href="#${slug}" missing from proofs page: ${thm.name}`);
  }
}
const expectedManifestHref = `${BASE_PATH}/data/verified-manifests.json`;
if (!proofsHtml.includes(`href="${expectedManifestHref}"`)) {
  fail(`Built proofs/index.html is missing a direct link to ${expectedManifestHref} for JS-disabled access`);
}
for (const tcbEntry of tcbManifest.tcb_files || []) {
  if (!proofsHtml.includes(tcbEntry.file)) {
    fail(`TCB file from TCB manifest missing from proofs/index.html: ${tcbEntry.file}`);
  }
  if (!proofsHtml.includes(tcbEntry.checksum)) {
    fail(`TCB checksum from TCB manifest missing from proofs/index.html for ${tcbEntry.file}`);
  }
}

const boundsHtml = pageContents.get('bounds/index.html') || '';
const expectedBoundTokens = [
  String(boundsManifest.omega_bounds.prasad_sunitha.proof_bound),
  String(boundsManifest.omega_bounds.hagis1982.proof_bound),
  String(boundsManifest.euler_ceiling.num),
  String(boundsManifest.euler_ceiling.den),
  `${boundsManifest.euler_ceiling.div_3.num} / ${boundsManifest.euler_ceiling.div_3.den}`,
  String(boundsManifest.overflow_threshold.num),
  String(boundsManifest.crt_obstruction.modulus_product),
  String(boundsManifest.touchard_mod_24.modulus),
  'prasad_sunitha',
  'hagis1982',
  'euler_ceiling.div_3',
  'static_suffix_bounds_offset',
];
for (const token of expectedBoundTokens) {
  if (!boundsHtml.includes(token)) {
    fail(`Expected bounds_manifest.json value "${token}" missing from bounds/index.html`);
  }
}
const escapeHtml = (str) => String(str).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

for (const milestone of boundsManifest.verified_bounds.milestones || []) {
  if (!boundsHtml.includes(escapeHtml(milestone.label))) {
    fail(`Expected verified_bounds.milestones label "${milestone.label}" missing from bounds/index.html`);
  }
  if (!boundsHtml.includes(escapeHtml(milestone.id))) {
    fail(`Expected verified_bounds.milestones id "${milestone.id}" missing from bounds/index.html`);
  }
  if (!boundsHtml.includes(escapeHtml(milestone.reference))) {
    fail(`Expected verified_bounds.milestones reference "${milestone.reference}" missing from bounds/index.html`);
  }
  if (!boundsHtml.includes(`<code>${escapeHtml(milestone.verification_method)}</code>`)) {
    fail(
      `Expected verified_bounds.milestones verification_method "${milestone.verification_method}" missing from bounds/index.html`,
    );
  }
  if (milestone.shard_count !== null) {
    const shardText = `${milestone.shard_count} ${milestone.shard_count === 1 ? 'shard' : 'shards'}`;
    if (!boundsHtml.includes(shardText)) {
      fail(`Expected shard count "${shardText}" for milestone "${milestone.id}" missing from bounds/index.html`);
    }
  }
  if (milestone.root_sha256) {
    const prefix = milestone.root_sha256.slice(0, 16);
    if (!boundsHtml.includes(prefix)) {
      fail(`Expected root_sha256 prefix "${prefix}" for milestone "${milestone.id}" missing from bounds/index.html`);
    }
  }
}
if (boundsHtml.includes('Not yet published')) {
  fail('bounds/index.html must not hide verified milestones behind "Not yet published"');
}

// 3. Verify zero client JavaScript on static-only overview and explainer pages and milestone claim traceability
const indexHtml = pageContents.get('index.html') || '';
if (/<script\b/i.test(indexHtml)) {
  fail('Homepage index.html must ship zero client JavaScript (<script> tag detected)');
}
const expectedIndexMilestones = [
  'UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19',
  'UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3',
  'UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3',
  'UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound',
];
for (const token of expectedIndexMilestones) {
  if (!indexHtml.includes(token)) {
    fail(`Expected milestone reference "${token}" missing from index.html`);
  }
}
const explainerHtml = pageContents.get('explainer/index.html') || '';
if (/<script\b/i.test(explainerHtml)) {
  fail('Explainer page explainer/index.html must ship zero client JavaScript (<script> tag detected)');
}
const expectedExplainerTokens = [
  String(boundsManifest.euler_ceiling.num),
  String(boundsManifest.euler_ceiling.den),
  (boundsManifest.euler_ceiling.num / boundsManifest.euler_ceiling.den).toFixed(4),
  String(boundsManifest.euler_ceiling.div_3.num),
  String(boundsManifest.euler_ceiling.div_3.den),
  (boundsManifest.euler_ceiling.div_3.num / boundsManifest.euler_ceiling.div_3.den).toFixed(4),
  'qpn_totient_bound_div_3',
];
for (const token of expectedExplainerTokens) {
  if (!explainerHtml.includes(token)) {
    fail(`Expected Euler ceiling reference "${token}" missing from explainer/index.html`);
  }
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

const requiredFoundationsTcbCitations = ['checkPrimalityCert_sound', 'checkCompositenessWitness_sound'];
for (const token of requiredFoundationsTcbCitations) {
  if (!foundationsHtml.includes(token)) {
    fail(`Expected TCB witness soundness citation "${token}" missing from foundations/index.html`);
  }
}

const requiredProofsTcbCitations = [
  'checkShardedCert_sound',
  'checkPrimalityCert_sound',
  'checkCompositenessWitness_sound',
  'CertTree.shardRef',
];
for (const token of requiredProofsTcbCitations) {
  if (!proofsHtml.includes(token)) {
    fail(`Expected TCB certificate/witness citation "${token}" missing from proofs/index.html`);
  }
}

const supersededTcbPhrases = ['No unverified 12-base assumption in TCB'];
for (const [page, html] of [
  ['foundations/index.html', foundationsHtml],
  ['proofs/index.html', proofsHtml],
]) {
  for (const phrase of supersededTcbPhrases) {
    if (html.includes(phrase)) {
      fail(`Superseded TCB phrase "${phrase}" detected in ${page}`);
    }
  }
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

// 6. Verify prototype caveats appear on overview, explainer, foundations, and bounds views
const expectedDynamicBoundsClause = `sieve_limit = ${boundsManifest.search_bounds.sieve_limit.value} and max_exponent = ${boundsManifest.search_bounds.max_exponent.value}`;
for (const page of ['index.html', 'explainer/index.html', 'foundations/index.html', 'bounds/index.html']) {
  const html = pageContents.get(page) || '';
  if (!html.includes('does not establish any lower bound on N')) {
    fail(`Prototype caveat summary missing from ${page}`);
  }
  if (!html.includes(expectedDynamicBoundsClause)) {
    fail(`Prototype dynamic bounds caveat missing from ${page}`);
  }
}

const forbiddenActiveCdgPhrases = [
  'The CDG &quot;forced cascade&quot; pruning rule',
  'The CDG "forced cascade" pruning rule',
  'CDG / Rule B Prune',
  'unverified prototype heuristics (CDG forced-cascade',
  'Unverified prototype rules (such as CDG forced-cascade',
  'CDG forced-cascade treats primes dividing sigma(N)',
  'prototype rules like CDG forced-cascade',
];
for (const [page, html] of pageContents.entries()) {
  for (const phrase of forbiddenActiveCdgPhrases) {
    if (html.includes(phrase)) {
      fail(`Stale active CDG forced-cascade pruning claim "${phrase}" detected in ${page}`);
    }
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
if (!explainerHtml.includes('class="katex"')) {
  fail('Pre-rendered KaTeX markup not found in explainer/index.html');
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
    if (BASE_PATH && relPath.startsWith(`${BASE_PATH}/`)) {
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

// 9. Modular domain checks (site/scripts/checks/ prevents monolithic merge conflicts)
const { bigintMath, dfsTree } = await loadDfsModules(SITE_DIR);
const { concreteCount, schematicCount } = verifyDfsTree({
  bigintMath,
  dfsTree,
  proofManifest,
  boundsManifest,
  foundationsHtml,
  fail,
});

const { presetCount } = checkRaycastPresets({
  siteDir: SITE_DIR,
  ualbfDir: UALBF_DIR,
  foundationsHtml,
  bigintMath,
  fail,
});

const { nodeCount, theoremCount } = await checkLeanGraph({
  siteDir: SITE_DIR,
  leanProofsDir: LEAN_PROOFS_DIR,
  manifestPath,
  proofManifest,
  proofsHtml,
  fail,
});

const resultsHtml = pageContents.get('results/index.html') || '';
const {
  groupCount: resultsGroupCount,
  entryCount: resultsEntryCount,
  unconditionalTheoremRefs,
  conjecturalTheoremRefs,
  coveredModules: resultsCoveredModules,
  allowlistedModules: resultsAllowlistedModules,
  quasiperfectCoveredModules,
  quasiperfectAllowlistedModules,
  quasiperfectCertsCoveredModules,
  quasiperfectCertsAllowlistedModules,
} = await checkResultsNarrative({
  siteDir: SITE_DIR,
  proofManifest,
  boundsManifest,
  resultsHtml,
  fail,
});

if (errors.length > 0) {
  console.error(`Site check failed with ${errors.length} error(s):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

const summaryParts = [
  `${requiredPages.length} pages`,
  '4 declarative SVG islands',
  `${nodeCount} Lean proof graph nodes (${theoremCount} theorems)`,
  `${resultsGroupCount} results groups / ${resultsEntryCount} narrative entries (${unconditionalTheoremRefs} unconditional + ${conjecturalTheoremRefs} conjectural proof cards; ${resultsCoveredModules} cited + ${resultsAllowlistedModules} allowlisted modules across Quasiperfect/ [${quasiperfectCoveredModules}+${quasiperfectAllowlistedModules}] & QuasiperfectCerts/ [${quasiperfectCertsCoveredModules}+${quasiperfectCertsAllowlistedModules}])`,
  `${concreteCount} concrete + ${schematicCount} schematic DFS nodes verified`,
  `${presetCount} raycast prefix presets verified`,
  `verified-manifests.json synced (${proofManifest.theorems.length} theorems, ${tcbManifest.tcb_files.length} TCB files, ${boundsManifest.verified_bounds.milestones.length} milestones)`,
  'all JS chunks < 30 KB gzipped',
  'zero broken links',
  'zero JS on index.html, results/index.html & explainer/index.html',
];

console.log(`Site check passed: ${summaryParts.join(', ')}.`);
