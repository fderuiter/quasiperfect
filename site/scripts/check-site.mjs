#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');
const DIST_DIR = path.join(SITE_DIR, 'dist');
const UALBF_DIR = path.resolve(SITE_DIR, '../ualbf-project');
const BASE_PATH = (process.env.ASTRO_BASE || '/quasiperfect').replace(/\/$/, '');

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

// 2. Load authoritative manifests and verify traceability
const proofManifestPath =
  process.env.UALBF_PROOF_MANIFEST_PATH || path.join(UALBF_DIR, 'proof_manifest.json');
const boundsManifestPath =
  process.env.UALBF_BOUNDS_MANIFEST_PATH || path.join(UALBF_DIR, 'bounds_manifest.json');

const proofManifest = JSON.parse(fs.readFileSync(proofManifestPath, 'utf-8'));
const boundsManifest = JSON.parse(fs.readFileSync(boundsManifestPath, 'utf-8'));

if (!proofManifest.theorems?.length) fail('proof_manifest.json has no theorems');
if (!boundsManifest.omega_bounds?.prasad_sunitha) fail('bounds_manifest.json missing prasad_sunitha');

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

// 4. Verify prototype caveats appear on overview, foundations, and bounds views
for (const page of ['index.html', 'foundations/index.html', 'bounds/index.html']) {
  const html = pageContents.get(page) || '';
  if (!html.includes('does not establish any lower bound on N')) {
    fail(`Prototype caveat summary missing from ${page}`);
  }
  if (!html.includes('sieve_limit = 0 and max_exponent = 0')) {
    fail(`Prototype dynamic bounds caveat missing from ${page}`);
  }
}

// 5. Verify KaTeX pre-rendering and zero KaTeX errors
for (const [page, html] of pageContents.entries()) {
  if (html.includes('katex-error')) {
    fail(`KaTeX rendering error detected in ${page}`);
  }
}
if (!indexHtml.includes('class="katex"')) {
  fail('Pre-rendered KaTeX markup not found in index.html');
}

// 6. Verify zero broken internal links & basic accessibility structure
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

  let match;
  while ((match = attrRegex.exec(html)) !== null) {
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

if (errors.length > 0) {
  console.error(`Site check failed with ${errors.length} error(s):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

console.log(
  `Site check passed: ${requiredPages.length} pages, ${proofManifest.theorems.length} theorems traced, zero broken internal links, zero JS on index.html.`,
);
