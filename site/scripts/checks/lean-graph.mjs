import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import ts from 'typescript';

async function loadLeanGraphModule(siteDir, manifestPath, leanProofsDir) {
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

    const theoremUtilsJs = transpile(path.join(siteDir, 'src', 'lib', 'theoremUtils.ts'));
    const shardGroupingJs = transpile(path.join(siteDir, 'src', 'lib', 'shardGrouping.ts'));
    const manifestsJs = transpile(path.join(siteDir, 'src', 'lib', 'manifests.ts')).replace(
      /from\s+['"]\.\/theoremUtils['"]/g,
      "from './theoremUtils.mjs'",
    );
    const leanGraphJs = transpile(path.join(siteDir, 'src', 'lib', 'leanGraph.ts'))
      .replace(/from\s+['"]\.\/manifests['"]/g, "from './manifests.mjs'")
      .replace(/from\s+['"]\.\/shardGrouping['"]/g, "from './shardGrouping.mjs'");

    const theoremUtilsTmp = path.join(tmpDir, 'theoremUtils.mjs');
    const shardGroupingTmp = path.join(tmpDir, 'shardGrouping.mjs');
    const manifestsTmp = path.join(tmpDir, 'manifests.mjs');
    const leanGraphTmp = path.join(tmpDir, 'leanGraph.mjs');
    fs.writeFileSync(theoremUtilsTmp, theoremUtilsJs, 'utf-8');
    fs.writeFileSync(shardGroupingTmp, shardGroupingJs, 'utf-8');
    fs.writeFileSync(manifestsTmp, manifestsJs, 'utf-8');
    fs.writeFileSync(leanGraphTmp, leanGraphJs, 'utf-8');

    const prevManifestEnv = process.env.UALBF_MANIFEST_PATH;
    const prevLeanDirEnv = process.env.UALBF_LEAN_PROOFS_DIR;
    process.env.UALBF_MANIFEST_PATH = manifestPath;
    process.env.UALBF_LEAN_PROOFS_DIR = leanProofsDir;
    try {
      const shardGrouping = await import(pathToFileURL(shardGroupingTmp).href);
      const leanGraph = await import(pathToFileURL(leanGraphTmp).href);
      const graphNodes = leanGraph.buildLeanProofGraph();
      return { leanGraph, shardGrouping, graphNodes };
    } finally {
      if (prevManifestEnv === undefined) {
        delete process.env.UALBF_MANIFEST_PATH;
      } else {
        process.env.UALBF_MANIFEST_PATH = prevManifestEnv;
      }
      if (prevLeanDirEnv === undefined) {
        delete process.env.UALBF_LEAN_PROOFS_DIR;
      } else {
        process.env.UALBF_LEAN_PROOFS_DIR = prevLeanDirEnv;
      }
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function leanFileToModuleName(relFile) {
  return relFile.replace(/\.lean$/, '').replace(/\//g, '.');
}

/**
 * Validate Lean proof graph coverage, MODULE_SPECS import edges against Lean sources,
 * and SSR SVG coordinate validity.
 */
export async function checkLeanGraph({ siteDir, leanProofsDir, manifestPath, proofManifest, proofsHtml, fail }) {
  const leanImportsCache = new Map();
  function readLeanUalbfImports(relFile) {
    if (leanImportsCache.has(relFile)) {
      return leanImportsCache.get(relFile);
    }
    const fullPath = path.join(leanProofsDir, relFile);
    if (!fs.existsSync(fullPath)) {
      fail(`Lean source file referenced by leanGraph.ts not found: ${fullPath}`);
      leanImportsCache.set(relFile, null);
      return null;
    }
    const imports = new Set();
    for (const line of fs.readFileSync(fullPath, 'utf-8').split(/\r?\n/)) {
      const match = line.match(
        /^\s*import\s+((?:UALBF|NumberTheory|Quasiperfect|QuasiperfectCerts|Search)(?:\.[A-Za-z0-9_']+)*)\b/,
      );
      if (match) {
        imports.add(match[1]);
      }
    }
    leanImportsCache.set(relFile, imports);
    return imports;
  }

  const { leanGraph, shardGrouping, graphNodes } = await loadLeanGraphModule(siteDir, manifestPath, leanProofsDir);

  // a. Every theorem in proof_manifest.json maps to exactly one node in buildLeanProofGraph()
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
      fail(`Manifest theorem "${thm.name}" (${thm.file}) is not mapped to any node in buildLeanProofGraph()`);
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

  // b. Unique node IDs, valid 5-column (col, row) coordinates, and bidirectional Lean source import parity
  const specById = new Map();
  const specByModule = new Map();
  const specByCoord = new Map();
  for (const spec of leanGraph.MODULE_SPECS) {
    if (specById.has(spec.id)) {
      fail(`Duplicate derived graph node id "${spec.id}"`);
    }
    specById.set(spec.id, spec);
    specByModule.set(leanFileToModuleName(spec.file), spec);
    if (!Number.isInteger(spec.col) || spec.col < 0 || spec.col > 4) {
      fail(`Graph node "${spec.id}" has out-of-range column index col=${spec.col} (expected 0..4)`);
    }
    if (!Number.isInteger(spec.row) || spec.row < 0) {
      fail(`Graph node "${spec.id}" has invalid row index row=${spec.row}`);
    }
    const coordKey = `${spec.col},${spec.row}`;
    const existingAtCoord = specByCoord.get(coordKey);
    if (existingAtCoord) {
      fail(
        `Duplicate graph grid coordinate (col=${spec.col}, row=${spec.row}) shared by "${existingAtCoord}" and "${spec.id}"`,
      );
    } else {
      specByCoord.set(coordKey, spec.id);
    }
  }
  const shardsByParentId = new Map();
  for (const [shardFile, parentFile] of leanGraph.GROUPED_SHARD_FILES.entries()) {
    const parentSpec = specByModule.get(leanFileToModuleName(parentFile));
    if (parentSpec) {
      specByModule.set(leanFileToModuleName(shardFile), parentSpec);
      const list = shardsByParentId.get(parentSpec.id) ?? [];
      list.push(shardFile);
      shardsByParentId.set(parentSpec.id, list);
    }
  }

  // c. Ensure no certificate shards leak as standalone graph nodes
  const CERT_PARENT_STEM_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert).+\.lean$/;
  for (const spec of leanGraph.MODULE_SPECS) {
    if (!spec.file.startsWith('QuasiperfectCerts/')) continue;
    if (shardGrouping.CERT_SHARD_RE.test(spec.file)) {
      fail(
        `Certificate shard "${spec.file}" leaked as standalone graph node "${spec.id}" instead of grouping under its parent certificate`,
      );
      continue;
    }
    if (!spec.file.endsWith('Cert.lean')) {
      const parentStemMatch = spec.file.match(CERT_PARENT_STEM_RE);
      if (parentStemMatch) {
        const parentCertFile = `${parentStemMatch[1]}.lean`;
        if (fs.existsSync(path.join(leanProofsDir, parentCertFile))) {
          const parentImports = readLeanUalbfImports(parentCertFile);
          if (parentImports?.has(leanFileToModuleName(spec.file))) {
            fail(
              `Certificate module "${spec.file}" leaked as standalone graph node "${spec.id}" despite parent "${parentCertFile}" importing it`,
            );
          }
        }
      }
    }
  }

  for (const spec of leanGraph.MODULE_SPECS) {
    const sourceFiles = [spec.file, ...(shardsByParentId.get(spec.id) ?? [])];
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

    const expectedTargetIds = new Set();
    for (const impMod of actualImports) {
      const targetSpec = specByModule.get(impMod);
      if (targetSpec && targetSpec.id !== spec.id) {
        expectedTargetIds.add(targetSpec.id);
      }
    }

    const declaredTargetIds = new Set(spec.imports);
    for (const impId of spec.imports) {
      const targetSpec = specById.get(impId);
      if (!targetSpec) {
        fail(`Graph node "${spec.id}" declares unknown import "${impId}"`);
        continue;
      }
      if (!expectedTargetIds.has(impId)) {
        const expectedLeanModule = leanFileToModuleName(targetSpec.file);
        fail(
          `Graph edge "${spec.id}" -> "${impId}" does not match any "import ${expectedLeanModule}" in ${sourceFiles.join(', ')}`,
        );
      }
    }
    for (const expectedId of expectedTargetIds) {
      if (!declaredTargetIds.has(expectedId)) {
        fail(
          `Graph node "${spec.id}" is missing derived import edge to "${expectedId}" present in ${sourceFiles.join(', ')}`,
        );
      }
    }
  }

  // d. Static SSR proof graph SVG contains no NaN or undefined coordinates
  const proofSvgMatch = proofsHtml.match(/<svg\b[^>]*aria-labelledby="proof-svg-title proof-svg-desc"[\s\S]*?<\/svg>/);
  if (!proofSvgMatch) {
    fail('Built proofs/index.html is missing the SSR ProofGraphIsland <svg>');
  } else if (/\b(?:NaN|undefined)\b/.test(proofSvgMatch[0])) {
    fail('Built proofs/index.html ProofGraphIsland <svg> contains NaN or undefined coordinates');
  }

  return { nodeCount: graphNodes.length, theoremCount: totalGraphTheorems };
}
