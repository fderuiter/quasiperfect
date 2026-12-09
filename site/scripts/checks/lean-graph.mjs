import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import ts from 'typescript';

async function loadLeanGraphModule(siteDir, proofManifestPath) {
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
    const manifestsJs = transpile(path.join(siteDir, 'src', 'lib', 'manifests.ts')).replace(
      /from\s+['"]\.\/theoremUtils['"]/g,
      "from './theoremUtils.mjs'",
    );
    const leanGraphJs = transpile(path.join(siteDir, 'src', 'lib', 'leanGraph.ts')).replace(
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

function leanFileToModuleName(relFile) {
  return relFile.replace(/\.lean$/, '').replace(/\//g, '.');
}

/**
 * Validate Lean proof graph coverage, EXTRA_FFI_FILES classification,
 * MODULE_SPECS import edges against Lean sources, and SSR SVG coordinate validity.
 */
export async function checkLeanGraph({ siteDir, leanProofsDir, proofManifestPath, proofManifest, proofsHtml, fail }) {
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
      const match = line.match(/^\s*import\s+(UALBF(?:\.[A-Za-z0-9_']+)+)\b/);
      if (match) {
        imports.add(match[1]);
      }
    }
    leanImportsCache.set(relFile, imports);
    return imports;
  }

  const { leanGraph, graphNodes } = await loadLeanGraphModule(siteDir, proofManifestPath);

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

  // b. Every file in EXTRA_FFI_FILES is either UALBF/FFI*.lean or directly imports UALBF.FFI
  for (const ffiFile of leanGraph.EXTRA_FFI_FILES) {
    const imports = readLeanUalbfImports(ffiFile);
    if (!imports) continue;
    const isFfiCoreFile = /^UALBF\/FFI[^/]*\.lean$/.test(ffiFile);
    if (!isFfiCoreFile && !imports.has('UALBF.FFI')) {
      fail(`EXTRA_FFI_FILES entry "${ffiFile}" is neither an UALBF/FFI*.lean file nor directly imports UALBF.FFI`);
    }
  }

  // c. Every declared edge in MODULE_SPECS matches an `import UALBF.*` line in the corresponding Lean file
  const specById = new Map();
  const specByCoord = new Map();
  for (const spec of leanGraph.MODULE_SPECS) {
    if (specById.has(spec.id)) {
      fail(`Duplicate MODULE_SPECS node id "${spec.id}"`);
    }
    specById.set(spec.id, spec);
    const coordKey = `${spec.col},${spec.row}`;
    const existingAtCoord = specByCoord.get(coordKey);
    if (existingAtCoord) {
      fail(
        `Duplicate MODULE_SPECS grid coordinate (col=${spec.col}, row=${spec.row}) shared by "${existingAtCoord}" and "${spec.id}"`,
      );
    } else {
      specByCoord.set(coordKey, spec.id);
    }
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

  // d. Static SSR proof graph SVG contains no NaN or undefined coordinates
  const proofSvgMatch = proofsHtml.match(/<svg\b[^>]*aria-labelledby="proof-svg-title proof-svg-desc"[\s\S]*?<\/svg>/);
  if (!proofSvgMatch) {
    fail('Built proofs/index.html is missing the SSR ProofGraphIsland <svg>');
  } else if (/\b(?:NaN|undefined)\b/.test(proofSvgMatch[0])) {
    fail('Built proofs/index.html ProofGraphIsland <svg> contains NaN or undefined coordinates');
  }

  return { nodeCount: graphNodes.length, theoremCount: totalGraphTheorems };
}
