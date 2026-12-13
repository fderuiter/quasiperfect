import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';

function extractRaycastPrefixPresets(sourceFile) {
  const presets = [];
  function visit(node) {
    if (
      ts.isVariableDeclaration(node) &&
      ts.isIdentifier(node.name) &&
      node.name.text === 'PREFIX_PRESETS' &&
      node.initializer &&
      ts.isArrayLiteralExpression(node.initializer)
    ) {
      for (const elem of node.initializer.elements) {
        if (!ts.isObjectLiteralExpression(elem)) continue;
        const entry = {};
        for (const prop of elem.properties) {
          if (!ts.isPropertyAssignment(prop) || !ts.isIdentifier(prop.name)) continue;
          const key = prop.name.text;
          if (ts.isStringLiteral(prop.initializer)) {
            entry[key] = prop.initializer.text;
          } else if (ts.isBigIntLiteral(prop.initializer)) {
            entry[key] = BigInt(prop.initializer.text.slice(0, -1));
          }
        }
        presets.push(entry);
      }
    }
    ts.forEachChild(node, visit);
  }
  visit(sourceFile);
  return presets;
}

/**
 * Validate RaycastPocklingtonIsland prefix presets (mod-8 admissibility + coprime invertibility)
 * and verify factorization.rs / TCB.md symbol and section citations against repository sources when available.
 */
export function checkRaycastPresets({ siteDir, ualbfDir, foundationsHtml, bigintMath, fail }) {
  const raycastIslandPath = path.join(siteDir, 'src', 'components', 'islands', 'RaycastPocklingtonIsland.tsx');
  const raycastIslandSrc = fs.readFileSync(raycastIslandPath, 'utf-8');
  const raycastSourceFile = ts.createSourceFile(
    path.basename(raycastIslandPath),
    raycastIslandSrc,
    ts.ScriptTarget.ES2022,
    true,
    ts.ScriptKind.TSX,
  );

  const raycastPresets = extractRaycastPrefixPresets(raycastSourceFile);
  if (raycastPresets.length === 0) {
    fail('No PREFIX_PRESETS found in site/src/components/islands/RaycastPocklingtonIsland.tsx');
  }

  for (const preset of raycastPresets) {
    if (
      typeof preset.id !== 'string' ||
      typeof preset.label !== 'string' ||
      typeof preset.nL !== 'bigint' ||
      typeof preset.sigmaNL !== 'bigint'
    ) {
      fail(`Malformed PREFIX_PRESETS entry in RaycastPocklingtonIsland.tsx: ${JSON.stringify(preset)}`);
      continue;
    }

    if (preset.nL <= 1n) {
      fail(`Raycast prefix preset "${preset.id}" must have nL > 1, got ${preset.nL}`);
      continue;
    }

    const nLFactors = bigintMath.factorizeExact(preset.nL);
    let expectedSigmaNL = 1n;
    for (const { prime, exp } of nLFactors) {
      if (prime < 3n) {
        fail(`Raycast prefix preset "${preset.id}" contains non-odd prime factor ${prime}`);
      }
      if (!Number.isInteger(exp) || exp < 2 || exp % 2 !== 0) {
        fail(`Raycast prefix preset "${preset.id}" prime ${prime} has non-positive-even exponent ${exp}`);
      }
      const sigma = bigintMath.computeSigmaPrimePower(prime, exp);
      const invalidFactors = bigintMath.factorizeExact(sigma).filter((f) => !f.validMod8);
      if (invalidFactors.length > 0) {
        const detail = invalidFactors.map((f) => `${f.prime} (mod 8 = ${f.mod8})`).join(', ');
        fail(`Raycast prefix preset "${preset.id}" fails Phase 1 mod-8 sieve at ${prime}^${exp}: ${detail}`);
      }
      expectedSigmaNL *= sigma;
    }

    if (preset.sigmaNL !== expectedSigmaNL) {
      fail(`Raycast prefix preset "${preset.id}" sigmaNL mismatch: got ${preset.sigmaNL}, expected ${expectedSigmaNL}`);
    }

    const congruence = bigintMath.computeBipartitionCongruence(preset.nL, preset.sigmaNL);
    if (congruence.gcdTwoNLSigma !== 1n) {
      fail(
        `Raycast prefix preset "${preset.id}" is non-invertible: gcd(2 * ${preset.nL}, ${preset.sigmaNL}) = ${congruence.gcdTwoNLSigma} (expected 1)`,
      );
    }
    if (congruence.inverseModSigma === null || congruence.targetResidue === null) {
      fail(`Raycast prefix preset "${preset.id}" produced null modular inverse or target residue`);
    }
  }

  if (raycastIslandSrc.includes("?? 'none'")) {
    fail('RaycastPocklingtonIsland.tsx still uses unexplained bare "none" fallback');
  }
  if (!raycastIslandSrc.includes('congruence.gcdTwoNLSigma')) {
    fail('RaycastPocklingtonIsland.tsx must surface congruence.gcdTwoNLSigma in non-invertible fallback strings');
  }

  const hardcodedLineCitationPattern = /\b(?:factorization\.rs|TCB\.md):L\d+(?:-L\d+)?\b/g;
  for (const match of new Set([...raycastIslandSrc.matchAll(hardcodedLineCitationPattern)].map((m) => m[0]))) {
    fail(
      `RaycastPocklingtonIsland.tsx contains hardcoded line citation "${match}" (use symbol or section citations instead)`,
    );
  }
  for (const match of new Set([...foundationsHtml.matchAll(hardcodedLineCitationPattern)].map((m) => m[0]))) {
    fail(
      `Built foundations/index.html contains hardcoded line citation "${match}" (use symbol or section citations instead)`,
    );
  }

  const requiredCitations = [
    'verified_is_prime',
    'generate_and_verify_pocklington',
    'factorization.rs',
    'TCB.md §3',
    'checkPrimalityCert_sound',
    'checkCompositenessWitness_sound',
    'checkSidecarResolutionBundle_sound',
  ];
  for (const citation of requiredCitations) {
    if (!raycastIslandSrc.includes(citation)) {
      fail(`RaycastPocklingtonIsland.tsx is missing required citation "${citation}"`);
    }
    if (!foundationsHtml.includes(citation)) {
      fail(`Built foundations/index.html is missing required citation "${citation}"`);
    }
  }

  const supersededPhrases = ['No unverified 12-base assumption in TCB'];
  for (const phrase of supersededPhrases) {
    if (raycastIslandSrc.includes(phrase)) {
      fail(`RaycastPocklingtonIsland.tsx contains superseded TCB phrase "${phrase}"`);
    }
    if (foundationsHtml.includes(phrase)) {
      fail(`Built foundations/index.html contains superseded TCB phrase "${phrase}"`);
    }
  }

  const ualbfDirAvailable = fs.existsSync(ualbfDir);
  const factorizationRsPath =
    process.env.UALBF_FACTORIZATION_RS_PATH || path.join(ualbfDir, 'rust-engine', 'src', 'math', 'factorization.rs');
  const tcbMdPath = process.env.UALBF_TCB_MD_PATH || path.join(ualbfDir, 'TCB.md');

  if (ualbfDirAvailable || process.env.UALBF_FACTORIZATION_RS_PATH) {
    if (!fs.existsSync(factorizationRsPath)) {
      fail(`Missing factorization.rs at ${factorizationRsPath} for citation verification`);
    } else {
      const factorizationSrc = fs.readFileSync(factorizationRsPath, 'utf-8');
      for (const requiredSymbol of ['pub fn verified_is_prime(', 'pub fn generate_and_verify_pocklington(']) {
        if (!factorizationSrc.includes(requiredSymbol)) {
          fail(`Missing expected symbol "${requiredSymbol}" in ${factorizationRsPath}`);
        }
      }
    }
  }

  if (ualbfDirAvailable || process.env.UALBF_TCB_MD_PATH) {
    if (!fs.existsSync(tcbMdPath)) {
      fail(`Missing TCB.md at ${tcbMdPath} for citation verification`);
    } else {
      const tcbSrc = fs.readFileSync(tcbMdPath, 'utf-8');
      for (const requiredMarker of [
        '## 3. Formally Verified Primality, Compositeness, and Sidecar Resolution Witness Checking',
        'checkPrimalityCert_sound',
        'checkCompositenessWitness_sound',
      ]) {
        if (!tcbSrc.includes(requiredMarker)) {
          fail(`Missing expected TCB.md §3 marker "${requiredMarker}" in ${tcbMdPath}`);
        }
      }
    }
  }

  return { presetCount: raycastPresets.length };
}
