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
 * and verify factorization.rs / TCB.md line citations against repository sources when available.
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

  for (const staleCitation of ['factorization.rs:L851', 'factorization.rs:L709', 'TCB.md:L31-L32']) {
    if (raycastIslandSrc.includes(staleCitation)) {
      fail(`RaycastPocklingtonIsland.tsx still contains stale citation "${staleCitation}"`);
    }
    if (foundationsHtml.includes(staleCitation)) {
      fail(`Built foundations/index.html still contains stale citation "${staleCitation}"`);
    }
  }

  const factorizationCitations = [...raycastIslandSrc.matchAll(/factorization\.rs:L(\d+)/g)];
  if (factorizationCitations.length === 0) {
    fail('RaycastPocklingtonIsland.tsx has no factorization.rs line citations to verify');
  }
  const tcbCitations = [...raycastIslandSrc.matchAll(/TCB\.md:L(\d+)(?:-L(\d+))?/g)];
  if (tcbCitations.length === 0) {
    fail('RaycastPocklingtonIsland.tsx has no TCB.md line citations to verify');
  }

  const ualbfDirAvailable = fs.existsSync(ualbfDir);
  const factorizationRsPath =
    process.env.UALBF_FACTORIZATION_RS_PATH || path.join(ualbfDir, 'rust-engine', 'src', 'math', 'factorization.rs');
  const tcbMdPath = process.env.UALBF_TCB_MD_PATH || path.join(ualbfDir, 'TCB.md');

  if (ualbfDirAvailable || process.env.UALBF_FACTORIZATION_RS_PATH) {
    if (!fs.existsSync(factorizationRsPath)) {
      fail(`Missing factorization.rs at ${factorizationRsPath} for citation verification`);
    } else {
      const factorizationLines = fs.readFileSync(factorizationRsPath, 'utf-8').split(/\r?\n/);
      const raycastLines = raycastIslandSrc.split(/\r?\n/);
      for (const match of factorizationCitations) {
        const citedLine = Number(match[1]);
        const actualLine = factorizationLines[citedLine - 1] ?? '';
        const srcLineIndex = raycastIslandSrc.slice(0, match.index).split(/\r?\n/).length - 1;
        const currentLine = raycastLines[srcLineIndex] ?? '';
        const contextWindow = raycastLines.slice(Math.max(0, srcLineIndex - 3), srcLineIndex + 1).join('\n');
        const scope =
          currentLine.includes('verified_is_prime') || currentLine.includes('generate_and_verify_pocklington')
            ? currentLine
            : contextWindow;

        const expectsVerifiedIsPrime =
          scope.includes('verified_is_prime') && !scope.includes('generate_and_verify_pocklington');
        const expectsPocklington = scope.includes('generate_and_verify_pocklington') || scope.includes('Pocklington');

        if (expectsVerifiedIsPrime) {
          if (!actualLine.includes('pub fn verified_is_prime(')) {
            fail(
              `Stale citation factorization.rs:L${citedLine}: expected "pub fn verified_is_prime(" at line ${citedLine}, found "${actualLine.trim()}"`,
            );
          }
        } else if (expectsPocklington) {
          if (!actualLine.includes('pub fn generate_and_verify_pocklington(')) {
            fail(
              `Stale citation factorization.rs:L${citedLine}: expected "pub fn generate_and_verify_pocklington(" at line ${citedLine}, found "${actualLine.trim()}"`,
            );
          }
        } else if (
          !actualLine.includes('pub fn verified_is_prime(') &&
          !actualLine.includes('pub fn generate_and_verify_pocklington(')
        ) {
          fail(
            `Stale citation factorization.rs:L${citedLine}: line ${citedLine} does not define a cited primality function ("${actualLine.trim()}")`,
          );
        }
      }
    }
  }

  if (ualbfDirAvailable || process.env.UALBF_TCB_MD_PATH) {
    if (!fs.existsSync(tcbMdPath)) {
      fail(`Missing TCB.md at ${tcbMdPath} for citation verification`);
    } else {
      const tcbLines = fs.readFileSync(tcbMdPath, 'utf-8').split(/\r?\n/);
      for (const match of tcbCitations) {
        const startLine = Number(match[1]);
        const endLine = match[2] ? Number(match[2]) : startLine;
        const excerpt = tcbLines.slice(startLine - 1, endLine).join('\n');
        if (!excerpt.includes('Inputs Below 2^64') || !excerpt.includes('12-base screening assumption')) {
          fail(
            `Stale citation ${match[0]}: lines ${startLine}-${endLine} of TCB.md do not cover the Inputs Below 2^64 / 12-base screening assumption boundary`,
          );
        }
      }
    }
  }

  return { presetCount: raycastPresets.length };
}
