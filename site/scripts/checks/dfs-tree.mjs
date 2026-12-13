import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import ts from 'typescript';

export async function loadDfsModules(siteDir) {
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

    const bigintMathJs = transpile(path.join(siteDir, 'src', 'lib', 'bigintMath.ts'));
    const dfsTreeJs = transpile(path.join(siteDir, 'src', 'lib', 'dfsTree.ts')).replace(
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

function operatorMatches(cmp, op) {
  if (op === '<') return cmp < 0;
  if (op === '=') return cmp === 0;
  if (op === '>') return cmp > 0;
  return false;
}

export function verifyDfsTree({ bigintMath, dfsTree, proofManifest, boundsManifest, foundationsHtml, fail }) {
  const bipartitionThm = proofManifest.theorems.find((t) => t.name === 'UALBF.Engine.Bipartition.no_solution_no_qpn');
  const dfsNodes = dfsTree.buildDfsTreeNodes({
    prefixStopThreshold: boundsManifest.search_bounds.prefix_stop_threshold.value,
    eulerCeilingNum: boundsManifest.euler_ceiling.num,
    eulerCeilingDen: boundsManifest.euler_ceiling.den,
    eulerCeilingDiv3Num: boundsManifest.euler_ceiling.div_3.num,
    eulerCeilingDiv3Den: boundsManifest.euler_ceiling.div_3.den,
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
  const eulerCeilingDiv3 = bigintMath.makeRational(
    BigInt(boundsManifest.euler_ceiling.div_3.num),
    BigInt(boundsManifest.euler_ceiling.div_3.den),
  );

  const concreteNodes = dfsNodes.filter((n) => n.kind === 'concrete');
  const schematicNodes = dfsNodes.filter((n) => n.kind === 'schematic');

  if (concreteNodes.length === 0) {
    fail('No concrete DFS nodes found in site/src/lib/dfsTree.ts');
  }
  if (schematicNodes.length === 0) {
    fail('No schematic DFS nodes found in site/src/lib/dfsTree.ts');
  }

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
        fail(
          `Concrete DFS node "${node.id}" fails Phase 1 mod-8 sieve at ${prime}^${exp}: invalid factor(s) ${detail}`,
        );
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
      let threshold;
      if (expectation.target === 'overflow') {
        threshold = overflowThreshold;
      } else if (expectation.target === 'euler_coprime_3') {
        threshold = eulerCeiling;
      } else if (expectation.target === 'euler_div_3') {
        threshold = eulerCeilingDiv3;
      } else {
        fail(`Concrete DFS node "${node.id}" declared unknown threshold target "${expectation.target}"`);
        continue;
      }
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

  const expectedEulerTargets = {
    root: 'euler_div_3',
    branch_3_4: 'euler_div_3',
    overflow_kill: 'euler_div_3',
    branch_coprime_15: 'euler_coprime_3',
  };
  for (const [nodeId, expectedTarget] of Object.entries(expectedEulerTargets)) {
    const node = concreteNodes.find((n) => n.id === nodeId);
    if (!node) {
      fail(`Required concrete DFS node "${nodeId}" is missing`);
    } else if (node.eulerTarget !== expectedTarget) {
      fail(`Concrete DFS node "${nodeId}" must declare eulerTarget "${expectedTarget}", got "${node.eulerTarget}"`);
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
    if (node.id === 'unverified_cdg') {
      fail('Schematic DFS node must not use stale id "unverified_cdg"');
    }
    const combinedText = `${node.title} ${node.omegaRule} ${node.rule} ${node.explanation}`;
    if (
      /CDG\s*\/\s*Rule B Prune/i.test(combinedText) ||
      /CDG forced-cascade treats primes/i.test(combinedText) ||
      /engine forced-cascade/i.test(combinedText)
    ) {
      fail(`Schematic DFS node "${node.id}" still claims CDG forced-cascade pruning is active`);
    }
  }

  if (!foundationsHtml.includes('Schematic / Illustrative')) {
    fail('Built foundations/index.html is missing "Schematic / Illustrative" label for schematic DFS nodes');
  }
  for (const forbidden of ['725209561/300125025', '19/10 (', '199/100 (', 'CDG / Rule B Prune']) {
    if (foundationsHtml.includes(forbidden)) {
      fail(`Built foundations/index.html still contains forbidden legacy DFS token "${forbidden}"`);
    }
  }

  return { concreteCount: concreteNodes.length, schematicCount: schematicNodes.length };
}
