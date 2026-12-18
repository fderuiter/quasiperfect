import path from 'node:path';
import { pathToFileURL } from 'node:url';

const GROUP_EXPORTS = [
  ['groups/structuralReductions.ts', 'structuralReductionsGroup'],
  ['groups/analyticalLowerBounds.ts', 'analyticalLowerBoundsGroup'],
  ['groups/primeFactorSmoothnessBounds.ts', 'primeFactorSmoothnessBoundsGroup'],
  ['groups/multiplicityDivisorBounds.ts', 'multiplicityDivisorBoundsGroup'],
  ['groups/effectiveOmegaUpperBounds.ts', 'effectiveOmegaUpperBoundsGroup'],
  ['groups/pureKernelCertificates.ts', 'pureKernelCertificatesGroup'],
  ['groups/conjecturalResults.ts', 'conjecturalResultsGroup'],
];

/**
 * Load typed narrative groups and bound resolver directly from site/src/data/results/
 * using Node 22 native erasable TypeScript support (zero external runtime dependencies).
 */
export async function loadResultsNarrativeData(siteDir) {
  const resultsDir = path.join(siteDir, 'src', 'data', 'results');
  const resolverUrl = pathToFileURL(path.join(resultsDir, 'boundsResolver.ts')).href;
  const resolverMod = await import(resolverUrl);

  const groups = [];
  for (const [relFile, exportName] of GROUP_EXPORTS) {
    const modUrl = pathToFileURL(path.join(resultsDir, relFile)).href;
    const mod = await import(modUrl);
    const group = mod[exportName];
    if (!group) {
      throw new Error(`Expected export "${exportName}" in ${relFile}`);
    }
    groups.push(group);
  }

  return {
    groups,
    interpolateBounds: resolverMod.interpolateBounds,
    resolveBoundValue: resolverMod.resolveBoundValue,
    validBoundSelectors: resolverMod.VALID_BOUND_SELECTORS,
  };
}

/**
 * Validate narrative schema, manifest bound interpolation, theorem existence,
 * pure-kernel axiom cleanliness for unconditional entries, and conjectural isolation.
 */
export function validateResultsNarrativeData({
  groups,
  proofManifest,
  boundsManifest,
  interpolateBounds,
  resolveBoundValue,
  fail,
}) {
  const theoremMap = new Map((proofManifest.theorems || []).map((t) => [t.name, t]));
  const seenGroupIds = new Set();
  const seenEntryIds = new Set();

  let groupCount = 0;
  let entryCount = 0;
  let unconditionalTheoremRefs = 0;
  let conjecturalTheoremRefs = 0;

  if (!Array.isArray(groups) || groups.length === 0) {
    fail('Results narrative store must define at least one thematic group.');
    return { groupCount, entryCount, unconditionalTheoremRefs, conjecturalTheoremRefs };
  }

  for (const group of groups) {
    groupCount += 1;
    if (!group || typeof group !== 'object') {
      fail('Results narrative group must be an object.');
      continue;
    }
    if (typeof group.id !== 'string' || !group.id.trim()) {
      fail('Results narrative group is missing a non-empty string "id".');
      continue;
    }
    if (seenGroupIds.has(group.id)) {
      fail(`Duplicate results narrative group id: "${group.id}".`);
    }
    seenGroupIds.add(group.id);

    if (group.kind !== 'unconditional' && group.kind !== 'conjectural') {
      fail(`Results narrative group "${group.id}" has invalid kind "${String(group.kind)}".`);
    }
    for (const field of ['title', 'subtitle', 'summary']) {
      if (typeof group[field] !== 'string' || !group[field].trim()) {
        fail(`Results narrative group "${group.id}" is missing non-empty "${field}".`);
      } else {
        try {
          interpolateBounds(group[field], boundsManifest, 'plain');
        } catch (err) {
          fail(`Results narrative group "${group.id}" field "${field}" failed bound interpolation: ${err.message}`);
        }
      }
    }

    if (!Array.isArray(group.entries) || group.entries.length === 0) {
      fail(`Results narrative group "${group.id}" must contain at least one entry.`);
      continue;
    }

    for (const entry of group.entries) {
      entryCount += 1;
      if (!entry || typeof entry !== 'object') {
        fail(`Results narrative group "${group.id}" contains a non-object entry.`);
        continue;
      }
      if (typeof entry.id !== 'string' || !entry.id.trim()) {
        fail(`Results narrative group "${group.id}" has an entry missing a non-empty "id".`);
        continue;
      }
      if (seenEntryIds.has(entry.id)) {
        fail(`Duplicate results narrative entry id: "${entry.id}".`);
      }
      seenEntryIds.add(entry.id);

      if (entry.kind !== group.kind) {
        fail(
          `Results narrative entry "${entry.id}" has kind "${String(entry.kind)}" which does not match group "${group.id}" kind "${group.kind}".`,
        );
      }

      for (const field of ['title', 'whatItSays', 'proofIntuition', 'whyItMatters']) {
        if (typeof entry[field] !== 'string' || !entry[field].trim()) {
          fail(`Results narrative entry "${entry.id}" is missing required non-empty "${field}".`);
        } else {
          try {
            interpolateBounds(entry[field], boundsManifest, 'plain');
          } catch (err) {
            fail(`Results narrative entry "${entry.id}" field "${field}" failed bound interpolation: ${err.message}`);
          }
        }
      }

      if (entry.mathTex !== undefined) {
        if (typeof entry.mathTex !== 'string' || !entry.mathTex.trim()) {
          fail(`Results narrative entry "${entry.id}" has an empty "mathTex" field.`);
        } else {
          try {
            interpolateBounds(entry.mathTex, boundsManifest, 'tex');
          } catch (err) {
            fail(`Results narrative entry "${entry.id}" field "mathTex" failed bound interpolation: ${err.message}`);
          }
        }
      }

      if (entry.boundRefs !== undefined) {
        if (!Array.isArray(entry.boundRefs)) {
          fail(`Results narrative entry "${entry.id}" field "boundRefs" must be an array.`);
        } else {
          for (const ref of entry.boundRefs) {
            if (!ref || typeof ref.key !== 'string' || typeof ref.label !== 'string' || !ref.label.trim()) {
              fail(`Results narrative entry "${entry.id}" has malformed boundRef.`);
              continue;
            }
            try {
              resolveBoundValue(ref.key, boundsManifest, 'plain');
            } catch (err) {
              fail(`Results narrative entry "${entry.id}" boundRef "${ref.key}" failed: ${err.message}`);
            }
          }
        }
      }

      if (!Array.isArray(entry.theorems) || entry.theorems.length === 0) {
        fail(`Results narrative entry "${entry.id}" must specify at least one Lean 4 theorem ID.`);
        continue;
      }

      for (const thmName of entry.theorems) {
        if (typeof thmName !== 'string' || !thmName.trim()) {
          fail(`Results narrative entry "${entry.id}" contains an empty theorem ID.`);
          continue;
        }
        const thm = theoremMap.get(thmName);
        if (!thm) {
          fail(
            `Results narrative entry "${entry.id}" references missing theorem "${thmName}" not found in manifest.json.`,
          );
          continue;
        }

        if (group.kind === 'unconditional') {
          unconditionalTheoremRefs += 1;
          if (thm.status !== 'proven') {
            fail(
              `Unconditional narrative entry "${entry.id}" cites non-proven theorem "${thmName}" (status="${thm.status}"). Conjectural theorems must be isolated.`,
            );
          }
          if (thm.pure_kernel !== true) {
            fail(
              `Unconditional narrative entry "${entry.id}" cites theorem "${thmName}" with pure_kernel=${String(thm.pure_kernel)} (expected true).`,
            );
          }
          if (thm.uses_sorry === true) {
            fail(`Unconditional narrative entry "${entry.id}" cites theorem "${thmName}" with uses_sorry=true.`);
          }
          if (thm.uses_of_reduce_bool === true) {
            fail(
              `Unconditional narrative entry "${entry.id}" cites theorem "${thmName}" with uses_of_reduce_bool=true (native_decide forbidden).`,
            );
          }
          if (!Array.isArray(thm.custom_axioms) || thm.custom_axioms.length > 0) {
            fail(
              `Unconditional narrative entry "${entry.id}" cites theorem "${thmName}" with non-empty custom_axioms=${JSON.stringify(thm.custom_axioms)}.`,
            );
          }
        } else {
          conjecturalTheoremRefs += 1;
          if (thm.status !== 'conjectural') {
            fail(
              `Conjectural narrative entry "${entry.id}" cites theorem "${thmName}" with status="${thm.status}" (expected "conjectural").`,
            );
          }
        }
      }
    }
  }

  return { groupCount, entryCount, unconditionalTheoremRefs, conjecturalTheoremRefs };
}

/**
 * Full site integrity check for /results/: validates the narrative store against
 * manifest.json and verifies the built dist/results/index.html output.
 */
export async function checkResultsNarrative({ siteDir, proofManifest, boundsManifest, resultsHtml, fail }) {
  const { groups, interpolateBounds, resolveBoundValue } = await loadResultsNarrativeData(siteDir);

  const stats = validateResultsNarrativeData({
    groups,
    proofManifest,
    boundsManifest,
    interpolateBounds,
    resolveBoundValue,
    fail,
  });

  if (/<script\b/i.test(resultsHtml)) {
    fail('Results narrative page results/index.html must ship zero client JavaScript (<script> tag detected).');
  }
  if (!resultsHtml.includes('class="katex"')) {
    fail('Pre-rendered KaTeX markup not found in results/index.html.');
  }
  if (!resultsHtml.includes('id="conjectural-results-boundary"')) {
    fail('Isolated conjectural boundary id="conjectural-results-boundary" missing from results/index.html.');
  }
  if (!resultsHtml.includes('pure_kernel')) {
    fail('Expected pure_kernel verification badge missing from results/index.html.');
  }

  for (const group of groups) {
    if (!resultsHtml.includes(`id="${group.id}"`)) {
      fail(`Results group section id="${group.id}" missing from results/index.html.`);
    }
    for (const entry of group.entries) {
      if (!resultsHtml.includes(`id="${entry.id}"`)) {
        fail(`Results entry article id="${entry.id}" missing from results/index.html.`);
      }
      for (const thmName of entry.theorems) {
        if (!resultsHtml.includes(`data-theorem-id="${thmName}"`)) {
          fail(`Proof card for theorem "${thmName}" missing from results/index.html.`);
        }
      }
    }
  }

  return stats;
}
