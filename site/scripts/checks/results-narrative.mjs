import path from 'node:path';
import { pathToFileURL } from 'node:url';

export const VALID_MODULE_ROLES = new Set([
  'root_aggregator',
  'top_level_module',
  'certificate_module',
  'shard',
  'assembly',
  'internal_submodule',
  'support_module',
]);

export const COVERAGE_REQUIRED_MODULE_ROLES = new Set(['top_level_module', 'certificate_module']);

/**
 * Return true iff `entry` is a manifest `proof_files` entry whose Lean-emitted
 * `module_role` requires narrative coverage (`top_level_module` in `Quasiperfect/`
 * or `certificate_module` in `QuasiperfectCerts/`).
 */
export function isCoverageRequiredProofFile(entry) {
  return Boolean(
    entry &&
      typeof entry === 'object' &&
      typeof entry.file === 'string' &&
      entry.file.trim() &&
      typeof entry.module_role === 'string' &&
      COVERAGE_REQUIRED_MODULE_ROLES.has(entry.module_role),
  );
}

/**
 * Load typed narrative groups, helper module allowlist, and bound resolver
 * directly from site/src/data/results/ using Node 22 native erasable TypeScript
 * support (zero external runtime dependencies).
 */
export async function loadResultsNarrativeData(siteDir) {
  const resultsDir = path.join(siteDir, 'src', 'data', 'results');
  const resolverUrl = pathToFileURL(path.join(resultsDir, 'boundsResolver.ts')).href;
  const resolverMod = await import(resolverUrl);
  const registryUrl = pathToFileURL(path.join(resultsDir, 'groupRegistry.ts')).href;
  const registryMod = await import(registryUrl);

  const registry = registryMod.RESULT_GROUP_REGISTRY;
  const helperAllowlist = registryMod.NARRATIVE_HELPER_MODULE_ALLOWLIST ?? {};
  if (!Array.isArray(registry) || registry.length === 0) {
    throw new Error('Expected non-empty RESULT_GROUP_REGISTRY export in groupRegistry.ts');
  }

  const groups = [];
  for (const reg of registry) {
    const modUrl = pathToFileURL(path.join(resultsDir, reg.file)).href;
    const mod = await import(modUrl);
    const group = mod[reg.exportName];
    if (!group) {
      throw new Error(`Expected export "${reg.exportName}" in ${reg.file}`);
    }
    if (group.kind !== reg.kind) {
      throw new Error(
        `Group "${reg.exportName}" in ${reg.file} has kind "${group.kind}" which disagrees with groupRegistry.ts kind "${reg.kind}"`,
      );
    }
    groups.push(group);
  }

  return {
    groups,
    groupRegistry: registry,
    helperAllowlist,
    interpolateBounds: resolverMod.interpolateBounds,
    resolveBoundValue: resolverMod.resolveBoundValue,
    validBoundSelectors: resolverMod.VALID_BOUND_SELECTORS,
  };
}

const SHARDED_CERT_SOUNDNESS_THEOREMS = new Set([
  'UALBF.Certificate.Soundness.checkCert_sound',
  'UALBF.Certificate.Soundness.checkShardedCert_sound',
]);

function findRawEnglishMathToken(mathTex) {
  const stripped = String(mathTex)
    .replace(/\\(?:text|mathrm|operatorname|mathbf|mathit)\{[^{}]*\}/g, ' ')
    .replace(/\\[a-zA-Z]+/g, ' ');
  const match = stripped.match(/\b(?:or|and|with|for|if|then|is)\b/i);
  return match ? match[0] : null;
}

const escapeHtmlText = (str) =>
  String(str).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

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
  helperAllowlist = {},
  fail,
}) {
  const theoremMap = new Map((proofManifest.theorems || []).map((t) => [t.name, t]));
  const seenGroupIds = new Set();
  const seenEntryIds = new Set();
  const citedFiles = new Set();

  let groupCount = 0;
  let entryCount = 0;
  let unconditionalTheoremRefs = 0;
  let conjecturalTheoremRefs = 0;

  if (!Array.isArray(groups) || groups.length === 0) {
    fail('Results narrative store must define at least one thematic group.');
    return {
      groupCount,
      entryCount,
      unconditionalTheoremRefs,
      conjecturalTheoremRefs,
      coveredModules: 0,
      allowlistedModules: 0,
      requiredModulesCount: 0,
      quasiperfectCoveredModules: 0,
      quasiperfectAllowlistedModules: 0,
      quasiperfectCertsCoveredModules: 0,
      quasiperfectCertsAllowlistedModules: 0,
    };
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
            const interpolatedMathTex = interpolateBounds(entry.mathTex, boundsManifest, 'tex');
            const rawToken = findRawEnglishMathToken(interpolatedMathTex);
            if (rawToken) {
              fail(
                `Results narrative entry "${entry.id}" mathTex contains raw English token "${rawToken}" outside \\text{...}: "${interpolatedMathTex}".`,
              );
            }
          } catch (err) {
            fail(`Results narrative entry "${entry.id}" field "mathTex" failed bound interpolation: ${err.message}`);
          }
        }
      }

      const citesShardedCertSoundness =
        entry.id === 'proof-tree-and-sharded-soundness' ||
        (Array.isArray(entry.theorems) && entry.theorems.some((t) => SHARDED_CERT_SOUNDNESS_THEOREMS.has(t)));
      if (citesShardedCertSoundness) {
        for (const field of ['title', 'whatItSays', 'proofIntuition', 'whyItMatters', 'mathTex']) {
          if (typeof entry[field] === 'string' && entry[field].includes('{{bound:highest_verified_log10}}')) {
            fail(
              `Results narrative entry "${entry.id}" field "${field}" must use {{bound:highest_sharded_cert_log10}} rather than {{bound:highest_verified_log10}} to avoid conflating analytical and sharded certificate bounds.`,
            );
          }
        }
        if (Array.isArray(entry.boundRefs)) {
          for (const ref of entry.boundRefs) {
            if (ref && ref.key === 'highest_verified_log10') {
              fail(
                `Results narrative entry "${entry.id}" boundRefs must use "highest_sharded_cert_log10" rather than "highest_verified_log10" to avoid conflating analytical and sharded certificate bounds.`,
              );
            }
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
        if (typeof thm.file === 'string' && thm.file.trim()) {
          citedFiles.add(thm.file);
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

  // Deterministic module-coverage gate driven strictly by Lean-emitted
  // `proof_files[].module_role` metadata across both `Quasiperfect/` and `QuasiperfectCerts/`.
  const proofFiles = proofManifest?.proof_files;
  const roleByFile = new Map();
  const requiredModules = new Map();

  if (!Array.isArray(proofFiles) || proofFiles.length === 0) {
    fail(
      'manifest.json is missing a non-empty "proof_files" array with Lean-emitted "module_role" metadata; cannot verify module coverage.',
    );
  } else {
    for (const pf of proofFiles) {
      if (!pf || typeof pf !== 'object' || typeof pf.file !== 'string' || !pf.file.trim()) {
        fail('manifest.json proof_files contains a malformed entry missing a non-empty "file" string.');
        continue;
      }
      if (typeof pf.module_role !== 'string' || !VALID_MODULE_ROLES.has(pf.module_role)) {
        fail(
          `manifest.json proof_files entry "${pf.file}" is missing a valid Lean-emitted "module_role" (got ${JSON.stringify(pf.module_role)}). Regenerate manifest.json via \`lake exe export-manifest\`.`,
        );
        continue;
      }
      roleByFile.set(pf.file, pf.module_role);
      if (COVERAGE_REQUIRED_MODULE_ROLES.has(pf.module_role)) {
        requiredModules.set(pf.file, pf.module_role);
      }
    }
  }

  for (const [modPath, rationale] of Object.entries(helperAllowlist || {})) {
    if (typeof rationale !== 'string' || !rationale.trim()) {
      fail(`NARRATIVE_HELPER_MODULE_ALLOWLIST entry "${modPath}" must include a non-empty rationale.`);
    }
    if (roleByFile.size > 0 && !requiredModules.has(modPath)) {
      const actualRole = roleByFile.get(modPath) ?? 'missing';
      fail(
        `Stale or invalid NARRATIVE_HELPER_MODULE_ALLOWLIST entry "${modPath}": not a coverage-required module in manifest.json proof_files (module_role="${actualRole}").`,
      );
    }
  }

  let coveredModules = 0;
  let allowlistedModules = 0;
  let quasiperfectCoveredModules = 0;
  let quasiperfectAllowlistedModules = 0;
  let quasiperfectCertsCoveredModules = 0;
  let quasiperfectCertsAllowlistedModules = 0;

  for (const filePath of Array.from(requiredModules.keys()).sort()) {
    const role = requiredModules.get(filePath);
    const isCertModule = role === 'certificate_module';
    if (citedFiles.has(filePath)) {
      coveredModules += 1;
      if (isCertModule) {
        quasiperfectCertsCoveredModules += 1;
      } else {
        quasiperfectCoveredModules += 1;
      }
      continue;
    }
    const rationale = helperAllowlist?.[filePath];
    if (typeof rationale === 'string' && rationale.trim()) {
      allowlistedModules += 1;
      if (isCertModule) {
        quasiperfectCertsAllowlistedModules += 1;
      } else {
        quasiperfectAllowlistedModules += 1;
      }
      continue;
    }
    fail(
      `Uncovered ${role} Lean module "${filePath}" has zero cited theorems in site/src/data/results/groups/ and is absent from NARRATIVE_HELPER_MODULE_ALLOWLIST in site/src/data/results/groupRegistry.ts. Add a manifest-bound narrative entry or document its helper rationale.`,
    );
  }

  return {
    groupCount,
    entryCount,
    unconditionalTheoremRefs,
    conjecturalTheoremRefs,
    coveredModules,
    allowlistedModules,
    requiredModulesCount: requiredModules.size,
    quasiperfectCoveredModules,
    quasiperfectAllowlistedModules,
    quasiperfectCertsCoveredModules,
    quasiperfectCertsAllowlistedModules,
  };
}

/**
 * Full site integrity check for /results/: validates the narrative store against
 * manifest.json and verifies the built dist/results/index.html output.
 */
export async function checkResultsNarrative({ siteDir, proofManifest, boundsManifest, resultsHtml, fail }) {
  const { groups, helperAllowlist, interpolateBounds, resolveBoundValue } = await loadResultsNarrativeData(siteDir);

  const stats = validateResultsNarrativeData({
    groups,
    proofManifest,
    boundsManifest,
    interpolateBounds,
    resolveBoundValue,
    helperAllowlist,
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
      for (const ref of entry.boundRefs ?? []) {
        const resolvedVal = resolveBoundValue(ref.key, boundsManifest, 'plain');
        if (!resultsHtml.includes(`${escapeHtmlText(ref.label)}:`)) {
          fail(`Bound chip label "${ref.label}" for entry "${entry.id}" missing from results/index.html.`);
        }
        if (!resultsHtml.includes(`<code>${escapeHtmlText(resolvedVal)}</code>`)) {
          fail(`Bound chip value "${resolvedVal}" for entry "${entry.id}" missing from results/index.html.`);
        }
      }
    }
  }

  const shardedLog10 = boundsManifest.verified_bounds?.highest_sharded_cert_log10;
  if (typeof shardedLog10 === 'number') {
    const shardedCardStart = resultsHtml.indexOf('id="proof-tree-and-sharded-soundness"');
    if (shardedCardStart >= 0) {
      const shardedCardEnd = resultsHtml.indexOf('</article>', shardedCardStart);
      const shardedCardHtml =
        shardedCardEnd > shardedCardStart ? resultsHtml.slice(shardedCardStart, shardedCardEnd) : '';
      if (!shardedCardHtml.includes(`10^${shardedLog10}`)) {
        fail(
          `Expected sharded certificate bound "10^${shardedLog10}" inside proof-tree-and-sharded-soundness card in results/index.html.`,
        );
      }
      const analyticalLog10 = boundsManifest.verified_bounds?.highest_analytical_log10;
      if (typeof analyticalLog10 === 'number' && analyticalLog10 !== shardedLog10) {
        if (shardedCardHtml.includes(`10^${analyticalLog10}`)) {
          fail(
            `Sharded certificate card proof-tree-and-sharded-soundness erroneously displays analytical bound "10^${analyticalLog10}" in results/index.html.`,
          );
        }
      }
    }
  }

  return stats;
}
