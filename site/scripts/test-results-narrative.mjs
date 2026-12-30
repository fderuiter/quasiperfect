#!/usr/bin/env node
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  COVERAGE_REQUIRED_MODULE_ROLES,
  isCoverageRequiredProofFile,
  loadResultsNarrativeData,
  VALID_MODULE_ROLES,
  validateResultsNarrativeData,
} from './checks/results-narrative.mjs';
import { renderResultsNarrativeLatex } from './export-results-latex.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');

const {
  groups: liveGroups,
  groupRegistry,
  helperAllowlist,
  interpolateBounds,
  resolveBoundValue,
} = await loadResultsNarrativeData(SITE_DIR);

const baseBounds = {
  omega_bounds: {
    hagis1982: { proof_bound: 7 },
    not_div_15: { proof_bound: 8 },
    div_5_coprime_3: { proof_bound: 10 },
    prasad_sunitha: { proof_bound: 16 },
  },
  coprime_partition_omega_bounds: {
    coprime_21: { value: 12 },
    coprime_105: { value: 27 },
    coprime_1155: { value: 42 },
    coprime_15015: { value: 62 },
  },
  euler_ceiling: {
    num: 20067,
    den: 10000,
    div_3: { num: 20092, den: 10000 },
  },
  touchard_mod_24: { modulus: 24, residues: [3, 19] },
  crt_obstruction: { moduli: [3, 5, 7, 11], modulus_product: 1155 },
  analytical_lower_bounds: {
    unconditional: { log10_floor: 35 },
    div_3: { log10_floor: 35 },
    coprime_3: { log10_floor: 40 },
    coprime_15: { log10_floor: 50 },
    coprime_21: { log10_floor: 32 },
    coprime_105: { log10_floor: 92 },
    coprime_1155: { log10_floor: 161 },
    coprime_15015: { log10_floor: 261 },
  },
  omega_upper_bounds: {
    k7_decimal_digits: 4933,
    k8_decimal_digits: 19729,
  },
  prime_factor_bounds: {
    largest_prime_factor_n: { value: 101 },
    second_largest_prime_factor_n: { value: 67 },
    largest_two_prime_factors_product: { value: 6499 },
    third_largest_prime_factor_n: { value: 31 },
    largest_three_prime_factors_product: { value: 188471 },
    fourth_largest_prime_factor_n: { value: 23 },
    largest_four_prime_factors_product: { value: 4334833 },
    omega_eq_7_second_prime_upper: { value: 13 },
    omega_eq_7_third_prime_upper: { value: 67 },
    largest_prime_factor_sigma: { value: 281 },
  },
  multiplicity_bounds: {
    big_omega_n: {
      value: 20,
      branches: {
        div_15: { value: 20 },
        div_3_not_div_5: { value: 22 },
        div_5_coprime_3: { value: 22 },
        coprime_15: { value: 32 },
      },
    },
    big_omega_two_n_plus_one: {
      value: 7,
      branches: {
        not_div_15: { value: 8 },
        coprime_3: { value: 9 },
        coprime_15: { value: 16 },
      },
    },
  },
  divisor_count_bounds: {
    tau_n: {
      value: 19845,
      branches: {
        div_15: { value: 19845 },
        div_3_not_div_5: { value: 30375 },
        div_5_coprime_3: { value: 137781 },
        coprime_15: { value: 342566866811 },
        coprime_21: { value: 1240029 },
        coprime_105: { value: 7625597484987 },
        coprime_1155: { value_exact: '109418989131512359209' },
        coprime_15015: { value_exact: '381520424476945831628649898809' },
      },
    },
  },
  verified_bounds: {
    highest_verified_log10: 35,
    highest_sharded_cert_log10: 10,
    highest_analytical_log10: 35,
  },
  conjectural_bounds: { conjecture_name: 'ABC Conjecture' },
};

function makeGroup(theorems, overrides = {}) {
  return [
    {
      id: 'fixture-group',
      title: 'Fixture Group',
      subtitle: 'Fixture subtitle',
      summary: 'Fixture summary',
      kind: 'unconditional',
      entries: [
        {
          id: 'fixture-entry',
          title: 'Fixture Entry ({{bound:omega_hagis1982}})',
          whatItSays: 'States bound {{bound:omega_hagis1982}}.',
          proofIntuition: 'Intuition.',
          whyItMatters: 'Significance.',
          theorems,
          kind: 'unconditional',
          ...overrides,
        },
      ],
    },
  ];
}

function inferFixtureModuleRole(filePath) {
  if (filePath.startsWith('Quasiperfect/')) {
    return filePath.split('/').length === 2 ? 'top_level_module' : 'internal_submodule';
  }
  if (filePath.startsWith('QuasiperfectCerts/')) {
    if (filePath.endsWith('Assembly.lean')) return 'assembly';
    if (/(?:Shard[A-Za-z0-9]+|Cert\d+)\.lean$/.test(filePath)) return 'shard';
    return filePath.split('/').length === 2 ? 'certificate_module' : 'internal_submodule';
  }
  return 'support_module';
}

function makeProofFile(file, moduleRole = inferFixtureModuleRole(file)) {
  return { file, checksum: 'b'.repeat(64), module_role: moduleRole };
}

function runCheck(groups, theorems, { proofFiles, allowlist = {} } = {}) {
  const effectiveProofFiles =
    proofFiles !== undefined
      ? proofFiles
      : Array.from(new Set(theorems.map((t) => t.file))).map((file) => makeProofFile(file));
  const errors = [];
  const stats = validateResultsNarrativeData({
    groups,
    proofManifest: { theorems, proof_files: effectiveProofFiles },
    boundsManifest: baseBounds,
    interpolateBounds,
    resolveBoundValue,
    helperAllowlist: allowlist,
    fail: (msg) => errors.push(msg),
  });
  return { errors, stats };
}

function runCheckErrors(groups, theorems, opts = {}) {
  return runCheck(groups, theorems, opts).errors;
}

const cleanTheorem = {
  name: 'UALBF.QPN.Fixture.clean_thm',
  module: 'Quasiperfect.Fixture',
  target: 'Quasiperfect',
  file: 'Quasiperfect/Fixture.lean',
  status: 'proven',
  checksum: 'a'.repeat(64),
  pure_kernel: true,
  axioms: ['propext', 'Classical.choice', 'Quot.sound'],
  uses_sorry: false,
  uses_of_reduce_bool: false,
  custom_axioms: [],
};

// 1. Clean unconditional fixture passes
assert.deepEqual(runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem]), []);

// 2. Broken theorem ID fails with clear error
{
  const errs = runCheckErrors(makeGroup(['UALBF.QPN.Fixture.does_not_exist']), [cleanTheorem], {
    allowlist: { 'Quasiperfect/Fixture.lean': 'Fixture module not cited in broken-ID test.' },
  });
  assert.equal(errs.length, 1);
  assert.match(errs[0], /missing theorem "UALBF\.QPN\.Fixture\.does_not_exist"/);
}

// 3. uses_of_reduce_bool: true fails with clear error
{
  const reduceBoolThm = { ...cleanTheorem, uses_of_reduce_bool: true };
  const errs = runCheckErrors(makeGroup([reduceBoolThm.name]), [reduceBoolThm]);
  assert.ok(
    errs.some((e) => /uses_of_reduce_bool=true/.test(e)),
    `Expected uses_of_reduce_bool error, got: ${errs}`,
  );
}

// 4. uses_sorry: true fails with clear error
{
  const sorryThm = { ...cleanTheorem, uses_sorry: true, pure_kernel: false };
  const errs = runCheckErrors(makeGroup([sorryThm.name]), [sorryThm]);
  assert.ok(
    errs.some((e) => /uses_sorry=true/.test(e)),
    `Expected uses_sorry error, got: ${errs}`,
  );
  assert.ok(
    errs.some((e) => /pure_kernel=false/.test(e)),
    `Expected pure_kernel error, got: ${errs}`,
  );
}

// 5. Non-empty custom_axioms fails with clear error
{
  const customAxThm = { ...cleanTheorem, custom_axioms: ['MyCustomAxiom'] };
  const errs = runCheckErrors(makeGroup([customAxThm.name]), [customAxThm]);
  assert.ok(
    errs.some((e) => /custom_axioms/.test(e)),
    `Expected custom_axioms error, got: ${errs}`,
  );
}

// 6. Conjectural theorem inside unconditional group fails with clear error
{
  const conjThm = { ...cleanTheorem, status: 'conjectural', hypothesis_dependency: 'ABCConjectureStatement' };
  const errs = runCheckErrors(makeGroup([conjThm.name]), [conjThm]);
  assert.ok(
    errs.some((e) => /non-proven theorem/.test(e)),
    `Expected non-proven error, got: ${errs}`,
  );
}

// 7. Unknown bound selector fails with clear error
{
  const errs = runCheckErrors(makeGroup([cleanTheorem.name], { whatItSays: 'Uses {{bound:nonexistent_bound}}.' }), [
    cleanTheorem,
  ]);
  assert.ok(
    errs.some((e) => /nonexistent_bound/.test(e)),
    `Expected unknown bound error, got: ${errs}`,
  );
}

// 8. Touchard residues resolve to valid TeX math mode in 'tex' format and plain English in 'plain' format
assert.equal(resolveBoundValue('touchard_residues', baseBounds, 'plain'), '3 or 19');
assert.equal(resolveBoundValue('touchard_residues', baseBounds, 'tex'), '3 \\text{ or } 19');
assert.equal(resolveBoundValue('highest_sharded_cert_log10', baseBounds, 'plain'), '10');

// 9. Certificate-vs-analytical bound conflation in sharded soundness entry fails
{
  const certThm = { ...cleanTheorem, name: 'UALBF.Certificate.Soundness.checkShardedCert_sound' };
  const errs = runCheckErrors(
    makeGroup([certThm.name], {
      id: 'proof-tree-and-sharded-soundness',
      whatItSays: 'Bound is 10^{{bound:highest_verified_log10}}.',
      boundRefs: [{ key: 'highest_verified_log10', label: 'Wrong bound' }],
    }),
    [certThm],
  );
  assert.ok(
    errs.some((e) => /highest_sharded_cert_log10/.test(e) && /whatItSays/.test(e)),
    `Expected whatItSays certificate bound separation error, got: ${errs}`,
  );
  assert.ok(
    errs.some((e) => /highest_sharded_cert_log10/.test(e) && /boundRefs/.test(e)),
    `Expected boundRefs certificate bound separation error, got: ${errs}`,
  );
}

// 10. Raw English token in mathTex outside \text{...} fails
{
  const errs = runCheckErrors(
    makeGroup([cleanTheorem.name], {
      mathTex: String.raw`\sigma(N) \equiv 3 or 19 \pmod{24}`,
    }),
    [cleanTheorem],
  );
  assert.ok(
    errs.some((e) => /raw English token "or"/.test(e)),
    `Expected raw English mathTex token error, got: ${errs}`,
  );
}

// 11. Uncovered Quasiperfect/ top_level_module AND QuasiperfectCerts/ certificate_module both fail coverage gate
{
  const uncoveredQpThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.Uncovered.secret_thm',
    module: 'Quasiperfect.Uncovered',
    file: 'Quasiperfect/Uncovered.lean',
  };
  const uncoveredCertThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.FarkasFrontierCert.farkas_coprime15_omega_ge_15',
    module: 'QuasiperfectCerts.FarkasFrontierCert',
    target: 'QuasiperfectCerts',
    file: 'QuasiperfectCerts/FarkasFrontierCert.lean',
  };
  const errs = runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem, uncoveredQpThm, uncoveredCertThm]);
  assert.ok(
    errs.some((e) => /Uncovered top_level_module Lean module "Quasiperfect\/Uncovered\.lean"/.test(e)),
    `Expected uncovered Quasiperfect module error, got: ${errs}`,
  );
  assert.ok(
    errs.some((e) => /Uncovered certificate_module Lean module "QuasiperfectCerts\/FarkasFrontierCert\.lean"/.test(e)),
    `Expected uncovered QuasiperfectCerts module error, got: ${errs}`,
  );
}

// 12. Non-vacuous positive & negative tests for Lean-emitted module_role across Quasiperfect/ and QuasiperfectCerts/
{
  assert.equal(VALID_MODULE_ROLES.has('top_level_module'), true);
  assert.equal(VALID_MODULE_ROLES.has('certificate_module'), true);
  assert.equal(COVERAGE_REQUIRED_MODULE_ROLES.has('top_level_module'), true);
  assert.equal(COVERAGE_REQUIRED_MODULE_ROLES.has('certificate_module'), true);
  assert.equal(COVERAGE_REQUIRED_MODULE_ROLES.has('shard'), false);
  assert.equal(COVERAGE_REQUIRED_MODULE_ROLES.has('assembly'), false);

  assert.equal(isCoverageRequiredProofFile(makeProofFile('Quasiperfect/Spoofs.lean', 'top_level_module')), true);
  assert.equal(
    isCoverageRequiredProofFile(makeProofFile('QuasiperfectCerts/Bound10Cert.lean', 'certificate_module')),
    true,
  );
  assert.equal(
    isCoverageRequiredProofFile(makeProofFile('QuasiperfectCerts/Coprime3Omega10CertShard0.lean', 'shard')),
    false,
  );
  assert.equal(
    isCoverageRequiredProofFile(makeProofFile('QuasiperfectCerts/EllipticTailCertShard19125TwoPrimeA.lean', 'shard')),
    false,
  );
  assert.equal(isCoverageRequiredProofFile(makeProofFile('QuasiperfectCerts/HagisCohenCert1.lean', 'shard')), false);
  assert.equal(
    isCoverageRequiredProofFile(makeProofFile('QuasiperfectCerts/Div3Omega8CertAssembly.lean', 'assembly')),
    false,
  );
  assert.equal(
    isCoverageRequiredProofFile(makeProofFile('Quasiperfect/Kernel/Leaf.lean', 'internal_submodule')),
    false,
  );

  const certHeadlineThm = {
    ...cleanTheorem,
    name: 'UALBF.Certificate.Bound10Cert.no_qpn_le_10_10',
    module: 'QuasiperfectCerts.Bound10Cert',
    target: 'QuasiperfectCerts',
    file: 'QuasiperfectCerts/Bound10Cert.lean',
  };
  const { errors, stats } = runCheck(
    makeGroup([cleanTheorem.name, certHeadlineThm.name]),
    [cleanTheorem, certHeadlineThm],
    {
      proofFiles: [
        makeProofFile('Quasiperfect.lean', 'root_aggregator'),
        makeProofFile('QuasiperfectCerts.lean', 'root_aggregator'),
        makeProofFile('Quasiperfect/Fixture.lean', 'top_level_module'),
        makeProofFile('Quasiperfect/Helper.lean', 'top_level_module'),
        makeProofFile('Quasiperfect/Kernel/Leaf.lean', 'internal_submodule'),
        makeProofFile('QuasiperfectCerts/Bound10Cert.lean', 'certificate_module'),
        makeProofFile('QuasiperfectCerts/Coprime3Omega8Cert.lean', 'certificate_module'),
        makeProofFile('QuasiperfectCerts/Coprime3Omega10CertShard0.lean', 'shard'),
        makeProofFile('QuasiperfectCerts/EllipticTailCertShard19125TwoPrimeA.lean', 'shard'),
        makeProofFile('QuasiperfectCerts/HagisCohenCert1.lean', 'shard'),
        makeProofFile('QuasiperfectCerts/Div3Omega8CertAssembly.lean', 'assembly'),
        makeProofFile('NumberTheory/Arithmetic.lean', 'support_module'),
      ],
      allowlist: {
        'Quasiperfect/Helper.lean': 'Internal helper module for fixture.',
        'QuasiperfectCerts/Coprime3Omega8Cert.lean': 'Superseded stepping stone in fixture.',
      },
    },
  );
  assert.deepEqual(errors, []);
  assert.equal(stats.coveredModules, 2);
  assert.equal(stats.allowlistedModules, 2);
  assert.equal(stats.quasiperfectCoveredModules, 1);
  assert.equal(stats.quasiperfectAllowlistedModules, 1);
  assert.equal(stats.quasiperfectCertsCoveredModules, 1);
  assert.equal(stats.quasiperfectCertsAllowlistedModules, 1);

  // Stale allowlist keys (nonexistent file, shard, assembly) fail closed
  const staleErrs = runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem], {
    proofFiles: [
      makeProofFile('Quasiperfect/Fixture.lean', 'top_level_module'),
      makeProofFile('QuasiperfectCerts/EllipticTailCertShard19125TwoPrimeA.lean', 'shard'),
      makeProofFile('QuasiperfectCerts/Div3Omega8CertAssembly.lean', 'assembly'),
    ],
    allowlist: {
      'QuasiperfectCerts/DeletedCert.lean': 'Stale allowlist key no longer on disk.',
      'QuasiperfectCerts/EllipticTailCertShard19125TwoPrimeA.lean': 'Shards must not be allowlisted.',
      'QuasiperfectCerts/Div3Omega8CertAssembly.lean': 'Assemblies must not be allowlisted.',
    },
  });
  assert.ok(
    staleErrs.some((e) =>
      /Stale or invalid NARRATIVE_HELPER_MODULE_ALLOWLIST entry "QuasiperfectCerts\/DeletedCert\.lean"/.test(e),
    ),
    `Expected stale DeletedCert allowlist error, got: ${staleErrs}`,
  );
  assert.ok(
    staleErrs.some((e) => /EllipticTailCertShard19125TwoPrimeA\.lean/.test(e) && /module_role="shard"/.test(e)),
    `Expected shard allowlist rejection, got: ${staleErrs}`,
  );
  assert.ok(
    staleErrs.some((e) => /Div3Omega8CertAssembly\.lean/.test(e) && /module_role="assembly"/.test(e)),
    `Expected assembly allowlist rejection, got: ${staleErrs}`,
  );

  // Missing proof_files array or missing/invalid module_role metadata fails closed
  const missingArrayErrs = runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem], {
    proofFiles: [],
  });
  assert.ok(
    missingArrayErrs.some((e) => /missing a non-empty "proof_files" array/.test(e)),
    `Expected missing proof_files array error, got: ${missingArrayErrs}`,
  );

  const missingRoleErrs = runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem], {
    proofFiles: [{ file: 'Quasiperfect/Fixture.lean', checksum: 'b'.repeat(64) }],
  });
  assert.ok(
    missingRoleErrs.some((e) => /missing a valid Lean-emitted "module_role"/.test(e)),
    `Expected missing module_role error, got: ${missingRoleErrs}`,
  );

  const badRoleErrs = runCheckErrors(makeGroup([cleanTheorem.name]), [cleanTheorem], {
    proofFiles: [{ file: 'Quasiperfect/Fixture.lean', checksum: 'b'.repeat(64), module_role: 'mystery_role' }],
  });
  assert.ok(
    badRoleErrs.some((e) => /missing a valid Lean-emitted "module_role"/.test(e) && /mystery_role/.test(e)),
    `Expected invalid module_role error, got: ${badRoleErrs}`,
  );
}

// 13. New MetaM-verified bound selectors resolve cleanly in plain and tex formats
assert.equal(resolveBoundValue('omega_coprime_21', baseBounds, 'plain'), '12');
assert.equal(resolveBoundValue('omega_coprime_105', baseBounds, 'plain'), '27');
assert.equal(resolveBoundValue('omega_coprime_1155', baseBounds, 'plain'), '42');
assert.equal(resolveBoundValue('omega_coprime_15015', baseBounds, 'plain'), '62');
assert.equal(resolveBoundValue('lb_coprime_21_log10', baseBounds, 'plain'), '32');
assert.equal(resolveBoundValue('lb_coprime_105_log10', baseBounds, 'plain'), '92');
assert.equal(resolveBoundValue('lb_coprime_1155_log10', baseBounds, 'plain'), '161');
assert.equal(resolveBoundValue('lb_coprime_15015_log10', baseBounds, 'plain'), '261');
assert.equal(resolveBoundValue('omega_upper_k7_digits', baseBounds, 'plain'), '4,933');
assert.equal(resolveBoundValue('omega_upper_k7_digits', baseBounds, 'tex'), '4933');
assert.equal(resolveBoundValue('omega_upper_k8_digits', baseBounds, 'plain'), '19,729');
assert.equal(resolveBoundValue('omega_upper_k8_digits', baseBounds, 'tex'), '19729');
assert.equal(resolveBoundValue('fourth_lpf_n', baseBounds, 'plain'), '23');
assert.equal(resolveBoundValue('lpf_quad_product', baseBounds, 'plain'), '4,334,833');
assert.equal(resolveBoundValue('omega_eq_7_second_prime_upper', baseBounds, 'plain'), '13');
assert.equal(resolveBoundValue('omega_eq_7_third_prime_upper', baseBounds, 'plain'), '67');
assert.equal(resolveBoundValue('tau_n_coprime_15', baseBounds, 'plain'), '342,566,866,811');
assert.equal(resolveBoundValue('tau_n_coprime_1155', baseBounds, 'plain'), '109,418,989,131,512,359,209');
assert.equal(resolveBoundValue('tau_n_coprime_15015', baseBounds, 'plain'), '381,520,424,476,945,831,628,649,898,809');

// 14. Exact 3-way parity between site/src/data/results/groups/*.ts, groupRegistry.ts, and index.ts
{
  const resultsDir = path.join(SITE_DIR, 'src', 'data', 'results');
  const groupsDir = path.join(resultsDir, 'groups');
  const diskGroupFiles = fs
    .readdirSync(groupsDir)
    .filter((f) => f.endsWith('.ts'))
    .map((f) => `groups/${f}`)
    .sort();
  const registryFiles = groupRegistry.map((r) => r.file).sort();
  assert.deepEqual(
    registryFiles,
    diskGroupFiles,
    'Every file in site/src/data/results/groups/*.ts must be registered in groupRegistry.ts',
  );

  const indexSrc = fs.readFileSync(path.join(resultsDir, 'index.ts'), 'utf-8');
  for (const reg of groupRegistry) {
    assert.ok(
      indexSrc.includes(reg.exportName),
      `groupRegistry.ts export "${reg.exportName}" must be imported and exported in site/src/data/results/index.ts`,
    );
  }
  assert.equal(liveGroups.length, groupRegistry.length);

  const repoRoot = path.resolve(SITE_DIR, '..');
  for (const [modPath, rationale] of Object.entries(helperAllowlist)) {
    const isTopLevelTargetFile = /^(?:Quasiperfect|QuasiperfectCerts)\/[^/]+\.lean$/.test(modPath);
    const isShardOrAssembly = /(?:Shard[A-Za-z0-9]+|Cert\d+|Assembly)\.lean$/.test(modPath);
    assert.ok(
      isTopLevelTargetFile && !isShardOrAssembly,
      `Allowlist entry "${modPath}" must be a top-level non-shard/non-assembly Quasiperfect/*.lean or QuasiperfectCerts/*.lean module`,
    );
    assert.ok(
      fs.existsSync(path.join(repoRoot, modPath)),
      `Allowlist entry "${modPath}" does not exist on disk (stale allowlist key)`,
    );
    assert.ok(
      typeof rationale === 'string' && rationale.trim().length > 10,
      `Allowlist entry "${modPath}" must include a non-empty rationale`,
    );
  }
}

// 15. LaTeX exporter wraps .lean paths in prose with breakable \texttt{...\allowbreak{}...} to avoid Overfull \hbox
{
  const pathGroup = makeGroup([cleanTheorem.name], {
    whatItSays: 'Verified in Quasiperfect/Kernel/QuadFormNeg2BottleneckCerts.lean and Ljunggren’s bound.',
  });
  pathGroup[0].summary = 'Summary referencing Quasiperfect/Kernel/QuadFormNeg2BottleneckCerts.lean.';
  const tex = renderResultsNarrativeLatex({
    groups: pathGroup,
    proofManifest: { theorems: [cleanTheorem] },
    boundsManifest: baseBounds,
    interpolateBounds,
  });
  assert.ok(
    tex.includes(
      '\\texttt{Quasiperfect/\\allowbreak{}Kernel/\\allowbreak{}Quad\\allowbreak{}Form\\allowbreak{}Neg2\\allowbreak{}Bottleneck\\allowbreak{}Certs.\\allowbreak{}lean}',
    ),
    'Expected long .lean path in prose to be formatted with breakable \\texttt{...\\allowbreak{}...}',
  );
  assert.ok(!tex.includes('’'), 'Expected curly apostrophe to be normalized to ASCII in LaTeX output');
}

console.log('Results narrative negative-fixture & module-coverage tests passed (15/15 cases verified).');
