const theoremSlug = (name) => `thm-${name.toLowerCase().replace(/[^a-z0-9]+/g, '-')}`;

/**
 * Verify that `bounds/index.html`, `index.html`, and all built HTML pages stay
 * synchronized with the unified `manifest.json` (`bounds` catalog) and contain
 * zero references to retired manifest filenames or superseded headline theorems.
 */
export function checkBoundsAndManifestSync({ boundsManifest, boundsHtml, indexHtml, pageContents, basePath, fail }) {
  const proofHref = (theoremName) => `${basePath}/proofs/#${theoremSlug(theoremName)}`;

  // 1. All 5 Euler ceilings on bounds/index.html
  const eulerEntries = [
    ['euler_ceiling', boundsManifest.euler_ceiling],
    ['euler_ceiling.div_3', boundsManifest.euler_ceiling?.div_3],
    ['euler_ceiling.div_33', boundsManifest.euler_ceiling?.div_33],
    ['euler_ceiling.coprime_105', boundsManifest.euler_ceiling?.coprime_105],
    ['euler_ceiling.coprime_3_div_19', boundsManifest.euler_ceiling?.coprime_3_div_19],
  ];
  for (const [key, ceiling] of eulerEntries) {
    if (!ceiling || typeof ceiling.num !== 'number' || typeof ceiling.den !== 'number') {
      fail(`manifest.json bounds missing ${key}`);
      continue;
    }
    if (!boundsHtml.includes(key)) {
      fail(`Expected Euler ceiling key "${key}" missing from bounds/index.html`);
    }
    const ratioToken = `${ceiling.num} / ${ceiling.den}`;
    if (!boundsHtml.includes(ratioToken)) {
      fail(`Expected Euler ceiling ratio "${ratioToken}" (${key}) missing from bounds/index.html`);
    }
  }

  // 2. All 7 structured MetaM bound sections + isolated conjectural section
  const requiredSectionHeadings = [
    'id="coprime-partition-omega-heading"',
    'id="analytical-lower-bounds-heading"',
    'id="prime-factor-bounds-heading"',
    'id="multiplicity-bounds-heading"',
    'id="divisor-count-bounds-heading"',
    'id="omega-upper-bounds-heading"',
    'id="structural-bounds-heading"',
    'id="conjectural-bounds-heading"',
  ];
  for (const marker of requiredSectionHeadings) {
    if (!boundsHtml.includes(marker)) {
      fail(`Expected structured bounds section marker ${marker} missing from bounds/index.html`);
    }
  }

  let verifiedBoundEntries = 0;

  const assertTheoremEntry = (sectionName, key, entry, { checkValue = true } = {}) => {
    if (!entry || typeof entry !== 'object') {
      fail(`manifest.json bounds.${sectionName}.${key} is missing`);
      return;
    }
    verifiedBoundEntries += 1;
    if (typeof entry.theorem === 'string' && entry.theorem.length > 0) {
      if (!boundsHtml.includes(entry.theorem)) {
        fail(`Expected theorem "${entry.theorem}" (${sectionName}.${key}) missing from bounds/index.html`);
      }
      const anchor = proofHref(entry.theorem);
      if (!boundsHtml.includes(`href="${anchor}"`)) {
        fail(`Expected /proofs/ anchor "${anchor}" (${sectionName}.${key}) missing from bounds/index.html`);
      }
    }
    if (typeof entry.equivalent_theorem === 'string' && entry.equivalent_theorem.length > 0) {
      if (!boundsHtml.includes(entry.equivalent_theorem)) {
        fail(
          `Expected equivalent theorem "${entry.equivalent_theorem}" (${sectionName}.${key}) missing from bounds/index.html`,
        );
      }
      const eqAnchor = proofHref(entry.equivalent_theorem);
      if (!boundsHtml.includes(`href="${eqAnchor}"`)) {
        fail(
          `Expected /proofs/ anchor "${eqAnchor}" (${sectionName}.${key}.equivalent_theorem) missing from bounds/index.html`,
        );
      }
    }
    if (checkValue && typeof entry.value === 'number') {
      if (!boundsHtml.includes(String(entry.value))) {
        fail(`Expected bound value "${entry.value}" (${sectionName}.${key}) missing from bounds/index.html`);
      }
    }
    if (typeof entry.log10_floor === 'number') {
      const supToken = `10<sup>${entry.log10_floor}</sup>`;
      if (!boundsHtml.includes(supToken) && !boundsHtml.includes(`10^${entry.log10_floor}`)) {
        fail(`Expected log10_floor "${supToken}" (${sectionName}.${key}) missing from bounds/index.html`);
      }
    }
  };

  const assertBranchedEntry = (sectionName, key, root) => {
    assertTheoremEntry(sectionName, key, root, { checkValue: false });
    if (root && typeof root === 'object' && root.branches && typeof root.branches === 'object') {
      for (const [branchKey, branchEntry] of Object.entries(root.branches)) {
        assertTheoremEntry(`${sectionName}.${key}.branches`, branchKey, branchEntry, { checkValue: false });
      }
    }
  };

  for (const [key, entry] of Object.entries(boundsManifest.coprime_partition_omega_bounds || {})) {
    assertTheoremEntry('coprime_partition_omega_bounds', key, entry);
  }
  for (const [key, entry] of Object.entries(boundsManifest.analytical_lower_bounds || {})) {
    assertTheoremEntry('analytical_lower_bounds', key, entry, { checkValue: false });
  }
  for (const [key, entry] of Object.entries(boundsManifest.prime_factor_bounds || {})) {
    assertTheoremEntry('prime_factor_bounds', key, entry);
  }
  for (const [key, entry] of Object.entries(boundsManifest.multiplicity_bounds || {})) {
    assertBranchedEntry('multiplicity_bounds', key, entry);
  }
  for (const [key, entry] of Object.entries(boundsManifest.divisor_count_bounds || {})) {
    assertBranchedEntry('divisor_count_bounds', key, entry);
  }

  const omegaUpper = boundsManifest.omega_upper_bounds || {};
  for (const refKey of ['qpn_upper_bound_by_omega', 'qpn_upper_bound_of_omega_le', 'qpn_finite_of_omega_le']) {
    assertTheoremEntry('omega_upper_bounds', refKey, omegaUpper[refKey], { checkValue: false });
  }
  for (const digitKey of ['k7_decimal_digits', 'k8_decimal_digits']) {
    const val = omegaUpper[digitKey];
    if (typeof val !== 'number') {
      fail(`manifest.json bounds.omega_upper_bounds.${digitKey} is missing`);
    } else if (!boundsHtml.includes(val.toLocaleString('en-US')) && !boundsHtml.includes(String(val))) {
      fail(`Expected omega_upper_bounds.${digitKey} ("${val}") missing from bounds/index.html`);
    }
  }

  for (const [groupKey, groupObj] of Object.entries(boundsManifest.structural_bounds || {})) {
    if (groupObj && typeof groupObj === 'object') {
      for (const [entryKey, entry] of Object.entries(groupObj)) {
        assertTheoremEntry(`structural_bounds.${groupKey}`, entryKey, entry, { checkValue: false });
      }
    }
  }

  const escapeHtml = (str) => String(str).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  const conj = boundsManifest.conjectural_bounds;
  if (conj && typeof conj === 'object') {
    if (
      typeof conj.conjecture_name === 'string' &&
      !boundsHtml.includes(conj.conjecture_name) &&
      !boundsHtml.includes(escapeHtml(conj.conjecture_name))
    ) {
      fail(`Expected conjectural_bounds.conjecture_name "${conj.conjecture_name}" missing from bounds/index.html`);
    }
    if (
      typeof conj.target_max_log10_ceiling === 'number' &&
      !boundsHtml.includes(String(conj.target_max_log10_ceiling))
    ) {
      fail(
        `Expected conjectural_bounds.target_max_log10_ceiling "${conj.target_max_log10_ceiling}" missing from bounds/index.html`,
      );
    }
  }

  // 3. Homepage index.html live manifest theorem IDs & superseded theorem ban
  const expectedIndexTheorems = [
    boundsManifest.analytical_lower_bounds?.unconditional?.theorem,
    boundsManifest.prime_factor_bounds?.largest_prime_factor_n?.theorem,
    boundsManifest.prime_factor_bounds?.largest_prime_factor_sigma?.equivalent_theorem,
    boundsManifest.multiplicity_bounds?.big_omega_n?.theorem,
    boundsManifest.divisor_count_bounds?.tau_n?.theorem,
    boundsManifest.coprime_partition_omega_bounds?.coprime_105?.theorem,
    'UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3',
    'UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3',
    'UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound',
  ].filter(Boolean);

  for (const theoremName of expectedIndexTheorems) {
    if (!indexHtml.includes(theoremName)) {
      fail(`Expected live manifest theorem "${theoremName}" missing from index.html`);
    }
  }

  if (indexHtml.includes('qpn_two_mul_add_one_prime_factor_ge_19')) {
    fail('Superseded theorem "qpn_two_mul_add_one_prime_factor_ge_19" must not appear in index.html');
  }

  // 4. Reject retired manifest filenames across all built HTML pages
  const retiredManifestNames = ['bounds_manifest.json', 'proof_manifest.json'];
  for (const [page, html] of pageContents.entries()) {
    for (const retired of retiredManifestNames) {
      if (html.includes(retired)) {
        fail(`Retired manifest filename "${retired}" detected in ${page}; cite manifest.json instead`);
      }
    }
  }

  return {
    eulerCeilingCount: eulerEntries.length,
    verifiedBoundEntries,
  };
}
