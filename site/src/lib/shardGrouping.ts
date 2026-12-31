export const CERT_SHARD_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert)(?:Shard[A-Za-z0-9_]+|\d+)\.lean$/;
export const CERT_ASSEMBLY_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert)Assembly\.lean$/;
export const KERNEL_CORE_RE = /^(Quasiperfect\/Kernel\/[A-Za-z0-9_]+)Core\.lean$/;
export const FACADE_SUBMODULE_RE = /^((?:NumberTheory|Quasiperfect\/Kernel|Quasiperfect)\/[^/]+)\/.+\.lean$/;

/**
 * Pure, browser-safe parent resolution for grouped certificate shards, assemblies,
 * kernel core modules, and decomposed facade submodules. Evaluates candidate parent
 * paths in priority order using the caller-provided lookup callback.
 */
export function resolveGroupedParent<T>(
  rawFile: string,
  lookup: (candidateFile: string) => T | undefined,
): T | undefined {
  const assemblyMatch = rawFile.match(CERT_ASSEMBLY_RE);
  if (assemblyMatch) {
    return lookup(`${assemblyMatch[1]}.lean`);
  }
  const shardMatch = rawFile.match(CERT_SHARD_RE);
  if (shardMatch) {
    const stem = shardMatch[1];
    return lookup(`${stem}.lean`) ?? lookup(`${stem}Assembly.lean`);
  }
  const coreMatch = rawFile.match(KERNEL_CORE_RE);
  if (coreMatch) {
    return lookup(`${coreMatch[1]}Verifier.lean`);
  }
  const submoduleMatch = rawFile.match(FACADE_SUBMODULE_RE);
  if (submoduleMatch) {
    const parentBase = submoduleMatch[1];
    const directParent = lookup(`${parentBase}.lean`);
    if (directParent !== undefined) return directParent;
    if (parentBase.endsWith('Core')) {
      return lookup(`${parentBase.slice(0, -'Core'.length)}Verifier.lean`);
    }
    if (parentBase.endsWith('Verifier')) {
      return lookup(`${parentBase.slice(0, -'Verifier'.length)}Core.lean`);
    }
  }
  return undefined;
}
