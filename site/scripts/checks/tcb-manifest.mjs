import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

const LEAN_TCB_ROOT_FILES = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json'];
const LEAN_TCB_MANIFEST_FILES = ['bounds_manifest.json', 'proof_manifest.json'];

export function loadOrComputeTcbManifest({ ualbfDir, proofManifestPath, boundsManifestPath, tcbManifestPath }) {
  const candidatePath = tcbManifestPath || path.join(ualbfDir, 'tcb_manifest.json');
  if (fs.existsSync(candidatePath)) {
    return JSON.parse(fs.readFileSync(candidatePath, 'utf-8'));
  }

  const repoRoot = path.dirname(ualbfDir);
  const resolveDiskPath = (relPath) => {
    if (relPath === 'proof_manifest.json' && proofManifestPath) return proofManifestPath;
    if (relPath === 'bounds_manifest.json' && boundsManifestPath) return boundsManifestPath;
    if (LEAN_TCB_ROOT_FILES.includes(relPath)) return path.join(repoRoot, relPath);
    return path.join(ualbfDir, relPath);
  };

  const files = [...LEAN_TCB_ROOT_FILES, ...LEAN_TCB_MANIFEST_FILES];
  for (const relPath of files) {
    const absFile = resolveDiskPath(relPath);
    if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
      throw new Error(`Required Lean 4 TCB file not found: ${absFile}`);
    }
  }

  const uniqueSorted = Array.from(new Set(files)).sort((a, b) =>
    Buffer.compare(Buffer.from(a, 'utf-8'), Buffer.from(b, 'utf-8')),
  );

  const logicHasher = crypto.createHash('sha256');
  const tcbFiles = [];
  const lenBuf = Buffer.alloc(8);

  for (const relPath of uniqueSorted) {
    const content = fs.readFileSync(resolveDiskPath(relPath));
    const pathBytes = Buffer.from(relPath, 'utf-8');
    lenBuf.writeBigUInt64BE(BigInt(pathBytes.length));
    logicHasher.update(lenBuf);
    logicHasher.update(pathBytes);
    lenBuf.writeBigUInt64BE(BigInt(content.length));
    logicHasher.update(lenBuf);
    logicHasher.update(content);

    if (relPath !== 'proof_manifest.json') {
      const checksum = crypto.createHash('sha256').update(content).digest('hex');
      tcbFiles.push({ file: relPath, checksum });
    }
  }

  const verifiedLogicHash = logicHasher.digest('hex');

  return {
    verified_logic_hash: verifiedLogicHash,
    verified_extension_hash: crypto.createHash('sha256').update(verifiedLogicHash, 'utf-8').digest('hex'),
    tcb_files: tcbFiles,
  };
}
