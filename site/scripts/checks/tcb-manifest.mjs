import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

function parseRustStringConstList(source, constName) {
  const regex = new RegExp(`pub const ${constName}:\\s*&\\[&str\\]\\s*=\\s*&\\[([\\s\\S]*?)\\];`);
  const match = source.match(regex);
  if (!match) {
    throw new Error(`Failed to parse ${constName} from verification-lib/src/tcb.rs`);
  }
  const items = [];
  for (const m of match[1].matchAll(/"([^"]+)"/g)) {
    items.push(m[1]);
  }
  return items;
}

function walkRustSources(repoRoot, dir, excluded, outFiles) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const fullPath = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      walkRustSources(repoRoot, fullPath, excluded, outFiles);
    } else if (entry.isFile() && entry.name.endsWith('.rs')) {
      const relPosix = path.relative(repoRoot, fullPath).split(path.sep).join('/');
      if (!excluded.has(relPosix)) {
        outFiles.push(relPosix);
      }
    }
  }
}

export function loadOrComputeTcbManifest({ ualbfDir, proofManifestPath, boundsManifestPath, tcbManifestPath }) {
  const candidatePath = tcbManifestPath || path.join(ualbfDir, 'tcb_manifest.json');
  if (fs.existsSync(candidatePath)) {
    return JSON.parse(fs.readFileSync(candidatePath, 'utf-8'));
  }

  const tcbRsPath = path.join(ualbfDir, 'verification-lib', 'src', 'tcb.rs');
  if (!fs.existsSync(tcbRsPath)) {
    throw new Error(`Required TCB definition file not found: ${tcbRsPath}`);
  }
  const tcbSource = fs.readFileSync(tcbRsPath, 'utf-8');
  const sourceDirs = parseRustStringConstList(tcbSource, 'CORE_TCB_SOURCE_DIRS');
  const extraFiles = parseRustStringConstList(tcbSource, 'CORE_TCB_EXTRA_FILES');
  const excluded = new Set(parseRustStringConstList(tcbSource, 'CORE_TCB_EXCLUDED_FILES'));
  const extensionFiles = parseRustStringConstList(tcbSource, 'EXTENSION_TCB_FILES');

  const files = [];
  for (const srcDir of sourceDirs) {
    const absDir = path.join(ualbfDir, srcDir);
    if (!fs.existsSync(absDir) || !fs.statSync(absDir).isDirectory()) {
      throw new Error(`Required TCB source directory not found: ${absDir}`);
    }
    walkRustSources(ualbfDir, absDir, excluded, files);
  }

  const resolveDiskPath = (relPath) => {
    if (relPath === 'proof_manifest.json' && proofManifestPath) return proofManifestPath;
    if (relPath === 'bounds_manifest.json' && boundsManifestPath) return boundsManifestPath;
    return path.join(ualbfDir, relPath);
  };

  for (const extra of extraFiles) {
    const absFile = resolveDiskPath(extra);
    if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
      throw new Error(`Required TCB file not found: ${absFile}`);
    }
    files.push(extra);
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

  const extHasher = crypto.createHash('sha256');
  for (const extFile of extensionFiles) {
    extHasher.update(fs.readFileSync(path.join(ualbfDir, 'rust-engine', 'src', extFile)));
  }

  return {
    verified_logic_hash: logicHasher.digest('hex'),
    verified_extension_hash: extHasher.digest('hex'),
    tcb_files: tcbFiles,
  };
}
