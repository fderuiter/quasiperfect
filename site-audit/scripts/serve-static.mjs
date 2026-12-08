#!/usr/bin/env node
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '../..');
const DIST_DIR = process.env.SITE_DIST_DIR || path.join(REPO_ROOT, 'site', 'dist');
const BASE_PATH = (process.env.ASTRO_BASE || '/quasiperfect').replace(/\/$/, '');

const portFlagIdx = process.argv.indexOf('--port');
const PORT =
  portFlagIdx !== -1 && process.argv[portFlagIdx + 1]
    ? Number(process.argv[portFlagIdx + 1])
    : Number(process.env.SITE_AUDIT_PORT || 4173);

const MIME_TYPES = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.mjs': 'application/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.webp': 'image/webp',
  '.woff': 'font/woff',
  '.woff2': 'font/woff2',
  '.ttf': 'font/ttf',
  '.ico': 'image/x-icon',
  '.pdf': 'application/pdf',
};

if (!fs.existsSync(DIST_DIR)) {
  console.error(`Error: static dist directory not found at ${DIST_DIR}`);
  process.exit(1);
}

const server = http.createServer((req, res) => {
  const urlPath = (req.url || '/').split('?')[0].split('#')[0];

  let relPath = urlPath;
  if (BASE_PATH && (relPath === BASE_PATH || relPath.startsWith(`${BASE_PATH}/`))) {
    relPath = relPath.slice(BASE_PATH.length) || '/';
  } else if (BASE_PATH && relPath === '/') {
    res.writeHead(302, { Location: `${BASE_PATH}/` });
    res.end();
    return;
  } else if (BASE_PATH) {
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not found');
    return;
  }

  const normalized = path.posix.normalize(relPath);
  if (normalized.includes('..')) {
    res.writeHead(400, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Bad request');
    return;
  }

  let targetPath = path.join(DIST_DIR, normalized.replace(/^\//, ''));
  if (fs.existsSync(targetPath) && fs.statSync(targetPath).isDirectory()) {
    targetPath = path.join(targetPath, 'index.html');
  }

  if (!fs.existsSync(targetPath) || !fs.statSync(targetPath).isFile()) {
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not found');
    return;
  }

  const ext = path.extname(targetPath).toLowerCase();
  const contentType = MIME_TYPES[ext] || 'application/octet-stream';
  res.writeHead(200, { 'Content-Type': contentType });
  fs.createReadStream(targetPath).pipe(res);
});

server.listen(PORT, '127.0.0.1', () => {
  console.log(`Serving static site from ${DIST_DIR} at http://127.0.0.1:${PORT}${BASE_PATH}/`);
});
