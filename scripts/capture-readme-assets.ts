#!/usr/bin/env node
/**
 * Deterministic Playwright capture script for Living README visual assets.
 *
 * Reuses the Playwright installation in `site-audit/node_modules` and serves
 * the built Astro static site (`site/dist`) on a local loopback port to capture
 * light and dark PNG screenshots under `docs/assets/`, plus a compressed PNG
 * rendering of `docs/assets/social-preview.svg`.
 *
 * Usage:
 *   node scripts/capture-readme-assets.ts
 *   PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH=/usr/bin/google-chrome node scripts/capture-readme-assets.ts
 */

import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';

interface CaptureTarget {
  route: string;
  lightOut: string;
  darkOut: string;
  viewport: { width: number; height: number };
  clip?: { x: number; y: number; width: number; height: number };
}

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..');
const DIST_DIR = process.env.SITE_DIST_DIR || path.join(REPO_ROOT, 'site', 'dist');
const ASSETS_DIR = path.join(REPO_ROOT, 'docs', 'assets');
const BASE_PATH = (process.env.ASTRO_BASE || '/quasiperfect').replace(/\/$/, '');

const MIME_TYPES: Record<string, string> = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.mjs': 'application/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.webp': 'image/webp',
  '.woff2': 'font/woff2',
  '.ico': 'image/x-icon',
};

const DARK_THEME_CSS = `
:root {
  --bg: #0d1117 !important;
  --surface: #161b22 !important;
  --surface-alt: #21262d !important;
  --text: #f0f6fc !important;
  --text-muted: #8b949e !important;
  --border: #30363d !important;
  --border-strong: #484f58 !important;
  --accent: #58a6ff !important;
  --accent-hover: #79c0ff !important;
  --accent-soft: #1f3557 !important;
  --ok-bg: #12261e !important;
  --ok-text: #7ee787 !important;
  --ok-border: #238636 !important;
  --warn-bg: #2a2011 !important;
  --warn-text: #f2cc60 !important;
  --warn-border: #9e6a03 !important;
  --danger-bg: #32161a !important;
  --danger-text: #ffa198 !important;
  --danger-border: #da3633 !important;
  --purple-bg: #271b3d !important;
  --purple-text: #d2a8ff !important;
  --purple-border: #8957e5 !important;
  --shadow: 0 1px 3px rgba(0, 0, 0, 0.35) !important;
}
.btn-primary {
  background: #1f6feb !important;
  color: #ffffff !important;
}
.caveat-badge {
  background: #9e6a03 !important;
  color: #ffffff !important;
}
.pill-tcb {
  background: #1f3557 !important;
  color: #79c0ff !important;
  border-color: #388bfd !important;
}
`;

const CAPTURE_TARGETS: CaptureTarget[] = [
  {
    route: '/',
    lightOut: 'site-overview-light.png',
    darkOut: 'site-overview-dark.png',
    viewport: { width: 1280, height: 880 },
  },
  {
    route: '/proofs/',
    lightOut: 'bento-proofs-light.png',
    darkOut: 'bento-proofs-dark.png',
    viewport: { width: 1120, height: 680 },
    clip: { x: 0, y: 0, width: 1120, height: 640 },
  },
  {
    route: '/bounds/',
    lightOut: 'bento-bounds-light.png',
    darkOut: 'bento-bounds-dark.png',
    viewport: { width: 1120, height: 680 },
    clip: { x: 0, y: 0, width: 1120, height: 640 },
  },
  {
    route: '/explainer/',
    lightOut: 'bento-explainer-light.png',
    darkOut: 'bento-explainer-dark.png',
    viewport: { width: 1120, height: 680 },
    clip: { x: 0, y: 0, width: 1120, height: 640 },
  },
];

function startStaticServer(distDir: string): Promise<{ server: http.Server; port: number }> {
  return new Promise((resolve, reject) => {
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

      let targetPath = path.join(distDir, normalized.replace(/^\//, ''));
      if (fs.existsSync(targetPath) && fs.statSync(targetPath).isDirectory()) {
        targetPath = path.join(targetPath, 'index.html');
      }
      if (!fs.existsSync(targetPath) || !fs.statSync(targetPath).isFile()) {
        res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end('Not found');
        return;
      }

      const ext = path.extname(targetPath).toLowerCase();
      res.writeHead(200, { 'Content-Type': MIME_TYPES[ext] || 'application/octet-stream' });
      fs.createReadStream(targetPath).pipe(res);
    });

    server.on('error', reject);
    server.listen(0, '127.0.0.1', () => {
      const addr = server.address();
      if (!addr || typeof addr === 'string') {
        reject(new Error('Failed to bind local static server port'));
        return;
      }
      resolve({ server, port: addr.port });
    });
  });
}

async function main(): Promise<void> {
  if (!fs.existsSync(DIST_DIR)) {
    console.error(`Error: static site build not found at ${DIST_DIR}. Run 'make -C ualbf-project site-build' first.`);
    process.exit(1);
  }

  fs.mkdirSync(ASSETS_DIR, { recursive: true });

  const siteAuditPkg = path.join(REPO_ROOT, 'site-audit', 'package.json');
  const requireFromAudit = createRequire(siteAuditPkg);
  const { chromium } = requireFromAudit('@playwright/test');

  const executablePath =
    process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH ||
    (fs.existsSync('/usr/bin/google-chrome') ? '/usr/bin/google-chrome' : undefined);

  const { server, port } = await startStaticServer(DIST_DIR);
  const baseUrl = `http://127.0.0.1:${port}${BASE_PATH}`;

  const browser = await chromium.launch({
    headless: true,
    executablePath,
    args: ['--no-sandbox', '--disable-dev-shm-usage'],
  });

  try {
    for (const target of CAPTURE_TARGETS) {
      const url = `${baseUrl}${target.route}`;
      for (const scheme of ['light', 'dark'] as const) {
        const context = await browser.newContext({
          viewport: target.viewport,
          deviceScaleFactor: 1,
          colorScheme: scheme,
          reducedMotion: 'reduce',
        });
        const page = await context.newPage();
        await page.goto(url, { waitUntil: 'networkidle' });
        if (scheme === 'dark') {
          await page.addStyleTag({ content: DARK_THEME_CSS });
        }
        await page.evaluate(() => document.fonts.ready);
        const outName = scheme === 'light' ? target.lightOut : target.darkOut;
        const outPath = path.join(ASSETS_DIR, outName);
        await page.screenshot({
          path: outPath,
          clip: target.clip,
          animations: 'disabled',
        });
        console.log(`Captured ${path.relative(REPO_ROOT, outPath)}`);
        await context.close();
      }
    }

    const socialSvgPath = path.join(ASSETS_DIR, 'social-preview.svg');
    if (fs.existsSync(socialSvgPath)) {
      const svgContent = fs.readFileSync(socialSvgPath, 'utf-8');
      const context = await browser.newContext({
        viewport: { width: 1280, height: 640 },
        deviceScaleFactor: 1,
      });
      const page = await context.newPage();
      await page.setContent(
        `<!doctype html><html><body style="margin:0;padding:0;background:#0d1117;overflow:hidden;">${svgContent}</body></html>`,
        { waitUntil: 'load' },
      );
      const socialPngPath = path.join(ASSETS_DIR, 'social-preview.png');
      await page.screenshot({ path: socialPngPath, animations: 'disabled' });
      console.log(`Captured ${path.relative(REPO_ROOT, socialPngPath)}`);
      await context.close();
    }
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
