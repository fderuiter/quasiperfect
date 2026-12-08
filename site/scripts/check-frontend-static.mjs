#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');
const SRC_DIR = path.join(SITE_DIR, 'src');
const DEFAULT_DIST_DIR = path.join(SITE_DIR, 'dist');

const cssOnly = process.argv.includes('--css-only');
const distDir = process.env.SITE_DIST_DIR || DEFAULT_DIST_DIR;

// Static asset transfer/size budgets (uncompressed bytes)
const BUDGETS = {
  totalJsBytes: 150 * 1024,
  singleJsBytes: 60 * 1024,
  totalCssBytes: 100 * 1024,
  totalImageBytes: 300 * 1024,
  singleHtmlBytes: 150 * 1024,
};

const IMAGE_EXTENSIONS = new Set(['.png', '.jpg', '.jpeg', '.webp', '.avif', '.gif', '.svg', '.ico']);

const errors = [];

function fail(message) {
  errors.push(message);
}

function walkFiles(dir) {
  const results = [];
  if (!fs.existsSync(dir)) return results;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === 'node_modules' || entry.name === 'dist' || entry.name === '.astro') {
      continue;
    }
    const fullPath = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      results.push(...walkFiles(fullPath));
    } else if (entry.isFile()) {
      results.push(fullPath);
    }
  }
  return results;
}

// 1. Static prefers-reduced-motion CSS guardrail
function checkReducedMotionCss() {
  const globalCssPath = path.join(SRC_DIR, 'styles', 'global.css');
  if (!fs.existsSync(globalCssPath)) {
    fail(`Missing global stylesheet: ${path.relative(SITE_DIR, globalCssPath)}`);
    return;
  }

  const globalCss = fs.readFileSync(globalCssPath, 'utf-8');
  const reducedMotionMatch = globalCss.match(
    /@media\s*\(\s*prefers-reduced-motion\s*:\s*reduce\s*\)\s*\{([\s\S]*?)\n\}/,
  );
  if (!reducedMotionMatch) {
    fail('site/src/styles/global.css is missing a @media (prefers-reduced-motion: reduce) rule block.');
  } else {
    const block = reducedMotionMatch[1];
    if (!/animation-duration\s*:\s*0(?:\.0+)?1?m?s\s*!important/i.test(block)) {
      fail('prefers-reduced-motion block in global.css must suppress animation-duration with !important.');
    }
    if (!/transition-duration\s*:\s*0(?:\.0+)?1?m?s\s*!important/i.test(block)) {
      fail('prefers-reduced-motion block in global.css must suppress transition-duration with !important.');
    }
  }

  // Ensure any inline <style> in .astro files that introduces animations/transitions does not override reduced motion
  const srcFiles = walkFiles(SRC_DIR);
  for (const filePath of srcFiles) {
    if (!filePath.endsWith('.astro')) continue;
    const content = fs.readFileSync(filePath, 'utf-8');
    const styleBlocks = content.match(/<style\b[^>]*>([\s\S]*?)<\/style>/gi) || [];
    for (const styleBlock of styleBlocks) {
      if (
        /\b(?:animation|transition)\s*:/i.test(styleBlock) &&
        !/prefers-reduced-motion\s*:\s*reduce/i.test(styleBlock)
      ) {
        fail(
          `${path.relative(SITE_DIR, filePath)} defines animation/transition in a scoped <style> block without a @media (prefers-reduced-motion: reduce) override.`,
        );
      }
    }
  }
}

// 2. Static asset size budgets on built output
function checkStaticAssetBudgets() {
  if (!fs.existsSync(distDir)) {
    fail(`Static build directory not found at ${distDir}. Run "npm run build" or set SITE_DIST_DIR.`);
    return;
  }

  const files = walkFiles(distDir);
  if (files.length === 0) {
    fail(`Static build directory ${distDir} is empty.`);
    return;
  }

  let totalJsBytes = 0;
  let totalCssBytes = 0;
  let totalImageBytes = 0;
  let htmlCount = 0;

  for (const filePath of files) {
    const rel = path.relative(distDir, filePath);
    const ext = path.extname(filePath).toLowerCase();
    const size = fs.statSync(filePath).size;

    if (ext === '.js' || ext === '.mjs') {
      totalJsBytes += size;
      if (size > BUDGETS.singleJsBytes) {
        fail(`JS asset "${rel}" is ${size} bytes, exceeding single-file budget of ${BUDGETS.singleJsBytes} bytes.`);
      }
    } else if (ext === '.css') {
      totalCssBytes += size;
    } else if (IMAGE_EXTENSIONS.has(ext)) {
      totalImageBytes += size;
    } else if (ext === '.html') {
      htmlCount += 1;
      if (size > BUDGETS.singleHtmlBytes) {
        fail(`HTML page "${rel}" is ${size} bytes, exceeding per-page budget of ${BUDGETS.singleHtmlBytes} bytes.`);
      }
    }
  }

  if (htmlCount === 0) {
    fail(`No HTML files found in ${distDir}.`);
  }
  if (totalJsBytes > BUDGETS.totalJsBytes) {
    fail(`Total static JS size is ${totalJsBytes} bytes, exceeding budget of ${BUDGETS.totalJsBytes} bytes.`);
  }
  if (totalCssBytes > BUDGETS.totalCssBytes) {
    fail(`Total static CSS size is ${totalCssBytes} bytes, exceeding budget of ${BUDGETS.totalCssBytes} bytes.`);
  }
  if (totalImageBytes > BUDGETS.totalImageBytes) {
    fail(`Total static image size is ${totalImageBytes} bytes, exceeding budget of ${BUDGETS.totalImageBytes} bytes.`);
  }

  const indexHtmlPath = path.join(distDir, 'index.html');
  if (fs.existsSync(indexHtmlPath)) {
    const indexHtml = fs.readFileSync(indexHtmlPath, 'utf-8');
    if (/<script\b/i.test(indexHtml)) {
      fail('Static homepage index.html must ship zero client JavaScript (<script> tag found).');
    }
  }

  if (errors.length === 0) {
    console.log(
      `Static asset budgets passed (${htmlCount} HTML pages, JS=${totalJsBytes}B/${BUDGETS.totalJsBytes}B, CSS=${totalCssBytes}B/${BUDGETS.totalCssBytes}B, Images=${totalImageBytes}B/${BUDGETS.totalImageBytes}B).`,
    );
  }
}

checkReducedMotionCss();
if (!cssOnly) {
  checkStaticAssetBudgets();
}

if (errors.length > 0) {
  console.error(`Frontend static check failed with ${errors.length} error(s):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

console.log(cssOnly ? 'Frontend reduced-motion CSS check passed.' : 'Frontend static checks passed.');
