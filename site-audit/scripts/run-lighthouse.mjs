#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const AUDIT_DIR = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(AUDIT_DIR, '..');
const DIST_DIR = process.env.SITE_DIST_DIR || path.join(REPO_ROOT, 'site', 'dist');
const SERVED_DIR = path.join(AUDIT_DIR, '.served');
const MOUNT_DIR = path.join(SERVED_DIR, 'quasiperfect');
const REPORTS_DIR = path.join(AUDIT_DIR, 'reports', 'lighthouse');

if (!fs.existsSync(DIST_DIR)) {
  console.error(`Error: static site dist directory not found at ${DIST_DIR}. Build the site first.`);
  process.exit(1);
}

fs.rmSync(SERVED_DIR, { recursive: true, force: true });
fs.mkdirSync(MOUNT_DIR, { recursive: true });
fs.cpSync(DIST_DIR, MOUNT_DIR, { recursive: true });
fs.mkdirSync(REPORTS_DIR, { recursive: true });

const lhciBin = path.join(AUDIT_DIR, 'node_modules', '.bin', 'lhci');
const configPath = path.join(REPO_ROOT, '.lighthouserc.json');

const result = spawnSync(lhciBin, ['autorun', `--config=${configPath}`], {
  cwd: REPO_ROOT,
  stdio: 'inherit',
  env: {
    ...process.env,
    LHCI_BUILD_CONTEXT__CURRENT_HASH: process.env.GITHUB_SHA || 'local',
  },
});

fs.rmSync(SERVED_DIR, { recursive: true, force: true });

if (result.error) {
  console.error(`Failed to invoke lhci: ${result.error.message}`);
  process.exit(1);
}

process.exit(result.status ?? 1);
