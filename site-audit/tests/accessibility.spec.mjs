import fs from 'node:fs';
import path from 'node:path';
import AxeBuilder from '@axe-core/playwright';
import { expect, test } from '@playwright/test';

const ROUTES = [
  { name: 'overview', path: '/quasiperfect/' },
  { name: 'results', path: '/quasiperfect/results/' },
  { name: 'explainer', path: '/quasiperfect/explainer/' },
  { name: 'foundations', path: '/quasiperfect/foundations/' },
  { name: 'proofs', path: '/quasiperfect/proofs/' },
  { name: 'bounds', path: '/quasiperfect/bounds/' },
];

const AXE_REPORT_DIR = path.resolve(process.cwd(), 'reports', 'axe');
fs.mkdirSync(AXE_REPORT_DIR, { recursive: true });

for (const route of ROUTES) {
  test.describe(`Route: ${route.name} (${route.path})`, () => {
    test('has zero WCAG 2.1 AA violations via axe-core', async ({ page }, testInfo) => {
      await page.goto(route.path, { waitUntil: 'networkidle' });

      // Ensure any client:visible islands have hydrated before auditing
      const islands = page.locator('astro-island');
      const islandCount = await islands.count();
      for (let i = 0; i < islandCount; i += 1) {
        await islands.nth(i).scrollIntoViewIfNeeded();
      }
      await page.evaluate(() => window.scrollTo(0, 0));
      await page.waitForTimeout(250);

      const results = await new AxeBuilder({ page }).withTags(['wcag2a', 'wcag2aa', 'wcag21a', 'wcag21aa']).analyze();

      const reportFile = path.join(AXE_REPORT_DIR, `${testInfo.project.name}-${route.name}-axe.json`);
      fs.writeFileSync(reportFile, JSON.stringify(results, null, 2), 'utf-8');

      expect(
        results.violations,
        `WCAG 2.1 AA violations on ${route.path} (${testInfo.project.name}):\n${JSON.stringify(results.violations, null, 2)}`,
      ).toEqual([]);
    });

    test('supports complete keyboard focus traversal without focus traps', async ({ page }) => {
      await page.goto(route.path, { waitUntil: 'networkidle' });

      // First Tab should land on the skip-to-content link
      await page.keyboard.press('Tab');
      const firstFocused = await page.evaluate(() => ({
        tag: document.activeElement?.tagName,
        className: document.activeElement?.getAttribute('class') || '',
        href: document.activeElement?.getAttribute('href') || '',
      }));
      expect(firstFocused.className).toContain('skip-link');
      expect(firstFocused.href).toBe('#main-content');

      // Traverse focusable controls and ensure no premature focus trap
      await page.evaluate(() => {
        window.__visitedFocusEls = [];
        window.__prevFocusEl = null;
      });
      let consecutiveRepeats = 0;

      for (let step = 0; step < 30; step += 1) {
        await page.keyboard.press('Tab');
        const stepInfo = await page.evaluate(() => {
          const el = document.activeElement;
          const isBody = !el || el === document.body;
          const sameAsPrev = !isBody && el === window.__prevFocusEl;
          if (!isBody && !window.__visitedFocusEls.includes(el)) {
            window.__visitedFocusEls.push(el);
          }
          window.__prevFocusEl = el;
          const label = isBody
            ? 'BODY'
            : `${el.tagName}:${el.getAttribute('aria-label') || el.getAttribute('href') || (el.textContent || '').trim().slice(0, 40)}`;
          return { sameAsPrev, label, uniqueCount: window.__visitedFocusEls.length };
        });
        if (stepInfo.sameAsPrev) {
          consecutiveRepeats += 1;
        } else {
          consecutiveRepeats = 0;
        }
        expect(
          consecutiveRepeats,
          `Keyboard focus trap detected on ${route.path} at element "${stepInfo.label}"`,
        ).toBeLessThan(2);
      }

      const uniqueCount = await page.evaluate(() => window.__visitedFocusEls.length);
      expect(uniqueCount).toBeGreaterThanOrEqual(5);
    });

    test('suppresses animations and transitions under prefers-reduced-motion: reduce', async ({ page }) => {
      await page.emulateMedia({ reducedMotion: 'reduce' });
      await page.goto(route.path, { waitUntil: 'networkidle' });

      const motionAudit = await page.evaluate(() => {
        const parseMaxSeconds = (durationStr) => {
          if (!durationStr) return 0;
          return Math.max(
            ...durationStr.split(',').map((part) => {
              const trimmed = part.trim();
              if (trimmed.endsWith('ms')) return Number.parseFloat(trimmed) / 1000;
              if (trimmed.endsWith('s')) return Number.parseFloat(trimmed);
              return 0;
            }),
          );
        };

        const matchesReducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
        const offenders = [];
        for (const el of document.querySelectorAll('*')) {
          const style = window.getComputedStyle(el);
          const animSec = parseMaxSeconds(style.animationDuration);
          const transSec = parseMaxSeconds(style.transitionDuration);
          if (animSec > 0.001 || transSec > 0.001) {
            offenders.push({
              tag: el.tagName,
              className: el.getAttribute('class') || '',
              animationDuration: style.animationDuration,
              transitionDuration: style.transitionDuration,
            });
          }
        }
        const scrollBehavior = window.getComputedStyle(document.documentElement).scrollBehavior;
        return { matchesReducedMotion, scrollBehavior, offenders };
      });

      expect(motionAudit.matchesReducedMotion).toBe(true);
      expect(motionAudit.scrollBehavior).toBe('auto');
      expect(
        motionAudit.offenders,
        `Elements retained non-suppressed animations/transitions under reduced motion on ${route.path}`,
      ).toEqual([]);
    });
  });
}

test('interactive islands on /foundations/ and /proofs/ operate via keyboard', async ({ page }) => {
  // Foundations: Mod8SieveIsland chip buttons and BipartitionTreeIsland interactive SVG nodes
  await page.goto('/quasiperfect/foundations/', { waitUntil: 'networkidle' });
  const chipButtons = page.locator('.chip-btn');
  await chipButtons.first().scrollIntoViewIfNeeded();
  await expect(chipButtons.first()).toBeVisible();

  const secondChip = chipButtons.nth(1);
  await secondChip.focus();
  await page.keyboard.press('Enter');
  await expect(secondChip).toHaveAttribute('aria-pressed', 'true');

  // Proofs: ProofGraphIsland interactive SVG node responds to keyboard Enter
  await page.goto('/quasiperfect/proofs/', { waitUntil: 'networkidle' });
  const svgNodes = page.locator('.svg-node');
  await svgNodes.first().scrollIntoViewIfNeeded();
  await expect(svgNodes.first()).toBeVisible();
  const targetNode = svgNodes.nth(1);
  await targetNode.focus();
  await page.keyboard.press('Enter');
  await expect(page.locator('.detail-box')).toBeVisible();
});

test('proofs page paginates SSR theorems, hydrates once from JSON, and resolves #thm-... beyond row 25', async ({
  page,
  browser,
}) => {
  const manifestRequests = [];
  page.on('request', (req) => {
    if (req.url().includes('/data/verified-manifests.json')) {
      manifestRequests.push(req.url());
    }
  });

  await page.goto('/quasiperfect/proofs/', { waitUntil: 'networkidle' });
  const islands = page.locator('astro-island');
  for (let i = 0; i < (await islands.count()); i += 1) {
    await islands.nth(i).scrollIntoViewIfNeeded();
  }
  await page.waitForTimeout(300);

  // Both islands share one cached fetch to verified-manifests.json
  expect(manifestRequests.length).toBe(1);

  // Page 1 renders 25 rows; Next/Previous/Show all work
  const rows = page.locator('.thm-tbl tbody tr');
  await expect(rows).toHaveCount(25);

  const paginationNav = page.locator('nav[aria-label="Theorem table pagination"]');
  await paginationNav.getByRole('button', { name: 'Next' }).click();
  await expect(paginationNav).toContainText('Page 2 of');
  await expect(rows).toHaveCount(25);

  await paginationNav.getByRole('button', { name: 'Previous' }).click();
  await expect(paginationNav).toContainText('Page 1 of');

  const showAllBtn = paginationNav.getByRole('button', { name: /Show all/ });
  await showAllBtn.click();
  await expect(showAllBtn).toHaveAttribute('aria-pressed', 'true');
  expect(await rows.count()).toBeGreaterThan(25);

  // Selecting a non-default module in ProofGraphIsland populates its theorem list from the shared cache
  const moduleSelect = page.locator('#module-select');
  await moduleSelect.selectOption('Soundness');
  await expect(page.locator('.detail-box ul li').first()).toBeVisible();
  expect(manifestRequests.length).toBe(1);

  // Deep-link #thm-... beyond row 25 resolves after JSON hydration, switches page, and highlights the row
  const manifestData = await page.evaluate(async () => {
    const res = await fetch('/quasiperfect/data/verified-manifests.json');
    return res.json();
  });
  const deepTheorem = manifestData.theorems[60];
  const deepSlug = `thm-${deepTheorem.name.toLowerCase().replace(/[^a-z0-9]+/g, '-')}`;

  await page.goto(`/quasiperfect/proofs/?status=conjectural#${deepSlug}`, { waitUntil: 'networkidle' });
  const targetRow = page.locator(`#${deepSlug}`);
  await expect(targetRow).toBeVisible();
  await expect(targetRow).toHaveClass(/row-highlight-active/);
  await expect(paginationNav).toContainText('Page 3 of');

  // JS-disabled rendering preserves SVG graph, first 25 rows, TCB table, and direct JSON manifest link
  const noJsContext = await browser.newContext({ javaScriptEnabled: false });
  const noJsPage = await noJsContext.newPage();
  await noJsPage.goto('/quasiperfect/proofs/', { waitUntil: 'domcontentloaded' });
  await expect(noJsPage.locator('#proof-svg-title')).toBeAttached();
  await expect(noJsPage.locator('.thm-tbl tbody tr')).toHaveCount(25);
  expect(await noJsPage.locator('.tcb-tbl tbody tr').count()).toBeGreaterThanOrEqual(4);
  const manifestLink = noJsPage.locator('a[href="/quasiperfect/data/verified-manifests.json"]').first();
  await expect(manifestLink).toBeVisible();
  await noJsContext.close();
});
