import { defineConfig } from 'astro/config';
import preact from '@astrojs/preact';

const base = process.env.ASTRO_BASE || '/quasiperfect';

export default defineConfig({
  site: 'https://fderuiter.github.io',
  base,
  output: 'static',
  trailingSlash: 'always',
  integrations: [preact()],
  build: {
    format: 'directory',
  },
});
