import preact from '@astrojs/preact';
import { defineConfig } from 'astro/config';

const base = process.env.ASTRO_BASE || '/quasiperfect';

const katexFontDisplayPlugin = {
  name: 'katex-font-display-optional',
  transform(code, id) {
    if (!id.includes('katex.min.css')) return null;
    return {
      code: code.replaceAll(/font-display:\s*block/g, 'font-display:optional'),
      map: null,
    };
  },
};

export default defineConfig({
  site: 'https://fderuiter.github.io',
  base,
  output: 'static',
  trailingSlash: 'always',
  integrations: [preact()],
  build: {
    format: 'directory',
  },
  vite: {
    plugins: [katexFontDisplayPlugin],
  },
});
