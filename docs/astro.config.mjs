import { themes } from './src/mango.js';
import { diagrams } from './src/diagrams.js';
import remarkMath from 'remark-math';
import rehypeKatex from 'rehype-katex';
import { globSync, readFileSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';
import { base, ref } from './src/site.mjs';
import site from './site.json' with { type: 'json' };

const { repository } = site;
const root = fileURLToPath(new URL('.', import.meta.url));
const local = (file) => readFileSync(new URL(file, import.meta.url), 'utf8');

function listed({ directory: section, first }, index, sections) {
  const written = globSync(`${section}/*.md`, { cwd: path.join(root, 'api/docs') }).map((file) => file.split(path.sep).join('/').replace(/\.md$/, '')).sort();
  const named = first.map((name) => `${section}/${name}`).filter((page) => written.includes(page));
  const shared = sections.filter(({ directory }) => directory === section);
  if (shared.at(-1) !== sections[index]) return named;
  const placed = shared.flatMap((each) => each.first.map((name) => `${section}/${name}`));
  return [...named, ...written.filter((page) => !placed.includes(page))];
}

function modules() {
  const written = readdirSync(path.join(root, 'api'), { withFileTypes: true }).filter(({ name }) => name !== 'docs').sort((a, b) => (a.name < b.name ? -1 : 1));
  return written.map((entry) => (entry.isDirectory() ? { label: entry.name, items: [{ autogenerate: { directory: `api/${entry.name}` } }] } : `api/${entry.name.replace(/\.md$/, '').toLowerCase()}`));
}

function pageUrl(dir, url) {
  const absolute = `${repository}/blob/main/`;
  if (url.startsWith(absolute)) return `${repository}/blob/${ref}/${url.slice(absolute.length)}`;
  const elsewhere = /^(https:\/\/0xfe-project\.github\.io\/[^#]+)\.md(#.*)?$/.exec(url);
  if (elsewhere) return `${elsewhere[1].toLowerCase()}/${elsewhere[2] ?? ''}`;
  if (url.includes(':')) return url;
  const source = /^((?:builtin|lib|examples|test)\/[^#]+)(#.*)?$/.exec(url);
  if (source) return `${repository}/blob/${ref}/${source[1]}${source[2] ?? ''}`;
  const page = /^([^#]+?)(\/?index)?\.md(#.*)?$/.exec(url);
  if (!page) return url;
  const to = path.posix.normalize(path.posix.join(dir, page[1])).replace(/^api\/docs\//, '').toLowerCase();
  return `${base}/${to === '.' ? '' : `${to}/`}${page[3] ?? ''}`;
}

function heading(node) {
  const [name, kind] = node.children;
  const found = name?.type === 'inlineCode' && kind?.type === 'text' && /^ \{\.([a-z]+)\}$/.exec(kind.value);
  if (!found) return;
  node.children = name.value.split(/(◌)/).filter(Boolean).map((part) => (part === '◌' ? { type: 'emphasis', data: { hName: 'span', hProperties: { className: ['ct-hole'] } }, children: [{ type: 'text', value: part }] } : { type: 'text', value: part }));
  node.data = { hProperties: { id: name.value, 'data-kind': found[1] } };
}

function pages() {
  return (tree, file) => {
    const dir = path.posix.dirname(path.relative(root, file.path).split(path.sep).join('/'));
    const written = dir.replace(/^api\/docs\//, '');
    const walk = (node) => {
      if (node.type === 'heading') heading(node);
      if (node.type === 'link') node.url = pageUrl(written, node.url);
      if (node.type === 'html') node.value = node.value.replace(/ href="([^"]*)"/g, (_, url) => ` href="${pageUrl(dir, url)}"`);
      node.children?.forEach(walk);
    };
    walk(tree);
  };
}

export default defineConfig({
  site: 'https://0xfe-project.github.io',
  base,
  markdown: { remarkPlugins: [remarkMath, diagrams, pages], rehypePlugins: [rehypeKatex] },
  integrations: [
    starlight({
      title: site.title,
      social: [{ icon: 'github', label: 'GitHub', href: repository }],
      customCss: ['@fontsource/juliamono/400.css', 'katex/dist/katex.min.css', 'node-tikzjax/css/fonts.css', './src/theme.css', './src/cute-code.css'],
      head: ['cute-code', 'boxes', 'sidebar', 'kinds'].map((name) => ({ tag: 'script', content: local(`./src/${name}.js`) })),
      components: { SiteTitle: './src/components/SiteTitle.astro', Banner: './src/components/Banner.astro' },
      sidebar: [
        ...site.sections.map((section, index, sections) => ({ label: section.label, items: listed(section, index, sections) })),
        { label: 'API', items: modules() },
        ...site.links,
      ],
      expressiveCode: {
        themes,
        styleOverrides: {
          codeFontFamily: 'var(--sl-font-mono)',
          codeBackground: 'var(--ct-bg)',
          borderColor: 'var(--ct-border)',
          frames: {
            terminalTitlebarBackground: 'var(--sl-color-accent-low)',
            terminalTitlebarBorderBottomColor: 'var(--ct-border)',
            terminalBackground: 'var(--ct-bg)',
            frameBoxShadowCssValue: 'none',
          },
        },
        shiki: { langs: [JSON.parse(local('./src/cute.tmLanguage.json'))] } },
    }),
  ],
});
