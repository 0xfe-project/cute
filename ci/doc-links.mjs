import { existsSync, globSync, readFileSync } from 'node:fs';
import path from 'node:path';

const made = process.argv[2];
const plain = (text) => text.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&amp;/g, '&');
const slug = (heading) => heading.trim().toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').replace(/\s/g, '-');
const all = (text, pattern) => [...text.matchAll(pattern)].map((found) => found[1]);

const texts = new Map(globSync('**/*.md', { cwd: made }).map((file) => [`api/${file.split(path.sep).join('/')}`, readFileSync(path.join(made, file), 'utf8')]));
texts.set('index.md', readFileSync('docs/index.md', 'utf8'));

const place = (file) => file.replace(/^api\/docs\//, '');
const pages = new Map(
  [...texts].map(([file, text]) => {
    const prose = text.replace(/^```.*?^```$/gms, '');
    const targets = [...all(text, / id="([^"]*)"/g).map(plain), ...all(prose, /^#+ `([^`]*)` \{\.[a-z]+\}$/gm), ...all(prose, /^#+ (.*)$/gm).map(slug)];
    const written = all(prose, /\]\(([^)\s]+)\)/g).map((url) => [path.posix.dirname(place(file)), url]);
    const shown = all(text, / href="([^"]*)"/g).map((url) => [path.posix.dirname(file), plain(url)]);
    return [place(file), { targets: new Set(targets), links: [...written, ...shown] }];
  }),
);

let count = 0;
const dead = new Set();
for (const [page, { links }] of pages) {
  for (const [dir, url] of links) {
    if (/^[a-z]+:/.test(url)) continue;
    count += 1;
    const [to, target] = url.split(/#(.*)/s);
    const found = to === '' ? page : place(path.posix.normalize(path.posix.join(dir, to)));
    const lives = /^(builtin|lib|examples|test)\//.test(to) ? existsSync(to) : pages.has(found) && (!target || pages.get(found).targets.has(target));
    if (!lives) dead.add(`${page}: ${url}`);
  }
}
for (const link of dead) console.log(`no target: ${link}`);
console.log(`${count} links, ${dead.size} without a target`);
process.exit(dead.size === 0 ? 0 : 1);
