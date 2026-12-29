import { existsSync, globSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';

const [site, root] = process.argv.slice(2);
const { versions } = JSON.parse(readFileSync(path.join(site, 'versions.json'), 'utf8'));

for (const { name } of versions) {
  for (const page of globSync('**/index.html', { cwd: path.join(site, name) })) {
    const file = path.join(site, page);
    if (existsSync(file)) continue;
    const to = `${root}/${name}/${path.dirname(page).split(path.sep).join('/')}/`;
    mkdirSync(path.dirname(file), { recursive: true });
    writeFileSync(
      file,
      `<!doctype html>
<html lang="en">
<meta charset="utf-8">
<title>Not in the latest release</title>
<link rel="canonical" href="${to}">
<meta name="robots" content="noindex">
<script>location.replace(${JSON.stringify(to)} + location.hash)</script>
<noscript><meta http-equiv="refresh" content="0; url=${to}"></noscript>
<p>This page is not in the latest release: <a href="${to}">it is in ${name}</a>.</p>
</html>
`,
    );
    console.log(page, name);
  }
}
