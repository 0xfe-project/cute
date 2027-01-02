import { readFileSync } from 'node:fs';

const shown = /<pre id="example">([^]*?)<\/pre>/.exec(readFileSync(process.argv[2], 'utf8'))[1];
const plain = shown.replace(/<[^>]*>/g, '').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');
if (plain.trim() !== readFileSync(0, 'utf8').trim()) {
  console.log('the example on the home page is not the one in README.md');
  process.exit(1);
}
