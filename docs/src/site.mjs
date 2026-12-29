const trim = (path) => path.replace(/\/+$/, '');

export const root = trim(process.env.DOCS_ROOT ?? '/cute');
export const base = trim(process.env.DOCS_BASE ?? root);
export const version = process.env.DOCS_VERSION ?? 'dev';
export const ref = version === 'dev' ? 'main' : `v${version}`;
