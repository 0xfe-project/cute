import { defineCollection } from 'astro:content';
import { glob } from 'astro/loaders';
import { docsSchema } from '@astrojs/starlight/schema';

const generateId = ({ entry }: { entry: string }) =>
  entry.replace(/^api\/docs\//, '').replace(/(\/?index)?\.md$/, '').toLowerCase() || 'index';

export const collections = {
  docs: defineCollection({ loader: glob({ pattern: ['index.md', 'api/**/*.md'], base: '.', generateId }), schema: docsSchema() }),
};
