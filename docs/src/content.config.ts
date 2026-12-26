import { defineCollection } from 'astro:content';
import { glob } from 'astro/loaders';
import { docsSchema } from '@astrojs/starlight/schema';

export const collections = {
  docs: defineCollection({ loader: glob({ pattern: ['index.md', 'tutorial/**/*.md', 'reference/**/*.md', 'api/**/*.md'], base: '.' }), schema: docsSchema() }),
};
