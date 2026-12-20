import { readdir } from 'node:fs/promises';
import { readSiteFile as readFile } from './inputs.mjs';

// Public editorial content is deliberately separate from the immutable Git
// snapshot. Only these explicitly curated pages can replace a source document.
export const groups = [
  { title: 'Get started', slugs: ['readme','install','developer_guide','compatibility'] },
  { title: 'Language reference', slugs: ['spec','grammar','formal_semantics','memory_model','kernel','erasure','foundations','trust','design','architecture'] },
  { title: 'Project', slugs: ['status','roadmap','changelog','ci','security','contributing','code_of_conduct','acknowledgements','agents','license'] },
];
export const HUMAN_SLUGS = [...groups[0].slugs, ...groups[2].slugs];
export const REVIEWED_REVISION = '0c28cf30ab0d17d16acdee4133593ca22720d798';
const technical = new Set(groups[1].slugs);
export const isTechnical = doc => technical.has(doc.slug) || doc.rfc;
export const isPublic = (doc, human) => human.has(doc.slug) || isTechnical(doc);

export async function loadHumanDocs(snapshot, directory = new URL('../content/docs/', import.meta.url)) {
  const expected = HUMAN_SLUGS.map(s => `${s}.md`).sort();
  const files = (await readdir(directory)).filter(s => s.endsWith('.md')).sort();
  if (JSON.stringify(files) !== JSON.stringify(expected)) throw Error('Editorial Markdown inventory mismatch');
  const bySlug = new Map(snapshot.docs.map(d => [d.slug,d]));
  const result = new Map();
  for (const slug of HUMAN_SLUGS) {
    const source = bySlug.get(slug);
    if (!source) throw Error(`Missing authoritative source for editorial page: ${slug}`);
    const text = await readFile(new URL(`${slug}.md`,directory), 'utf8');
    const match = /^# ([^\n]+)\n\n([^\n]+)\n/.exec(text);
    if (!match || !match[2].trim() || text.length < 200) throw Error(`Invalid editorial Markdown: ${slug}`);
    result.set(slug, { slug, title:match[1], description:match[2], text, path:source.path });
  }
  return result;
}
