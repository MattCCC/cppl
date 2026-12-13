import { createHash } from 'node:crypto';
export const REPO = 'https://github.com/MattCCC/cppl';
export const REQUIRED = ['README.md','LICENSE.md','CHANGELOG.md','SECURITY.md','CONTRIBUTING.md','CODE_OF_CONDUCT.md','ACKNOWLEDGEMENTS.md','AGENTS.md', ...['INSTALL','SPEC','GRAMMAR','DEVELOPER_GUIDE','ARCHITECTURE','DESIGN','FOUNDATIONS','TRUST','COMPATIBILITY','STATUS','ROADMAP','CI','KERNEL'].map(x=>`docs/${x}.md`)];
export const sha = value => createHash('sha256').update(value).digest('hex');
export const selected = path => /\.(?:md|markdown)$/i.test(path) && !path.split('/').some(s=>s.startsWith('.')) && !path.startsWith('website/');
export const slugFor = path => (path==='docs/README.md'?'docs-index.md':path.startsWith('docs/')?path.slice(5):path.includes('/')?'repository/'+path:path).replace(/\.(?:md|markdown)$/i,'').toLowerCase().split('/').map(s=>s.replace(/[^a-z0-9._-]+/g,'-')).join('/');
export function makeDoc(path, text) {
  const slug = slugFor(path);
  if (!slug.split('/').every(s=>s && s!=='.' && s!=='..')) throw Error(`Invalid slug: ${path}`);
  const title = text.match(/^#\s+(.+?)\s*#*\s*$/m)?.[1]?.replace(/`/g,'') || path.split('/').at(-1).replace(/\.\w+$/,'');
  const description = text.split('\n').map(s=>s.trim()).find(s=>s.length>45 && !/^[#`|!<>\[\-*]/.test(s))?.replace(/[`*]/g,'').slice(0,180) || `C++L reference: ${title}`;
  const rfc = /^docs\/rfcs\//i.test(path);
  const status = rfc ? text.match(/^\s*(?:[-*]\s*)?(?:\*\*)?Status(?:\*\*)?\s*:\s*(?:\*\*)?\s*([^\n]+)/im)?.[1]?.replace(/\*/g,'').trim() || null : null;
  return { path, slug, title, description, rfc, status, sha256:sha(text), text };
}
export function verifySnapshot(data) {
  if (!data || !Array.isArray(data.docs) || !Array.isArray(data.inventory)) throw Error('Invalid snapshot schema');
  const seen=new Set(), paths=new Set();
  for(const d of data.docs){if(seen.has(d.slug)||paths.has(d.path)) throw Error(`Duplicate route: ${d.path}`);seen.add(d.slug);paths.add(d.path);if(d.slug!==slugFor(d.path)||sha(d.text)!==d.sha256)throw Error(`Corrupt document: ${d.path}`);}
  if(data.mode!=='upstream' || !/^[a-f0-9]{40,64}$/.test(data.commit||'')) throw Error('Full upstream snapshot not present. Build from a complete upstream Git checkout.');
  const wanted=data.inventory.filter(selected).sort(); const actual=[...paths].sort();
  if(JSON.stringify(wanted)!==JSON.stringify(actual)) throw Error('Markdown inventory mismatch');
  for(const p of REQUIRED) if(!paths.has(p)) throw Error(`Required upstream document missing: ${p}`);
  if(!data.docs.some(d=>d.rfc && /0022/.test(d.path)))throw Error('RFC 0022 missing');
  return true;
}
export function searchIndex(data){return data.docs.map(({slug,title,path,description,text,rfc})=>({slug,title,path,description,text,rfc}));}
