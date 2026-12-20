import { readdir } from 'node:fs/promises';
import { readSiteFile as readFile } from './inputs.mjs';
import { esc } from './site.mjs';
import { languageUrl, lessonUrl, EXAMPLE_REVISION } from './language.mjs';
const root=new URL('../content/learning/',import.meta.url);
const e=esc;
export const moduleUrl=m=>`/${m.kind==='resource'?'docs':'learn'}/${m.id}/`;
export async function learningPages(features,render){
  const catalog=JSON.parse(await readFile(new URL('index.json',root),'utf8'));
  const markdownFiles=(await readdir(root)).filter(name=>name.endsWith('.md')).sort();
  if(JSON.stringify(markdownFiles)!==JSON.stringify(catalog.map(m=>`${m.id}.md`).sort()))throw Error('Learning Markdown inventory mismatch');
  const known=new Map(features.map(f=>[f.id,f]));
  const seen=new Set();
  const entries=await Promise.all(catalog.map(async m=>{
    if(!/^[a-z][a-z0-9-]+$/.test(m.id)||seen.has(m.id)||!m.title||!m.description||!m.track||!Array.isArray(m.topics)||!m.topics.length||!m.topics.every(t=>known.has(t)))throw Error(`Invalid learning module: ${m.id}`);
    seen.add(m.id);
    const body=await readFile(new URL(`${m.id}.md`,root),'utf8');
    if(body.length<200||!/^## /m.test(body))throw Error(`Missing learning material: ${m.id}`);
    return {...m,body};
  }));
  const modules=entries.filter(m=>m.kind!=='resource'),resources=entries.filter(m=>m.kind==='resource');
  const tracks=[...new Set(modules.map(m=>m.track))];
  const cards=(track)=>modules.filter(m=>m.track===track).map(m=>`<a class="course-card" href="${moduleUrl(m)}"><span class="course-number">${String(modules.indexOf(m)+1).padStart(2,'0')}</span><div><h3>${e(m.title)}</h3><p>${e(m.description)}</p><small>${m.topics.length} related language topics</small></div><span aria-hidden="true">↗</span></a>`).join('');
  const nav=active=>{
    const topics=tracks.map(t=>`<h3>${e(t)}</h3>${modules.filter(m=>m.track===t).map(m=>`<a href="${moduleUrl(m)}"${m.id===active?' aria-current="page"':''}>${e(m.title)}</a>`).join('')}`).join('');
    const quick=`<h3>Quick reference</h3>${resources.map(m=>`<a href="${moduleUrl(m)}"${m.id===active?' aria-current="page"':''}>${e(m.title)}</a>`).join('')}<a href="/playground/">Playground</a>`;
    return `<aside class="docnav course-nav"><a class="navheading" href="/docs/">Documentation</a><a href="/learn/path/"${active?'':' aria-current="page"'}>Learning path</a><a href="/docs/language/">Language handbook</a><div class="reference-nav-desktop">${topics}${quick}</div><details class="reference-nav-mobile"><summary>Browse course and reference</summary>${topics}${quick}</details></aside>`;
  };
  const index=`<div class="wrap doclayout">${nav()}<div class="docmain"><div class="eyebrow">LEARN / GUIDED PATH</div><h1>From C++ to provable C++.</h1><p class="lead">${modules.length} hands-on modules, organized around real engineering decisions. Learn the concepts, inspect the examples and practice in the playground.</p><div class="course-summary"><div><strong>${modules.length}</strong><small>Learning modules</small></div><div><strong>${features.length}</strong><small>Language topics</small></div><div><strong>${tracks.length}</strong><small>Learning stages</small></div></div><div class="actions"><a class="button primary" href="${moduleUrl(modules[0])}">Start the first module →</a><a class="button" href="/docs/language/">Browse language topics</a></div>${tracks.map((t,i)=>`<section class="docgroup"><div class="eyebrow">PART ${String(i+1).padStart(2,'0')}</div><h2>${e(t)}</h2><div class="course-list">${cards(t)}</div></section>`).join('')}<section class="docgroup"><h2>Quick reference</h2><div class="docgrid">${resources.map(m=>`<a class="doccard" href="${moduleUrl(m)}"><strong>${e(m.title)} ↗</strong><small>${e(m.description)}</small></a>`).join('')}</div></section><p class="fine">Examples reviewed against <a href="https://github.com/MattCCC/cppl/commit/${EXAMPLE_REVISION}">the development snapshot</a>. See the current implementation status for release-specific coverage. Exercises are educational, not live verification.</p></div></div>`;
  const page=m=>{if(m.kind==='resource')return `<div class="wrap doclayout course-layout">${nav(m.id)}<article class="docmain markdown human-doc"><div class="breadcrumb"><a href="/docs/">Docs</a> / Quick reference</div><div class="eyebrow">QUICK REFERENCE</div><h1>${e(m.title)}</h1><p class="lead">${e(m.description)}</p>${render(m.body)}<p class="fine">Educational summary. Use the <a href="/docs/spec/">normative specification</a> for exact semantics and <a href="/docs/status/">implementation status</a> for coverage.</p></article></div>`;const i=modules.indexOf(m),previous=modules[i-1],next=modules[i+1];return `<div class="wrap doclayout course-layout">${nav(m.id)}<article class="docmain markdown human-doc"><div class="breadcrumb"><a href="/learn/path/">Learning path</a> / ${e(m.track)}</div><div class="course-progress" aria-label="Module ${i+1} of ${modules.length}">${modules.map((x,j)=>`<a href="${moduleUrl(x)}" title="${e(x.title)}" aria-label="Module ${j+1}: ${e(x.title)}"${j===i?' aria-current="step"':''}></a>`).join('')}</div><div class="eyebrow">MODULE ${String(i+1).padStart(2,'0')} / ${modules.length}</div><h1>${e(m.title)}</h1><p class="lead">${e(m.description)}</p>${render(m.body)}<h2>Practice the language</h2><div class="practice-list">${m.topics.map(id=>{const f=known.get(id);return `<div><a href="${languageUrl(f)}">${e(f.title)}</a><a href="${lessonUrl(f)}">Try exercise ↗</a></div>`;}).join('')}</div><aside class="source-note"><strong>About these examples</strong><p>Learning material, not normative specification. Examples were reviewed against the development snapshot; the site does not run the compiler. See <a href="/docs/status/">implementation status</a> for current support.</p></aside><nav class="topic-pagination" aria-label="Adjacent modules">${previous?`<a href="${moduleUrl(previous)}"><small>← Previous</small><strong>${e(previous.title)}</strong></a>`:'<a href="/learn/path/"><small>← Back</small><strong>Learning path</strong></a>'}${next?`<a href="${moduleUrl(next)}"><small>Next →</small><strong>${e(next.title)}</strong></a>`:'<a href="/docs/language/"><small>Keep learning →</small><strong>Language handbook</strong></a>'}</nav></article></div>`;};
  return {modules,resources,entries,index,page};
}
