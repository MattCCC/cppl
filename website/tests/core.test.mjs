import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, writeFileSync, rmSync, readFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { execFileSync } from 'node:child_process';
import { examples, evaluate, codeFor } from '../public/assets/examples.mjs';
import { rankSearch, searchExcerpt } from '../public/assets/search-core.mjs';
import { scenarios, states } from '../public/assets/quiz-data.mjs';
import { makeDoc, selected, slugFor, verifySnapshot, REQUIRED } from '../scripts/docs-utils.mjs';
import { importSource } from '../scripts/source.mjs';
import { generate } from '../lib/generate.mjs';
import { esc, layout } from '../lib/site.mjs';
import { reference } from '../lib/reference.mjs';
import { HUMAN_SLUGS, loadHumanDocs, isPublic, REVIEWED_REVISION } from '../lib/human-docs.mjs';

const fixturePaths=[...REQUIRED,'docs/rfcs/0022-v1-verified-subset.md','docs/rfcs/0031-memory-safety-profile.md','docs/rfcs/0035-nullable-capabilities.md','docs/rfcs/README.md','docs/agent/README.md','tools/README.md','docs/local/notes.md','docs/rfcs/draft.md','src/a.cpp','website/README.md','.agents/hidden.md'];
function fixture(){return {mode:'upstream',repo:'https://github.com/MattCCC/cppl',ref:'dev',commit:'a'.repeat(40),commitDate:'2026-12-13T00:00:00Z',inventory:fixturePaths,docs:fixturePaths.filter(selected).map(p=>makeDoc(p,`# ${p}\n\nFixture file.\n`))};}
const modules=JSON.parse(readFileSync(new URL('../content/learning/index.json',import.meta.url)));
const topics=JSON.parse(readFileSync(new URL('../content/language.json',import.meta.url)));
const stub=s=>`<pre><code>${esc(s)}</code></pre>`; // structural tests only; never used by build.mjs
const read=(dir,p)=>readFileSync(join(dir,p),'utf8');
for(const e of examples){
  test(`${e.id}: corrected demo satisfies all slider values`,()=>{for(let x=e.min;x<=e.max;x++)assert.deepEqual([evaluate(e.id,x,true).defined,evaluate(e.id,x,true).holds],[true,true]);});
  test(`${e.id}: broken demo has counterexample`,()=>assert.equal(evaluate(e.id,e.initial,false).holds,false));
  test(`${e.id}: illustrative erasure retains runtime statements`,()=>{const c=codeFor(e,true,true);assert.ok(c.startsWith(e.signature));assert.ok(!/verified|expects|ensures/.test(c));assert.ok(c.includes(e.fixed.split('\n')[0]));});
}
test('demo rejects invalid inputs',()=>{for(const x of [-1,1.5,NaN,Infinity,21])assert.throws(()=>evaluate('clamp',x,true));assert.throws(()=>evaluate('unknown',1,true));});
test('search matches all terms and prefers titles',()=>{const a={heading:'proof kernel',body:'evidence'},b={heading:'compiler',body:'proof kernel evidence'};assert.deepEqual(rankSearch([b,a],'proof kernel').map(x=>x.d),[a,b]);assert.equal(rankSearch([a,b],'proof absent').length,0);});
test('quiz covers all six states',()=>assert.deepEqual(new Set(scenarios.map(s=>s[1])),new Set(states)));
test('snapshot integrity and complete inventory',()=>{assert.equal(verifySnapshot(fixture()),true);const s=fixture();s.docs.pop();assert.throws(()=>verifySnapshot(s),/inventory mismatch/);});
test('snapshot fails closed on preview, corruption, duplicate routes',()=>{const s=fixture();assert.throws(()=>verifySnapshot({...s,mode:'preview'}),/Full upstream/);s.docs[0].text+='changed';assert.throws(()=>verifySnapshot(s),/Corrupt/);const t=fixture();t.docs.push(t.docs[0]);assert.throws(()=>verifySnapshot(t),/Duplicate/);});
test('route mapping and public selection',()=>{assert.equal(slugFor('docs/SPEC.md'),'spec');assert.equal(slugFor('docs/rfcs/0035-nullable-capabilities.md'),'rfcs/0035-nullable-capabilities');assert.equal(slugFor('tools/README.md'),'repository/tools/readme');assert.notEqual(slugFor('docs/README.md'),slugFor('README.md'));assert.equal(selected('website/README.md'),false);assert.equal(selected('docs/.hidden/a.md'),false);});
test('dev and checked-out HEAD imports are immutable and include new RFCs',()=>{const root=mkdtempSync(join(tmpdir(),'cppl-web-git-'));try{const git=(...args)=>execFileSync('git',args,{cwd:root,stdio:'pipe'}).toString().trim();git('init','-b','main');git('config','user.email','fixture@example.invalid');git('config','user.name','Fixture');git('config','commit.gpgSign','false');for(const p of fixturePaths.filter(p=>!p.includes('0035'))){const file=join(root,p);mkdirSync(dirname(file),{recursive:true});writeFileSync(file,`# ${p}\n\nMain fixture.\n`);}git('add','.');git('commit','-m','Initial');const main=git('rev-parse','HEAD');git('switch','-c','dev');writeFileSync(join(root,'docs/SPEC.md'),'# Dev spec 1.2.0\n');writeFileSync(join(root,'docs/rfcs/0035-nullable-capabilities.md'),'# New RFC\n');git('add','.');git('commit','-m','Dev');const dev=git('rev-parse','HEAD');writeFileSync(join(root,'docs/SPEC.md'),'# Uncommitted text\n');const local=importSource({cwd:join(root,'website'),env:{}});assert.throws(()=>importSource({cwd:root,env:{CPPL_SOURCE_DIR:'docs'}}),/root of a C[+][+]L checkout/);assert.equal(local.snapshot.commit,dev);assert.equal(local.snapshot.ref,'HEAD');assert.ok(local.snapshot.docs.some(d=>d.text.includes('Dev spec 1.2.0')));assert.ok(local.snapshot.docs.some(d=>d.path.includes('0035')));assert.ok(!local.snapshot.docs.some(d=>d.path.startsWith('website/')));assert.ok(local.notices['LICENSE.md']);assert.ok(!local.snapshot.inventory.includes('docs/local/notes.md'));assert.ok(!local.snapshot.docs.some(d=>d.path==='docs/rfcs/draft.md'));const old=importSource({cwd:join(root,'website'),env:{CPPL_REF:'main'}}).snapshot;assert.equal(old.commit,main);assert.ok(!old.docs.some(d=>d.path.includes('0035')));assert.equal(importSource({cwd:root,env:{CPPL_SOURCE_DIR:root,CPPL_REF:'dev'}}).snapshot.commit,dev);}finally{rmSync(root,{recursive:true,force:true});}});
test('relative links map to local docs or immutable source',()=>{const s=fixture(),ref=reference(s),d=s.docs.find(d=>d.path==='docs/SPEC.md');assert.equal(ref.resolveHref(d,'rfcs/0035-nullable-capabilities.md#test'),'/docs/rfcs/0035-nullable-capabilities/#test');assert.equal(ref.resolveHref(d,'../src/a.cpp'),`https://github.com/MattCCC/cppl/blob/${s.commit}/src/a.cpp`);assert.equal(ref.resolveHref(d,'javascript:alert(1)'),'#');assert.equal(ref.resolveHref(d,'../../outside'),'#');});
test('HTML layout escapes metadata and preserves indexable markup',()=>{const h=layout({route:'/test/',title:'<script>',description:'"x"',body:'<h1>Test</h1>'});assert.ok(h.includes('&lt;script&gt;'));assert.ok(h.includes('&quot;x&quot;'));assert.ok(h.includes('https://cppl-lang.org/test/'));assert.ok(!h.includes('type="module"'));});
test('full structural site build includes all routes, content, SEO and dev RFCs',async()=>{const root=mkdtempSync(join(tmpdir(),'cppl-web-out-'));try{const s=fixture(),output=join(root,'dist');const result=await generate({snapshot:s,render:stub,output,notices:{'LICENSE.md':Buffer.from('Fixture license')}});assert.equal(result.documents,s.docs.length);assert.equal(result.pages,s.docs.length+13+15+2+topics.length+modules.length+1);const home=read(output,'index.html');assert.ok(home.includes('98–99.6%'));assert.ok(home.includes('not a controlled experiment or a C++L benchmark'));assert.ok(home.includes('https://spectrum.ieee.org/the-exterminators'));assert.ok(home.includes('https://doi.org/10.1098/rsta.2015.0402'));assert.equal(Number(((1-.04/10)*100).toFixed(1)),99.6);assert.equal((1-.04/2)*100,98);assert.ok(read(output,'playground/index.html').includes('not an online compiler'));assert.ok(read(output,'docs/rfcs/0035-nullable-capabilities/index.html').includes('0035'));assert.ok(!read(output,'docs/spec/index.html').includes('type="module"'));assert.ok(read(output,'sitemap.xml').includes('/docs/rfcs/0035-nullable-capabilities/'));assert.ok(!read(output,'sitemap.xml').includes('/search/'));assert.ok(read(output,'robots.txt').includes('Sitemap:'));assert.ok(read(output,'404.html').includes('noindex'));assert.ok(read(output,'_headers').includes('Content-Security-Policy'));assert.equal(JSON.parse(read(output,'source.json')).commit,s.commit);assert.equal(JSON.parse(read(output,'search-index.json')).length,s.docs.filter(d=>isPublic(d,new Map(HUMAN_SLUGS.map(s=>[s,true])))).length+13+topics.length+modules.length);assert.equal(read(output,'upstream-LICENSE.md'),'Fixture license');const incomplete=fixture();incomplete.docs.pop();await assert.rejects(generate({snapshot:incomplete,render:stub,output}),/inventory mismatch/);assert.equal(read(output,'index.html'),home);}finally{rmSync(root,{recursive:true,force:true});}});
test('preview cannot be indexed or used as production',async()=>{const root=mkdtempSync(join(tmpdir(),'cppl-web-preview-'));try{const snapshot=JSON.parse(readFileSync(new URL('../content/preview.json',import.meta.url)));await assert.rejects(generate({snapshot,render:stub,output:join(root,'prod')}));const output=join(root,'preview');await generate({snapshot,render:stub,preview:true,output});assert.ok(read(output,'index.html').includes('noindex, nofollow'));assert.ok(read(output,'robots.txt').includes('Disallow: /'));assert.ok(!read(output,'sitemap.xml').includes('<loc>'));}finally{rmSync(root,{recursive:true,force:true});}});

test('handbook topic catalog has valid provenance, links and challenge variants',()=>{
  const ids=new Set(topics.map(t=>t.id));assert.equal(ids.size,topics.length);
  for(const id of ['let','ghost','verified','law','proof','type','validate','invariant','decreases','old','nullable-capabilities'])assert.ok(ids.has(id));
  for(const t of topics){assert.ok(t.steps.length>=3);assert.ok(t.related.every(id=>ids.has(id)));assert.match(t.fixture,/^[a-z_]+\.cpp$/);assert.ok(t.code.trim());if(t.variant)assert.notEqual(t.code,t.variant);}
  assert.match(topics.find(t=>t.id==='let').variant,/let z/);assert.doesNotMatch(topics.find(t=>t.id==='let').variant,/exact h;/);
  assert.match(topics.find(t=>t.id==='ghost').variant,/while \(i < bound\)/);
});
test('every language topic is discoverable, indexable, and has a playground anchor',async()=>{
  const root=mkdtempSync(join(tmpdir(),'cppl-handbook-'));
  try {
    const output=join(root,'dist');await generate({snapshot:fixture(),render:stub,output});
    const lab=read(output,'playground/index.html'),index=read(output,'docs/language/index.html'),site=read(output,'sitemap.xml'),search=JSON.parse(read(output,'search-index.json'));
    const htmlIds=[...lab.matchAll(/\bid="([^"]+)"/g)].map(m=>m[1]);assert.equal(new Set(htmlIds).size,htmlIds.length);
    for(const t of topics){const url=`/docs/language/${t.id}/`,page=read(output,`${url.slice(1)}index.html`);
      assert.ok(index.includes(`href="${url}"`));assert.ok(lab.includes(`id="${t.id}" data-lesson`));assert.ok(page.includes(`href="/playground/#${t.id}"`));assert.ok(lab.includes(`href="${url}"`));assert.ok(site.includes(url));assert.ok(search.some(x=>x.url===url));assert.ok(page.includes('/tests/fixtures/'+t.fixture));assert.ok(page.includes('/assets/reading.mjs'));assert.ok(page.includes('Reveal explanation'));
      if(t.variant)assert.ok(page.includes('Show changed code'));
    }
    assert.ok(lab.includes('/assets/feature-lab.mjs'));assert.ok(read(output,'index.html').includes('98–99.6%'));
    assert.ok(read(output,'docs/index.html').includes('/docs/language/'));
  } finally {rmSync(root,{recursive:true,force:true});}
});
test('reference table of contents links to rendered heading ids',()=>{
  const s=fixture(),ref=reference(s),d=s.docs.find(d=>d.slug==='spec');
  const html=ref.document(d,()=>'<h1 id="top">Spec</h1><h2 id="contracts">Contracts &amp; rules</h2><h3 id="proof">Proof <code>let</code></h3>');
  assert.ok(html.includes('On this page (2 sections)'));assert.ok(html.includes('href="#contracts"'));assert.ok(html.includes('href="#proof">Proof let</a>'));
});


test('editorial pages use their own Markdown, preserving immutable upstream inventory',async()=>{
  const s=fixture(), before=JSON.stringify(s), human=await loadHumanDocs(s);
  assert.equal(human.size,14);assert.deepEqual([...human.keys()],HUMAN_SLUGS);
  assert.equal(JSON.stringify(s),before);assert.equal(verifySnapshot(s),true);
  for(const [slug,guide] of human){const source=s.docs.find(d=>d.slug===slug);assert.equal(guide.path,source.path);assert.notEqual(guide.text,source.text);assert.ok(guide.text.startsWith('# '));}
  assert.equal(human.get('agents').title,'Working with AI and automation');
  const ref=reference(s,human), spec=s.docs.find(d=>d.slug==='spec');
  assert.equal(ref.resolveHref(spec,'STATUS.md#specific-rule'),`https://github.com/MattCCC/cppl/blob/${s.commit}/docs/STATUS.md#specific-rule`);
  assert.equal(ref.resolveHref(spec,'agent/README.md'),`https://github.com/MattCCC/cppl/blob/${s.commit}/docs/agent/README.md`);
  const incomplete=fixture();incomplete.docs=incomplete.docs.filter(d=>d.slug!=='install');await assert.rejects(loadHumanDocs(incomplete),/Missing authoritative source/);
});
test('public pages, metadata, source-only routes and search respect the editorial boundary',async()=>{
  const root=mkdtempSync(join(tmpdir(),'cppl-human-docs-'));
  try {
    const s=fixture(),output=join(root,'dist'), marker='UNIQUE_INTERNAL_AGENT_INSTRUCTION that must never appear in public HTML metadata';
    const agent=s.docs.find(d=>d.slug==='agent/readme');Object.assign(agent,makeDoc(agent.path,`# Agent guide\n\n${marker}\n`));
    const raw=s.docs.find(d=>d.slug==='agents');Object.assign(raw,makeDoc(raw.path,`# AGENTS.md\n\n${marker}\n`));
    const human=await loadHumanDocs(s);await generate({snapshot:s,render:stub,output});
    const index=read(output,'docs/index.html'), search=JSON.parse(read(output,'search-index.json')), sitemap=read(output,'sitemap.xml'), provenance=JSON.parse(read(output,'source.json'));
    for(const [slug,guide] of human){const url=`/docs/${slug}/`,page=read(output,`${url.slice(1)}index.html`), hit=search.find(x=>x.url===url);assert.ok(page.includes(esc(guide.title)));assert.ok(page.includes(`https://github.com/MattCCC/cppl/blob/${s.commit}/${guide.path}`));assert.ok(page.includes(REVIEWED_REVISION));assert.equal(hit.text,guide.text);assert.equal(hit.title,guide.title);assert.ok(sitemap.includes(url));assert.ok(!page.includes(marker));}
    assert.ok(!index.includes('Agent guide'));assert.ok(!index.includes('AGENTS.md'));
    assert.ok(index.includes('Working with AI and automation'));assert.ok(index.includes('/docs/repository-sources/'));
    const rawRoute=read(output,'docs/agent/readme/index.html');assert.ok(rawRoute.includes('noindex, follow'));assert.ok(!rawRoute.includes(marker));assert.ok(!sitemap.includes('/docs/agent/readme/'));assert.ok(!search.some(x=>x.url==='/docs/agent/readme/'||x.text.includes(marker)));
    assert.ok(read(output,'docs/repository-sources/index.html').includes('docs/agent/README.md'));assert.ok(!sitemap.includes('/docs/repository-sources/'));
    assert.equal(provenance.documents.length,s.docs.length);assert.equal(provenance.editorial.slugs.length,14);assert.ok(provenance.documents.some(x=>x.sha256===agent.sha256));
    assert.equal(search.find(x=>x.url==='/docs/spec/').text,s.docs.find(d=>d.slug==='spec').text);
  }finally{rmSync(root,{recursive:true,force:true});}
});


test('editorial Markdown links point to existing routes and playground lessons',async()=>{
  const s=fixture(), human=await loadHumanDocs(s), known=new Set([...s.docs.map(d=>`/docs/${d.slug}/`),...topics.map(t=>`/docs/language/${t.id}/`),'/docs/','/docs/language/','/rfcs/','/research/','/playground/']);
  for(const guide of human.values())for(const match of guide.text.matchAll(/\]\((\/[^)]+)\)/g)){
    const [route,anchor]=match[1].split('#');assert.ok(known.has(route),`${guide.slug}: ${route}`);
    if(anchor){assert.equal(route,'/playground/');assert.ok(topics.some(t=>t.id===anchor));}
  }
});

test('learning paths contain real content, valid topic links and navigable modules',async()=>{
  const root=mkdtempSync(join(tmpdir(),'cppl-course-'));
  try{const output=join(root,'dist');await generate({snapshot:fixture(),render:stub,output});const search=JSON.parse(read(output,'search-index.json')),site=read(output,'sitemap.xml'),index=read(output,'learn/path/index.html');
    const known=new Set(topics.map(t=>t.id));assert.equal(modules.filter(m=>m.kind!=='resource').length,8);assert.equal(modules.filter(m=>m.kind==='resource').length,2);assert.equal(topics.length,44);
    for(const m of modules){const url=`/${m.kind==='resource'?'docs':'learn'}/${m.id}/`,page=read(output,`${url.slice(1)}index.html`),body=readFileSync(new URL(`../content/learning/${m.id}.md`,import.meta.url),'utf8');assert.ok(body.length>1000);assert.ok(index.includes(url));assert.ok(site.includes(url));assert.ok(page.includes('/assets/reading.mjs'));assert.ok(search.some(x=>x.url===url&&x.kind==='learning'));for(const id of m.topics){assert.ok(known.has(id));if(m.kind!=='resource'){assert.ok(page.includes(`/playground/#${id}`));assert.ok(page.includes(`/docs/language/${id}/`));}}}
    assert.ok(read(output,'docs/index.html').includes('/learn/path/'));assert.ok(read(output,'playground/index.html').includes('id="lesson-picker"'));
  }finally{rmSync(root,{recursive:true,force:true});}
});
test('search ranks exact language constructs, filters scope, and produces bounded plain text excerpts',()=>{
  const lang={title:'let — intermediate proof evidence',heading:'let — intermediate proof evidence',text:'Proof only',kind:'language',keywords:['let']},rfc={title:'RFC 0024',heading:'RFC 0024',text:'a let binding',kind:'rfc'},guide={title:'Proof workflow',heading:'Proof workflow',text:'A let binding',kind:'learning'};
  assert.equal(rankSearch([rfc,guide,lang],'let')[0].d,lang);assert.deepEqual(rankSearch([rfc,guide,lang],'let','rfc').map(x=>x.d),[rfc]);assert.equal(rankSearch([lang],'absent').length,0);const excerpt=searchExcerpt({text:'a '.repeat(200)+'<script> let '+ 'b '.repeat(200)},'let');assert.ok(excerpt.includes('let'));assert.ok(excerpt.length<=182);assert.ok(excerpt.startsWith('…'));
});

test('new Markdown learning content has valid internal links',async()=>{
  const root=mkdtempSync(join(tmpdir(),'cppl-course-links-'));
  try{const output=join(root,'dist');await generate({snapshot:fixture(),render:stub,output});
    for(const m of modules){const source=readFileSync(new URL(`../content/learning/${m.id}.md`,import.meta.url),'utf8');
      for(const match of source.matchAll(/\]\((\/(?!\/)[^\s)]+)\)/g)){const path=match[1].split('#')[0];assert.ok(read(output,`${path.slice(1)}index.html`),`${m.id}: ${path}`);}
    }
  }finally{rmSync(root,{recursive:true,force:true});}
});

test('publication allowlists exclude local material', async () => {
  const { assets, pages } = await import('../scripts/public-files.mjs');
  const { readSiteFile } = await import('../lib/inputs.mjs');
  assert.ok(!assets.includes('.env') && !assets.includes('assets/local.js'));
  assert.ok(!pages.has('../README.md'));
  assert.ok(!selected('skills/cppl-write-code/notes.md'));
  await assert.rejects(readSiteFile(new URL('../../README.md',import.meta.url)), /Invalid site input/);
});
