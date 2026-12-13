import { readFile, mkdir, writeFile, cp, rm, rename, mkdtemp, readdir, stat } from 'node:fs/promises';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { esc, layout, SITE, docUrl, guideUrl } from './site.mjs';
import { reference, guidePages } from './reference.mjs';
import { languagePages, languageUrl } from './language.mjs';
import { lab, quiz, search } from './widgets.mjs';
import { verifySnapshot } from '../scripts/docs-utils.mjs';
const ROOT=fileURLToPath(new URL('../',import.meta.url));
const readJSON=async p=>JSON.parse(await readFile(p,'utf8'));

// Dependency injection is for tests of the site graph only. The CLI always
// supplies the real Markdown renderer and requires a complete Git snapshot.
export async function generate({ snapshot, notices={}, render, preview=false, output=join(ROOT,preview?'dist-preview':'dist') }) {
  if(!preview)verifySnapshot(snapshot);
  else if(snapshot.mode!=='preview')throw Error('Preview requires the bundled preview snapshot');
  if(typeof render!=='function')throw Error('Markdown renderer required');
  const guides=await readJSON(join(ROOT,'content/guides.json'));
  const features=await readJSON(join(ROOT,'content/language.json'));
  const staticPages=await readJSON(join(ROOT,'pages/index.json'));
  const ref=reference(snapshot), gp=guidePages(guides,ref.bySlug,render);
  const lp=languagePages(features,ref.bySlug,render);
  const routes=new Map(),add=(route,title,description,body,options={})=>{
    if(!/^\/(?:[a-z0-9._-]+\/)*$/.test(route)||route.split('/').some(s=>s==='.'||s==='..')||routes.has(route))throw Error(`Invalid or duplicate route: ${route}`);
    routes.set(route,{route,title,description,body,preview,...options});
  };
  for(const p of staticPages){
    let body=await readFile(join(ROOT,'pages',p.file),'utf8');
    const scripts=[];
    if(body.includes('<!-- LAB:compact -->')||body.includes('<!-- LAB:full -->')){body=body.replace('<!-- LAB:compact -->',()=>lab(true)).replace('<!-- LAB:full -->',()=>lab(false));scripts.push('lab');}
    if(body.includes('<!-- QUIZ -->')){body=body.replace('<!-- QUIZ -->',()=>quiz());scripts.push('quiz');}
    if(body.includes('<!-- SEARCH -->')){body=body.replace('<!-- SEARCH -->',()=>search());scripts.push('search');}
    if(p.route==='/playground/'){body+=lp.playground();scripts.push('feature-lab');}
    add(p.route,p.title,p.description,body,{scripts,noindex:p.noindex});
  }
  add('/docs/','Language documentation','C++L language specification, grammar, compiler guides, formal foundations and complete repository documentation index.',ref.docsIndex());
  add('/docs/language/','C++L language handbook','Learn C++L constructs through practical examples, proof walkthroughs and exercises.',lp.index);
  for(const f of features)add(languageUrl(f),f.title,f.description,lp.page(f),{article:true});
  add('/rfcs/','RFC archive','Browse C++L language design requests for comments and their recorded status.',ref.rfcIndex());
  add('/status/','Implementation status','Understand C++L implementation coverage, platform support, assurance states and experimental release limitations.',ref.status());
  add('/guides/','C++L developer guides','Practical guides to C++ formal verification, contracts, laws, proofs, arithmetic, trust and adoption.',gp.index);
  add('/blog/','Blog and release notes','Read C++L release notes and technical articles about formal verification.',gp.blog);
  for(const doc of snapshot.docs)add(docUrl(doc),doc.title,doc.description,ref.document(doc,render));
  for(const g of guides)add(guideUrl(g),g.title,g.description,gp.guide(g),{article:true});
  const dest=resolve(output),parent=dirname(dest);await mkdir(parent,{recursive:true});
  const staging=await mkdtemp(join(parent,'.dist-'));
  try {
    await cp(join(ROOT,'public'),staging,{recursive:true});
    for(const page of routes.values()){
      const target=join(staging,page.route.slice(1),'index.html');await mkdir(dirname(target),{recursive:true});await writeFile(target,layout(page));
    }
    await writeFile(join(staging,'404.html'),layout({route:'/404/',title:'Page not found',description:'This page does not exist.',body:await readFile(join(ROOT,'pages/404.html'),'utf8'),preview,noindex:true}));
    const searchIndex=[...snapshot.docs.map(d=>({url:docUrl(d),title:d.title,path:d.path,description:d.description,text:d.text})),...guides.map(g=>({url:guideUrl(g),title:g.title,path:`Guides / ${g.category}`,description:g.description,text:g.body})),...features.map(f=>({url:languageUrl(f),title:f.title,path:`Language / ${f.group}`,description:f.description,text:[f.why,f.code,...f.steps,f.challenge,f.answer,f.limits,...f.keywords].join('\n')}))];
    await writeFile(join(staging,'search-index.json'),JSON.stringify(searchIndex));
    await writeFile(join(staging,'source.json'),JSON.stringify({mode:snapshot.mode,repo:snapshot.repo,ref:snapshot.ref,commit:snapshot.commit,commitDate:snapshot.commitDate,documents:snapshot.docs.map(({path,slug,sha256})=>({path,slug,sha256}))},null,2));
    for(const [name,bytes] of Object.entries(notices)){
      if(!['LICENSE','LICENSE.md','NOTICE','NOTICE.md'].includes(name))throw Error('Invalid notice name');
      await writeFile(join(staging,`upstream-${name}`),bytes);
    }
    await writeFile(join(staging,'sitemap.xml'),`<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${preview?'':[...routes.values()].filter(p=>!p.noindex).map(p=>`  <url><loc>${esc(SITE+p.route)}</loc></url>`).join('\n')}\n</urlset>\n`);
    await writeFile(join(staging,'robots.txt'),preview?'User-agent: *\nDisallow: /\n':`User-agent: *\nAllow: /\nSitemap: ${SITE}/sitemap.xml\n`);
    // Cloudflare has a 20,000-asset free-plan limit and a 25 MiB per-file limit.
    let count=0;async function inspect(dir){for(const item of await readdir(dir,{withFileTypes:true})){const path=join(dir,item.name);if(item.isDirectory())await inspect(path);else{if(!item.isFile())throw Error(`Unexpected asset: ${path}`);count++;if((await stat(path)).size>25*1024*1024)throw Error(`Asset exceeds 25 MiB: ${path}`);}}}
    await inspect(staging);if(count>20000)throw Error(`Asset count exceeds Cloudflare free-plan limit: ${count}`);
    // Fail on broken internal page links, including marketing navigation and docs.
    for(const page of routes.values()){
      const html=layout(page);
      for(const match of html.matchAll(/\bhref="(\/(?!\/)[^"#?]*)(?:[?#][^"]*)?"/g)){
        const path=match[1];if(path.endsWith('/')&&!routes.has(path))throw Error(`Broken link from ${page.route}: ${path}`);
      }
    }
    // Generated output is staged so failed builds cannot publish a partial tree.
    await rm(dest,{recursive:true,force:true});await rename(staging,dest);
    return {pages:routes.size,assets:count,documents:snapshot.docs.length,rfcs:snapshot.docs.filter(d=>d.rfc).length,output:dest};
  }finally{await rm(staging,{recursive:true,force:true});}
}
