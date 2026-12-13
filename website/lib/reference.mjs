import { posix } from 'node:path';
import { esc, REPO, docUrl, guideUrl } from './site.mjs';

export const groups = [
  { title:'Get started', slugs:['readme','install','developer_guide','compatibility'] },
  { title:'Language reference', slugs:['spec','grammar','kernel','foundations','trust','design','architecture'] },
  { title:'Project', slugs:['status','roadmap','changelog','ci','security','contributing','code_of_conduct','acknowledgements','agents','license'] },
];
const e=esc;
export function reference(snapshot) {
  const docs = snapshot.docs, bySlug = new Map(docs.map(d=>[d.slug,d])), byPath = new Map(docs.map(d=>[d.path,d]));
  const inventory = new Set(snapshot.inventory);
  const prefixes = new Set();
  for (const path of inventory) { const parts = path.split('/'); for(let i=1;i<parts.length;i++) prefixes.add(parts.slice(0,i).join('/')); }
  const ref = snapshot.commit || snapshot.ref || 'dev';
  const github = (path,kind='blob') => `${REPO}/${kind}/${encodeURIComponent(ref)}/${path.split('/').map(encodeURIComponent).join('/')}`;
  function resolveHref(doc, href) {
    if (!href || href.startsWith('#')) return href;
    if (/^(https?:|mailto:)/i.test(href)) return href;
    if (/^[a-z][a-z0-9+.-]*:|^\/\/|\\|[\x00-\x1f]/i.test(href)) return '#';
    const hash=href.indexOf('#'), fragment=hash>=0?href.slice(hash):'', file=hash>=0?href.slice(0,hash):href;
    let decoded;try{decoded=decodeURIComponent(file);}catch{return '#';}
    if (!decoded || /[\\\x00-\x1f]/.test(decoded)) return '#';
    const path = posix.normalize(decoded.startsWith('/')?decoded.slice(1):posix.join(posix.dirname(doc.path),decoded)).replace(/\/$/,'');
    if (path==='..'||path.startsWith('../')) return '#';
    const target=byPath.get(path)||byPath.get(`${path}/README.md`);
    return target ? docUrl(target)+fragment : github(path,prefixes.has(path)?'tree':'blob')+fragment;
  }
  const nav = active => `<aside class="docnav"><a class="navheading" href="/docs/">Documentation</a><a class="handbook-navlink" href="/docs/language/">Language handbook →</a>${groups.map(g=>`<div><h3>${e(g.title)}</h3>${g.slugs.map(s=>bySlug.get(s)).filter(Boolean).map(d=>`<a href="${docUrl(d)}"${active===d.slug?' aria-current="page"':''}>${e(d.title)}</a>`).join('')}</div>`).join('')}<a href="/rfcs/">All RFCs →</a><a href="/search/">Search reference →</a><small>${snapshot.commit?'Source '+e(snapshot.commit.slice(0,12)):'Preview snapshot'}</small></aside>`;
  const card = d => `<a class="doccard" href="${docUrl(d)}"><strong>${e(d.title)} ↗</strong><small>${e(d.description)}</small></a>`;
  const provenance = snapshot.commit ? `${docs.length} documents · source commit <a href="${REPO}/commit/${e(snapshot.commit)}">${e(snapshot.commit.slice(0,12))}</a> · ${e(snapshot.commitDate?.slice(0,10))}` : 'Preview summaries only. Read the upstream repository for normative text.';
  const docsIndex = () => {
    const known = new Set(groups.flatMap(g=>g.slugs));
    const other=docs.filter(d=>!known.has(d.slug)&&!d.rfc);
    return `<div class="wrap doclayout">${nav()}<div class="docmain"><div class="eyebrow">REFERENCE / DOCUMENTATION</div><h1>Language documentation</h1><p class="lead">Read the language, compiler and assurance model from the original project documentation.</p><p class="fine">${provenance}</p><div class="handbook-intro"><strong>New to C++L?</strong><span>Explore individual language constructs, code examples and interactive exercises before reading the formal specification.</span><a class="button primary" href="/docs/language/">Open language handbook →</a></div>${groups.map(g=>`<section class="docgroup"><h2>${e(g.title)}</h2><div class="docgrid">${g.slugs.map(s=>bySlug.get(s)).filter(Boolean).map(card).join('')}</div></section>`).join('')}<section class="docgroup"><h2>RFCs</h2><p>Design proposals and accepted changes are kept separately from current implementation coverage.</p><a class="button" href="/rfcs/">Browse RFC archive →</a></section>${other.length?`<section class="docgroup"><h2>Additional repository documents</h2><div class="docgrid">${other.map(card).join('')}</div></section>`:''}</div></div>`;
  };
  const rfcIndex = () => {
    const rfcs=docs.filter(d=>d.rfc).sort((a,b)=>a.path.localeCompare(b.path));
    return `<div class="wrap section"><div class="eyebrow">LANGUAGE DESIGN / RFCs</div><h1 class="page-title">Design in the open.</h1><p class="lead">Explore the proposals that define how C++L evolves. An accepted RFC is not necessarily implemented in a released compiler.</p><p class="fine">${rfcs.length} indexed RFC files · ${e(snapshot.commit?.slice(0,12)||'preview')}</p><div class="rfc-list">${rfcs.map(d=>`<a class="rfcrow" href="${docUrl(d)}"><div><strong>${e(d.title)}</strong><small>${e(d.path)}</small></div><span class="pill">${e(d.status||'See document')} →</span></a>`).join('')}</div></div>`;
  };
  const document = (d,render) => {
    const html=render(/^#\s/m.test(d.text)?d.text:`# ${d.title}\n\n${d.text}`,{resolveHref:href=>resolveHref(d,href)});
    const headings=[...html.matchAll(/<h([23]) id="([^"<>]+)">([\s\S]*?)<\/h\1>/g)];
    const toc=headings.length?`<details class="reference-toc"><summary>On this page (${headings.length} sections)</summary><nav aria-label="On this page">${headings.map(h=>`<a class="toc-level-${h[1]}" href="#${h[2]}">${h[3].replace(/<[^>]*>/g,'')}</a>`).join('')}</nav></details>`:'';
    return `<div class="wrap doclayout">${nav(d.slug)}<article class="docmain markdown"><div class="breadcrumb"><a href="/docs/">Docs</a> / ${d.rfc?'<a href="/rfcs/">RFCs</a>':e(posix.dirname(d.path)==='.'?'Project':posix.dirname(d.path))}</div><div class="docmeta"><a href="${e(github(d.path))}">View original ↗</a><a href="${e(github(d.path))}?plain=1">Source ↗</a><span>${e(snapshot.commit?.slice(0,12)||'preview')}</span></div>${toc}${html}<div class="docend"><a href="${e(github(d.path))}">Read original formatting on GitHub ↗</a><a href="/docs/">All documentation →</a></div></article></div>`;
  };
  const status = () => `<div class="wrap section narrow"><div class="eyebrow">PROJECT / STATUS</div><h1 class="page-title">Know exactly what is proven.</h1><div class="notice"><strong>Experimental language.</strong> Check the imported implementation status and release records for exact supported features. A proposal or formal model is not a release guarantee.</div><p>Verified C++L targets a defined subset; ordinary C++ outside it is not automatically verified.</p><h2>Assurance vocabulary</h2><div class="rfc-list">${[['PROVEN','Evidence accepted within the stated trust closure.'],['TRUSTED','An explicit premise accepted without a proof.'],['RUNTIME-CHECKED','A concrete value or path established by a runtime check.'],['UNSAFE','A region where stronger guarantees are not claimed.'],['UNVERIFIED','No verification claim established.'],['UNRESOLVED','Required evidence has not been discharged.']].map(([s,t])=>`<div class="rfcrow"><code>${s}</code><span>${t}</span></div>`).join('')}</div><h2>What you still trust</h2><p>The proof kernel, translation from C++ semantics, toolchain and relevant imported contracts, trusted premises and runtime validations. A formal model is not by itself a proof that every line of the implementation is correct.</p><div class="actions"><a class="button primary" href="/docs/status/">Implementation matrix</a><a class="button" href="/docs/trust/">Trust model</a><a class="button" href="/docs/roadmap/">Roadmap</a><a class="button" href="${REPO}/releases">Releases ↗</a></div><p class="fine">${provenance}</p></div>`;
  return {bySlug, resolveHref, docsIndex, rfcIndex, document, status};
}
export function guidePages(guides, bySlug, render) {
  const categories=[...new Set(guides.map(g=>g.category))];
  const feature=g=>`<a class="feature" href="${guideUrl(g)}"><h3>${e(g.title)}</h3><p>${e(g.description)}</p><span class="textlink">Read guide →</span></a>`;
  return {
    index: `<div class="wrap section"><div class="eyebrow">LEARN / FIELD GUIDE</div><h1 class="page-title">Understand C++L, one idea at a time.</h1><p class="lead">Practical explanations for C++ developers. These are educational guides, not normative specifications. Check the upstream reference for release-specific coverage.</p>${categories.map(c=>`<section class="docgroup"><h2>${e(c)}</h2><div class="three">${guides.filter(g=>g.category===c).map(feature).join('')}</div></section>`).join('')}</div>`,
    blog: `<div class="wrap section narrow"><div class="eyebrow">PROJECT / WRITING</div><h1 class="page-title">Notes from the proof boundary.</h1><div class="stack"><a class="feature" href="/docs/changelog/"><h2>Release history</h2><p>Upstream changes and release notes, at the imported revision.</p></a>${guides.map(feature).join('')}</div></div>`,
    guide: g=>`<article class="wrap section narrow markdown"><div class="breadcrumb"><a href="/guides/">Guides</a> / ${e(g.category)}</div><h1>${e(g.title)}</h1><p class="lead">${e(g.description)}</p>${render(g.body)}<h2>Authoritative references</h2><ul>${g.refs.map(s=>{const d=bySlug.get(s);return `<li><a href="${d?docUrl(d):'/docs/'}">${e(d?.title||s)}</a></li>`;}).join('')}</ul><h2>Continue learning</h2><ul>${guides.filter(x=>x.slug!==g.slug&&x.category===g.category).slice(0,3).map(x=>`<li><a href="${guideUrl(x)}">${e(x.title)}</a></li>`).join('')}</ul><a class="button" href="/guides/">All guides →</a></article>`
  };
}
