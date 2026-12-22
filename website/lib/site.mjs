export const SITE = 'https://cppl-lang.org';
export const REPO = 'https://github.com/MattCCC/cppl';
export const TITLE = 'CPPL - Formal verification through mathematics, proofs and laws';
export const DESCRIPTION = 'Formal verification through mathematics, proofs and laws. CPPL starts with C++L (C++ with Laws), which adds machine-checkable contracts, proofs and explicit trust boundaries to supported C++, with proof erasure before native compilation.';
export const esc = value => String(value ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
export const jsonScript = value => JSON.stringify(value).replace(/</g, '\\u003c').replace(/>/g, '\\u003e').replace(/&/g, '\\u0026');
export const docUrl = d => '/docs/' + d.slug.split('/').map(encodeURIComponent).join('/') + '/';
export const guideUrl = g => `/guides/${encodeURIComponent(g.slug)}/`;
const links = [['/learn/','Learn'],['/guides/','Guides'],['/docs/','Docs'],['/rfcs/','RFCs'],['/playground/','Playground'],['/status/','Status']];
const nav = path => links.map(([href,name]) => `<a href="${href}"${(path===href||href!=='/'&&path.startsWith(href))?' aria-current="page"':''}>${name}</a>`).join('\n');
export function layout({route,title,description=DESCRIPTION,body,preview=false,noindex=false,scripts=[],article=false}) {
  const fullTitle = route==='/' ? TITLE : `${title} | CPPL`;
  const canonical = SITE + route;
  const robots = preview ? 'noindex, nofollow' : noindex ? 'noindex, follow' : 'index, follow';
  const schema = route==='/' ? {'@context':'https://schema.org','@type':'SoftwareSourceCode',name:'CPPL',description:DESCRIPTION,url:SITE,programmingLanguage:'C++L',isAccessibleForFree:true,license:'https://www.apache.org/licenses/LICENSE-2.0',codeRepository:REPO} : article ? {'@context':'https://schema.org','@type':'Article',headline:title,description,mainEntityOfPage:canonical,inLanguage:'en'} : null;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(fullTitle)}</title>
<meta name="description" content="${esc(description)}">
<meta name="robots" content="${robots}">
<link rel="canonical" href="${esc(canonical)}">
<meta property="og:site_name" content="CPPL">
<meta property="og:type" content="${article?'article':'website'}">
<meta property="og:title" content="${esc(fullTitle)}">
<meta property="og:description" content="${esc(description)}">
<meta property="og:url" content="${esc(canonical)}">
<meta property="og:image" content="${SITE}/og.png">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="${esc(fullTitle)}">
<meta name="twitter:description" content="${esc(description)}">
<meta name="twitter:image" content="${SITE}/og.png">
<link rel="icon" href="/icon.svg" type="image/svg+xml">
<link rel="stylesheet" href="/assets/site.css">
${schema?`<script type="application/ld+json">${jsonScript(schema)}</script>`:''}
${scripts.map(name=>`<script type="module" src="/assets/${name}.mjs"></script>`).join('\n')}
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="header"><div class="nav wrap">
<a href="/" class="brand" aria-label="CPPL home"><span class="mark">C<span>PP</span>L</span><span class="brandname">Formal verification</span></a>
<nav aria-label="Main navigation" class="navlinks">${nav(route)}</nav>
<div class="navright"><a href="/search/" aria-label="Search documentation" class="iconlink">⌕ <span>Search</span></a><a class="github" href="${REPO}">GitHub ↗</a></div>
<details class="mobile"><summary>Menu</summary><nav aria-label="Mobile navigation">${nav(route)}<a href="/search/">Search</a><a href="${REPO}">GitHub ↗</a></nav></details>
</div></header>
<main id="main">${preview?'<div class="wrap notice">Local preview only — documentation is incomplete and non-normative. Do not deploy this build.</div>':''}
${body}
</main>
<footer class="footer wrap"><div><a href="/" class="mark">C<span>PP</span>L</a><p>Formal verification through mathematics, proofs and laws.<br>Starting with C++. Built for multiple programming languages.</p><small>Independent open-source project. Experimental. C++L, its C++ language extension, is the only supported language today.</small></div><div class="footerlinks">${[['use-cases','Use cases'],['faq','FAQ'],['compare','Compare'],['benchmarks','Benchmarks'],['research','Research'],['blog','Blog'],['community','Community'],['docs/security','Security']].map(([p,t])=>`<a href="/${p}/">${t}</a>`).join('')}<a href="/docs/license/">Apache-2.0 ↗</a></div></footer>
</body>
</html>\n`;
}
