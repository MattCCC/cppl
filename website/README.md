# CPPL official website

Formal verification through mathematics, proofs and laws.
Starting with C++. Built for multiple programming languages.

CPPL is the project and verification platform. C++L (C++ with Laws) is its
C++ language extension and currently its only supported language.

English-only, static-first website for https://cppl-lang.org, built with Node.js
26+ and Git. No Next.js, React, framework, transpiler, bundler, backend, SSR,
hydration or runtime npm dependencies. Browser code is native ES modules.

## Start

From the compiler repository root (the website is a sibling of `docs/`):

```sh
cd website
nvm use 26  # or install Node 26+ using your preferred version manager
npm install --ignore-scripts
npm test
npm run test:integration
npm run dev
```

Open http://127.0.0.1:3000. `dev` builds once and serves locally; rerun the
build after editing content. For repeatable CI/deploys, commit the generated
`package-lock.json`, then use `npm ci --ignore-scripts`. The initial patch pins
both direct dependencies but does not include a lockfile: the npm registry
was inaccessible in the generation environment. Do not invent a lockfile.

Production: `npm run build` → `dist/`. `npm run serve` serves that directory.
`npm run preview:dev` builds only the explicitly non-normative bundled preview
into `dist-preview/`. Preview pages are marked noindex/nofollow and must never
be deployed. Production never falls back to the preview.

## Branch and single source of truth

Apply the additive patch on a branch based on `dev`, not `main`. At the
reviewed `dev` revision `a81844180fbcd80d33f0f70d4816b9df9535dcfb`,
the specification identifies version 1.2.0 and RFCs 0031–0035 are present.
The site intentionally does not label development-only features as released.
The production generator follows the checked-out commit, not a hardcoded
list or version.

Production builds read the documents listed in `scripts/public-files.mjs`
from **committed HEAD** of the parent CPPL checkout. Add new documents,
including RFCs, to that list after review. Local page templates and public
assets also require explicit entries. Build in a clean checkout and deploy
only the fresh `dist/` produced by a successful build.
`CPPL_SOURCE_DIR=/path/to/cppl` selects another checkout;
`CPPL_REF=<commit-or-ref>` selects a different revision. Standalone builds
fetch the public upstream `dev` ref by default. Missing mandatory documents, corrupt content,
duplicate slugs, broken internal route links, invalid UTF-8 and missing RFC
0022 fail the production build. Review `dist/source.json` for revision and
per-document SHA-256 provenance, and `dist/search-index.json` for coverage.
The original license/notice is copied alongside the generated documentation.

For local preview of a new RFC, commit it to your development branch first.
Do not publish private or draft material into the public source checkout:
only listed Markdown is imported for provenance. Only explicitly curated public guides, technical language references and RFCs are indexed; other documents remain in GitHub and have noindex source-link pages.
Hidden directories and the website's own Markdown are excluded. Raw HTML is
escaped, document images are source links rather than external embeds, and
relative Markdown links resolve to generated docs or commit-pinned GitHub
links. This site renders Markdown; the original Git text is authoritative.

## Architecture

- `pages/*.html` — ordinary editable marketing/educational HTML fragments.
- `pages/index.json` — routes, titles and descriptions for those fragments.
- `content/guides.json` — 13 original developer guides, not normative specs.
- `lib/site.mjs` — one HTML layout and SEO metadata.
- `lib/reference.mjs` — documentation, RFCs, status and guide pages.
- `lib/markdown.mjs` — Markdown-it with raw HTML disabled, KaTeX MathML,
  simple C++/C++L lexical highlighting, heading anchors and source links.
  Other code languages remain plain. Unsupported TeX is preserved as text.
- `lib/widgets.mjs` — static lab, quiz and search markup.
- `public/assets/` — CSS and isolated browser ES modules, no client framework.
- `scripts/` — committed Git source import and inventory validation.
- `build.mjs` — production/preview entry point; `serve.mjs` — local HTTP only.

Every page is full HTML, served directly by Cloudflare. No SPA or JS router.
`/docs/spec/` maps to `dist/docs/spec/index.html`.
`/playground/` remains on the main domain. It is an educational simulation,
not a real compiler: no user source is uploaded and no proof is claimed.
Only home, learn, playground and search load executable JS. All other pages
work without JS. Search includes the public editorial guides, handbook, technical reference and RFCs, not raw agent instructions or source-only documents.
No external fonts, analytics or third-party browser requests are required.

The homepage includes the historical MULTOS certification authority case
study (98–99.6% lower defect density compared with published conventional
estimates), with IEEE Spectrum and Royal Society references. This is not a
C++L benchmark or a controlled estimate of its effect. Current implementation
coverage always comes from the source revision, not the marketing examples.

## Cloudflare

### Workers Static Assets (recommended for a new project)

Connect `MattCCC/cppl` to Workers Builds. Choose `website` as production
branch created from `dev` until merged. Keep that branch synchronized with `dev`, or deploy the merged `dev` checkout for a development preview. For a stable public site, deploy the release branch only when its docs are ready. Root directory
`website`, build command `npm run build`, deploy command `npx wrangler deploy`,
Node version 26+ via `NODE_VERSION` or `.node-version`. Wrangler is deployment
tooling, not a site dependency; use an approved pinned CLI version for
repeatable releases. `wrangler.jsonc` has no worker script, only static assets.
Add custom domain `cppl-lang.org` in the Cloudflare dashboard. Ensure the build
environment retains the entire Git checkout, including parent `docs/` and Git
metadata. Commit the lockfile after the first real dependency installation.

Manual deployment from `website/`: `npm run build`, then
`npx wrangler deploy` (authenticated locally). No credentials in the repo.

### Cloudflare Pages (also supported)

Framework preset None, root `website`, build `npm run build`, output `dist`,
`NODE_VERSION=26`. Both options use directory index routing, real HTTP 404,
`_headers` for static security headers, canonical URLs, sitemap and robots.
There is no SPA catch-all. Assets are revalidated rather than immutably cached
under unversioned paths. Do not deploy `dist-preview/`.

## Checks

`npm test` tests example logic, Git import against real fixture commits,
route generation and security/SEO structure using an explicit renderer stub
for dependency-free structural tests. `npm run test:integration` requires
the actual installed Markdown/KaTeX libraries and tests rendered Markdown,
math, links, fences and generated documentation. Run both before publication.
The local server approximates static directory routing, not all Cloudflare
behavior. The full Cloudflare deployment and real browser test should be
validated in a preview deployment.

## Developer handbook and guided playground

`content/language.json` is the single educational catalog used by the static generator, the full-text search index and `/playground/`. Every topic has a stable `/docs/language/<id>/` URL, source fixture provenance, a proof walkthrough, a challenge, limits, and related topics. Some challenges also show deliberately modified code. The source fixture revision is pinned in `lib/language.mjs`; update the pin and recheck all excerpts when refreshing the catalog. The imported upstream specification and RFCs remain normative.

The playground links directly to individual lessons (`/playground/#let`, `/playground/#ghost`, etc.). The code and challenge answers are present in static HTML; a small native module enables step-by-step navigation and copying. These are guided examples, not compiler execution or a proof certificate. The original three slider-based examples are unchanged. No new dependencies are required.

Run `npm test` and `npm run test:integration` after editing a topic, then build from a complete `dev` checkout and verify the site on a phone-sized viewport. The source snapshot importer continues to use the chosen Git commit; instructional examples have their own explicit source revision.

## Public editorial documentation

`content/docs/*.md` contains the 14 human-readable pages in Get started and Project. Edit these Markdown files rather than changing the upstream compiler documentation for presentation. Each page keeps its existing URL and links to the exact upstream document at the imported revision. The approved document snapshot remains complete and its hashes remain unchanged. `lib/human-docs.mjs` lists the editorial routes and their last reviewed source revision. When the language or release changes, review the guides against the new source, then update that revision. Do not silently interpret an accepted RFC as implemented.

Formal language references and RFCs retain their original text. Other repository documents (including `docs/agent/`, agent rules and engineering/tool internals) are not copied as prose into public pages or the public search index. Existing source-only routes show a link to GitHub and are marked noindex. `/docs/repository-sources/` provides a noindex inventory of approved sources. Technical links to rewritten documents go directly to the original source so section anchors remain meaningful. Legal and security summaries are expressly subordinate to their authoritative source.

### Guided learning and quick reference

The human-friendly learning path is generated from `content/learning/index.json`
and the Markdown file named by each entry's `id`. Course entries become
`/learn/<id>/`, while entries marked `kind: "resource"` become `/docs/<id>/`.
Every course entry links to the existing language-handbook topics and matching
playground exercises. Add the source material and update the catalog together;
there is no separate runtime routing configuration. The generator validates the
linked topic IDs and includes public content in the search index and sitemap.

The handbook (`content/language.json`) remains the one catalog for language
examples and their corresponding lessons. Use fixture excerpts from a known
revision and explicitly identify teaching variants, source status and limitations.
Do not imply that the browser compiles C++L. The new reading module enhances
editorial pages with copy and heading navigation; all prose, code and exercises
remain available without it. The focused playground retains all lesson anchors,
and offers all lessons in the no-script fallback. Search supports category scope,
shareable query URLs, and keyboard navigation. It does not call a search API.
