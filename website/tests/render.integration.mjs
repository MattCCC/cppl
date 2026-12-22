import {test} from 'node:test';
import assert from 'node:assert/strict';
import {createMarkdownRenderer,headingId} from '../lib/markdown.mjs';
const render=createMarkdownRenderer();
test('Markdown, tables, links and repeated headings',()=>{const h=render('# Hello World\n\n# Hello World\n\n| A | B |\n|---|---|\n| 1 | 2 |\n\n[Spec](SPEC.md)',{resolveHref:s=>s==='SPEC.md'?'/docs/spec/':s});assert.ok(h.includes('id="hello-world"'));assert.ok(h.includes('id="hello-world-1"'));assert.ok(h.includes('<table>'));assert.ok(h.includes('href="/docs/spec/"'));});
test('inline and display math produce native MathML',()=>{const h=render('For $x^2$ and \\(y+1\\).\n\n$$\n\\frac{a}{b}\n$$\n\n```math\na+b\n```');assert.equal((h.match(/<math\b/g)||[]).length,4);assert.ok(h.includes('<mfrac>'));});
test('code remains literal; raw HTML and unsafe links are not executable',()=>{const h=render('`$x$`\n\n```cpp\nint x = 1; // <script>\n```\n\n<script>alert(1)</script>\n\n[bad](javascript:alert(1))');assert.ok(h.includes('<code>$x$</code>'));assert.ok(h.includes('hljs-keyword'));assert.ok(!h.includes('<script>'));assert.ok(!h.includes('href="javascript:'));});
test('unsupported math retains source text',()=>{assert.ok(render('$$\\nonsensecommand$$').includes('math-error'));});
test('image is a link, never an unsolicited remote request',()=>{const h=render('![alt](https://example.com/image.png)');assert.ok(!h.includes('<img'));assert.ok(h.includes('https://example.com/image.png'));});
test('handbook proof constructs receive syntax highlighting, without interpreting the code',()=>{const h=render('```cpp\nghost unsigned bound = n;\nlet h : @Z(x) == @Z(x) = { refl; }\n```');for(const word of ['ghost','let','@Z','refl'])assert.ok(h.includes(`class="hljs-keyword">${word}</span>`));});


test('editorial Markdown renders semantic headings, code and local learning links',async()=>{
  const { readFile } = await import('node:fs/promises');
  const install=render(await readFile(new URL('../content/docs/install.md',import.meta.url),'utf8'));
  assert.ok(install.includes('<h1 id="install-cppl">Install CPPL</h1>'));
  assert.ok(install.includes('href="/docs/developer_guide/"'));
  assert.ok(install.includes('<table>'));assert.ok(install.includes('class="hljs-keyword">verified</span>'));
  const guide=render(await readFile(new URL('../content/docs/developer_guide.md',import.meta.url),'utf8'));
  assert.ok(guide.includes('href="/playground/#expects"'));assert.ok(guide.includes('href="/docs/language/ghost/"'));
});

test('course Markdown includes readable headings, fenced code and local guide links',async()=>{
  const {readFile}=await import('node:fs/promises');
  const h=render(await readFile(new URL('../content/learning/first-project.md',import.meta.url),'utf8'));
  assert.ok(h.includes('href="/docs/install/"'));assert.ok(h.includes('id="choose-a-small-property"'));assert.ok(h.includes('class="hljs-keyword">verified</span>'));
});
