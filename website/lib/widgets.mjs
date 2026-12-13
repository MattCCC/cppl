import { esc } from './site.mjs';
import { examples, evaluate, codeFor } from '../public/assets/examples.mjs';
import { states, scenarios } from '../public/assets/quiz-data.mjs';
const e=esc;
export const codeMarkup = code => code.split('\n').map((line,i)=>`<span class="codeline"><span class="lineno" aria-hidden="true">${i+1}</span><span class="${/verified|expects|ensures/.test(line)?'proofline':/return|if/.test(line)?'runline':''}">${e(line||' ')}</span></span>`).join('\n');
export function lab(compact=false) {
  const ex=examples[0], result=evaluate(ex.id,ex.initial,false), id=compact?'hero-input':'lab-input';
  return `<div class="lab" data-lab>
<div class="labtop"><span><i></i> <i></i> <i></i></span><span>proof_lab.cppl</span><span class="lablabel">DEMO</span></div>
${compact?'':`<div class="labchoices" aria-label="Example">${examples.map((x,i)=>`<button type="button" data-example="${x.id}" aria-pressed="${i===0}" disabled>${e(x.title)}</button>`).join('')}</div>`}
<div class="labtabs"><button type="button" data-action="buggy" aria-pressed="true" disabled>Buggy</button><button type="button" data-action="corrected" aria-pressed="false" disabled>Corrected</button><span class="push"></span><button type="button" data-action="erase" aria-pressed="false" disabled>Erase proofs</button></div>
<div class="codebox"><button class="copy" type="button" data-action="copy" disabled>Copy</button><pre><code data-code>${codeMarkup(codeFor(ex,false))}</code></pre></div>
<div class="labbody"><div class="labresult" aria-live="polite"><span class="bad" data-condition>● Sample violates condition</span><span class="mono" data-result>result = ${result.result}</span></div>
<label class="sliderlabel" for="${id}" data-label>${ex.param} = <strong>${ex.initial}</strong></label><input id="${id}" data-input type="range" min="${ex.min}" max="${ex.max}" value="${ex.initial}" disabled>
<div class="explain"><strong data-explain-title>Counterexample</strong><p data-explain>${e(ex.counter)}</p></div><p class="fine" data-note>Educational simulation, not a C++L compiler or proof certificate.</p><noscript><p>Enable JavaScript to experiment. The example and counterexample above are still readable.</p></noscript></div></div>`;
}
export function quiz(){return `<section class="doccard quiz" id="assurance-quiz" data-quiz><div class="eyebrow">INTERACTIVE / ASSURANCE</div><h2>Can you classify the evidence?</h2><p class="fine" data-progress>Question 1 of ${scenarios.length}</p><p data-question>${e(scenarios[0][0])}</p><div class="quizchoices">${states.map(s=>`<button type="button" class="button" data-answer="${s}" disabled>${s}</button>`).join('')}</div><p role="status" data-feedback hidden></p><button class="button primary" type="button" data-next hidden>Next →</button><noscript><p>Enable JavaScript to take the quiz, or <a href="/docs/trust/">read the trust guide</a>.</p></noscript></section>`;}
export function search(){return `<label for="search" class="fine">Search titles, RFC numbers and document text</label><input id="search" class="searchinput" type="search" autocomplete="off" placeholder="Try: proof, memory, 0022…" disabled><p aria-live="polite" class="fine" id="search-status">Loading search index…</p><div class="rfc-list" id="search-results"></div><noscript><p>Enable JavaScript to search, or browse <a href="/docs/">all documentation</a> and <a href="/rfcs/">RFCs</a>.</p></noscript>`;}
