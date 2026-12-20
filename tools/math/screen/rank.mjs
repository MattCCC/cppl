// Conservative prioritization AFTER shortlist and replay. Carrier erasure
// and Boolean simplifications below only deprioritize variants. They
// must never produce a replacement statement or a proof dependency.
import { readFileSync } from 'node:fs';
import { parse } from '../parse-law.mjs';

const [render,shortlist,results,review] = process.argv.slice(2);
const rows = path => readFileSync(path,'utf8').trimEnd().split('\n').filter(Boolean).map(s => s.split('\t'));
const chosen = new Set(rows(shortlist).map(([s,id]) => s+'\t'+id));
const sampled = new Map(rows(results).map(([s,id,status]) => [s+'\t'+id,status]));
const seen = new Map();
const comm = new Set(['==','!=','+','*','&&','||','max','min','&','|','^']);
const reverse = new Map([['>','<'],['>=','<=']]);
const complement = new Map([['==','!='],['!=','=='],['<','>='],['<=','>']]);
const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function normalize(t) {
  if (!Array.isArray(t)) return t;
  let [op,...terms] = t;
  let [a,b,c] = terms.map(normalize);
  if (reverse.has(op)) return [reverse.get(op),b,a];
  if (op === '@Z' || op === '@N') return a;
  if (op === '!') {
    if (a[0] === '!') return a[1];
    if (a === 'true' || a === 'false') return a === 'true' ? 'false' : 'true';
    if (complement.has(a[0])) return normalize([complement.get(a[0]),a[1],a[2]]);
  }
  if (op === '&&' && a[0] === '->' && b[0] === '->' &&
      equal(a[1],b[2]) && equal(a[2],b[1])) return normalize(['==',a[1],a[2]]);
  if (op === '==' || op === '!=') {
    if (a === 'true' || a === 'false') [a,b] = [b,a];
    if (b === 'true' || b === 'false') return (op === '==') === (b === 'true') ? a : normalize(['!',a]);
  }
  if (op === '?' && ['<','<='].includes(a[0])) {
    if (equal(a[1],b) && equal(a[2],c)) return ['min',b,c];
    if (equal(a[1],c) && equal(a[2],b)) return ['max',b,c];
  }
  if (op === '?' && equal(b,c)) return b;
  if (op === '->' && a === 'true') return b;
  if (op === '->' && (a === 'false' || b === 'true')) return 'true';
  if (['==','<=','->'].includes(op) && equal(a,b)) return 'true';
  if (op === '!=' && equal(a,b)) return 'false';
  const unit = {'+':'0','*':'1','&&':'true','||':'false'}[op];
  if (unit && (a === unit || b === unit)) return a === unit ? b : a;
  if (op === '-' && b === '0') return a;
  if (op === '*' && (a === '0' || b === '0')) return '0';
  if (op === '&&' && (a === 'false' || b === 'false')) return 'false';
  if (op === '||' && (a === 'true' || b === 'true')) return 'true';
  return [op,...[a,b,c].slice(0,terms.length)];
}
function key(t,vars) {
  if (!Array.isArray(t)) return vars.get(t) ?? t;
  const [op,...args] = t;
  const parts = args.map(a => key(a,vars));
  if (comm.has(op)) parts.sort();
  return op+'('+parts.join(',')+')';
}
function* orders(vars) {
  if (!vars.length) {yield [];return;}
  for (const v of vars) for (const rest of orders(vars.filter(x => x !== v))) yield [v,...rest];
}
function inspect(id,law,published) {
  const {types,statement,goal} = parse(law);
  if (types.size > 5 || [...types.values()].some(t => !['@N','@Z','bool'].includes(t))) return 'domain';
  const s = normalize(statement), g = normalize(goal);
  const vars = [...types.keys()];
  let signature;
  for (const order of orders(vars)) {
    const k = key(s,new Map(order.map((v,i) => [v,(types.get(v)==='bool'?'b':'n')+i])));
    if (!signature || k < signature) signature = k;
  }
  if (!published) {
    if (seen.has(signature)) return 'similar\t'+seen.get(signature);
    const plain = key(g,new Map());
    if (!Array.isArray(g) || s === 'true' || (s[0] === '->' && equal(s[1],g))) return 'projection';
    if (g.length === 3 && ['==','<=','->'].includes(g[0]) &&
        key(g[1],new Map()) === key(g[2],new Map())) return 'projection';
    if (vars.length < 2 && !/[?%*/]|min\(|max\(/.test(plain)) return 'small';
    if (!/[?%*+/&|]|min\(|max\(|-\(/.test(plain) && !plain.includes('->(')) return 'order';
    if (/^(Pos|Fin|List|Finset)\.|\.unfold_|\.rewrite_|\.ext_(Lean|Mathlib)/.test(id)) return 'specialization';
  }
  seen.set(signature,id);
  return 'review';
}
for (const view of ['original','translated']) {
  for (const [id,law] of rows(render+'/'+view)) inspect(id,law,true);
}
for (const [source,id,law] of rows(review)) {
  const k = source+'\t'+id;
  if (!chosen.delete(k)) continue;
  const status = sampled.get(k);
  if (!status) throw Error('missing diagnostic '+id);
  console.log(k+'\t'+(status === 'sampled' ? inspect(id,law,false) : status));
}
if (chosen.size) throw Error('stale shortlist');
