// Optional offline review aid. Does not emit proof evidence or edit the library.
// Input: current translated TSV, replay/review. Only parse generated expressions.
import { readFileSync } from 'node:fs';
const [base, review] = process.argv.slice(2);
const lines = path => readFileSync(path, 'utf8').trimEnd().split('\n');
const commutative = new Set(['==', '!=', '+', '*', '&&', '||', '&', '|', '^']);
const seen = new Map(), names = new Set(), counts = new Map();
const record = reason => counts.set(reason, (counts.get(reason) ?? 0) + 1);
const binary = new Set([...commutative, '<', '>', '<=', '>=', '/', '%', '-', '->']);

// Specializing a generic order can make hypotheses impossible or redundant.
// Check small Boolean instances exhaustively as a review filter only.
function boolFilter({types, statement, goal}) {
  const vars = [...types.keys()];
  if (vars.length > 8 || [...types.values()].some(t => t !== 'bool')) return 'domain';
  const env = new Map([['true',true],['false',false]]);
  function value(tree) {
    if (env.has(tree)) return env.get(tree);
    if (!Array.isArray(tree)) throw Error('boolean literal');
    const [op,l,r] = tree;
    const a = value(l);
    if (op === '!') return !a;
    const b = value(r);
    switch (op) {
      case '&&': return a && b;
      case '||': return a || b;
      case '==': return a === b;
      case '!=': return a !== b;
      case '<': return a < b;
      case '>': return a > b;
      case '<=': case '->': return !a || b;
      case '>=': return a || !b;
      case '?': return a ? b : value(tree[3]);
      default: throw Error('boolean operator');
    }
  }
  const split = t => t[0] === '&&' ? [...split(t[1]), ...split(t[2])] : [t];
  const premises = statement === goal ? [] : split(statement[1]);
  const needed = new Set();
  let witnesses = 0;
  for (let i=0; i < 2 ** vars.length; i++) {
    vars.forEach((v,j) => env.set(v,!!(i & (1 << j))));
    const missing = premises.map(value).flatMap((b,j) => b ? [] : [j]);
    if (!missing.length) {
      if (!value(goal)) throw Error('Boolean counterexample');
      witnesses++;
    } else if (missing.length === 1 && !value(goal)) needed.add(missing[0]);
  }
  if (!witnesses) return 'impossible';
  if (witnesses === 1) return 'single-assignment';
  if (needed.size !== premises.length) return 'redundant';
}

function parse(line) {
  const match = /^law math_(\w+)\(([^)]*)\) (?:expects (.*) )?proves (.*);$/.exec(line);
  if (!match) throw Error('syntax');
  const [, name, args, expects, proves] = match;
  const types = new Map(args.split(', ').map(a => a.split(' ').reverse()));
  function tree(s) {
    const bound = [];
    const input = s.match(/@Seq<@[NZ]>|@?[a-zA-Z0-9_]+|<=|>=|==|!=|->|&&|\|\||[^\s]/g);
    let pos = 0;
    function take(expected) {
      if (input[pos++] !== expected) throw Error('delimiter');
    }
    function expr() {
      const t = input[pos++];
      if (t === 'forall' || t === 'exists') {
        take('(');
        const sorts = [];
        do {
          if (sorts.length) take(',');
          const sort = input[pos++], id = input[pos++];
          if (!['@Z','@N','@Seq<@N>','@Seq<@Z>'].includes(sort) || !id || !/^\w+$/.test(id))
            throw Error('quantifier');
          if (types.has(id) || bound.includes(id)) throw Error('shadowing');
          bound.push(id);
          sorts.push(sort);
        } while (input[pos] === ',');
        take(')'); take('{');
        const body = expr();
        take('}');
        bound.length -= sorts.length;
        return [t + sorts.join(','), body];
      }
      if (bound.includes(t)) return '#bound' + bound.indexOf(t);
      if (types.has(t) || ['0','1','2','0u','1u','2u','true','false'].includes(t)) return t;
      if (t === '!' || t === '~' || t === '@Z' || t === '@N') return [t,expr()];
      if (t === 'size') return [t,expr()];
      if (t === 'contains' || t === 'at') {
        take('(');
        const set = expr();
        take(',');
        const item = expr();
        take(')');
        return [t,set,item];
      }
      if (t !== '(') throw Error('token');
      let lhs = expr();
      while (binary.has(input[pos])) {
        const op = input[pos];
        pos++;
        lhs = [op,lhs,expr()];
      }
      if (input[pos] === '?') {
        pos++;
        const yes = expr();
        take(':');
        lhs = ['?',lhs,yes,expr()];
      }
      take(')');
      return lhs;
    }
    const result = expr();
    if (pos !== input.length) throw Error('trailing');
    return result;
  }
  const goal = tree(proves);
  return {name, types, goal, statement: expects ? ['->',tree(expects),goal] : goal};
}

function* permutations(xs) {
  if (xs.length < 2) { yield xs; return; }
  for (const x of xs)
    for (const tail of permutations(xs.filter(y => y !== x))) yield [x, ...tail];
}

function signature({types, statement}) {
  if (types.size > 6) throw Error('arity');
  let best, trivial = false;
  function normalize(t, vars) {
    if (typeof t === 'string') return vars.get(t) ?? t;
    let [op,...terms] = t;
    let a = terms.map(x => normalize(x,vars));
    // Conservative review filter. Typed literals and coerced numerals
    // may name the same constant in an otherwise identical statement.
    if ((op === '@Z' || op === '@N') && /^[012]$/.test(a[0])) return a[0];
    if (op === '->') {
      if (a[0] === a[1]) trivial = true;
      const negated = a[0].startsWith('!( ') ? a[0].slice(3,-1) : '!( ' + a[0] + ')';
      return '||( ' + [negated,a[1]].sort().join(',') + ')';
    }
    if (op === '?' && Array.isArray(terms[0]) &&
        ['<=','>=','<','>'].includes(terms[0][0])) {
      const [cmp,l,r] = terms[0];
      if (normalize(l,vars) === a[1] && normalize(r,vars) === a[2])
        return (cmp.startsWith('<') ? 'min' : 'max') + '(' + a.slice(1).sort().join(',') + ')';
    }
    if (op === '>' || op === '>=') { a.reverse(); op = op.replace('>','<'); }
    if ((op === '<=' && a[0] === '0' && a[1].startsWith('@N')) ||
        (op === '<' && a[1] === '0' && a[0].startsWith('@N'))) trivial = true;
    if (commutative.has(op)) a.sort();
    if (['==','<=','->'].includes(op) && a[0] === a[1]) trivial = true;
    if (op === '!' && a[0].startsWith('!( ')) return a[0].slice(3,-1);
    if (op === '==' && a.includes('true')) return a[1-a.indexOf('true')];
    if (op === '==' && a.includes('false')) return '!( ' + a[1-a.indexOf('false')] + ')';
    if (op === '!=') return '!( ==( ' + a.join(',') + '))';
    return op + '( ' + a.join(',') + ')';
  }
  for (const order of permutations([...types.keys()])) {
    const vars = new Map(order.map((v,i) => [v,types.get(v)+i]));
    const key = normalize(statement,vars);
    if (!best || key < best) best = key;
  }
  return {best,trivial};
}

function inspect(source, id, law, published) {
  let parsed, key;
  try {
    parsed = parse(law);
    key = signature(parsed);
  } catch (e) {
    if (published) throw Error(id + ' ' + e.message);
    return record(e.message);
  }
  if (!published) {
    if (names.has(parsed.name)) return record('published');
    if (key.trivial) return record('reflexive');
    if (seen.has(key.best)) return record('equivalent');
    if (id.startsWith('GenericBool.')) {
      const skip = boolFilter(parsed);
      if (skip) return record(skip);
    }
    const goalText = JSON.stringify(parsed.goal);
    for (const v of parsed.types.keys()) {
      if (goalText.includes(JSON.stringify(v))) continue;
      // Fin n translates to a value with a strict upper bound. The size
      // parameter may occur only there even for useful index operations.
      if (id.startsWith('Fin.') && /^n\d+$/.test(v) && /[?%]/.test(law) &&
          parsed.statement[0] === '->') {
        function boundsUsedIndex(t) {
          if (!Array.isArray(t)) return false;
          if (t[0] === '&&') return boundsUsedIndex(t[1]) || boundsUsedIndex(t[2]);
          return t[0] === '<' && /^i\d+$/.test(t[1]) && goalText.includes(JSON.stringify(t[1])) &&
            JSON.stringify(t[2]).includes(JSON.stringify(v));
        }
        if (boundsUsedIndex(parsed.statement[1])) continue;
      }
      return record('premise-only');
    }
  }
  names.add(parsed.name);
  seen.set(key.best,id);
  const [op,l,r] = parsed.goal;
  if (op === '&&' && l[0] === '->' && r[0] === '->') {
    for (const part of [l,r]) {
      const statement = parsed.goal === parsed.statement ? part : ['->',parsed.statement[1],part];
      seen.set(signature({...parsed,statement}).best,id);
    }
  }
  if (!published) {
    record('review');
    console.log(source+'\t'+id);
  }
}

for (const row of lines(base)) {
  const [id,law] = row.split('\t');
  inspect('',id,law,true);
}
for (const row of lines(review)) {
  const [source,id,law] = row.split('\t');
  inspect(source,id,law,false);
}
console.error(JSON.stringify(Object.fromEntries(counts)));
