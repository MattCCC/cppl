// Optional offline review aid. Does not emit proof evidence or edit the library.
// Input: current translated TSV, replay/review. Only parse generated expressions.
import { readFileSync } from 'node:fs';
import { collectionShape } from './families/review-shape.mjs';
const projected = new Set();
const [base, review, local, audit] = process.argv.slice(2);
const lines = path => {
  const input = readFileSync(path, 'utf8').trimEnd();
  return input ? input.split('\n') : [];
};
const commutative = new Set(['==', '!=', '+', '*', '&&', '||', '&', '|', '^']);
const seen = new Map(), names = new Set(), counts = new Map();
const existing = new Map(), structural = new Map();
const listSources = new Set();
const intervalShapes = new Set();
function listSource(id) {
  if (!id.startsWith('List.') || id.startsWith('List.rocq_')) return '';
  const name = id.slice(5);
  if (name.startsWith('array_nat_')) return 'array_' + name.slice(10);
  if (name.startsWith('natural_'))
    return name.slice(8).replace(/_([dupa])/g, (_, c) => ({d:'.', u:'_', p:"'", a:'@'})[c]);
  if (name.startsWith('qualified_'))
    return name.slice(10).replace(/_([0-9a-f]{2})/g, (_, n) => String.fromCharCode(parseInt(n, 16)));
  return name;
}

const precedence = new Map([
  ['->'], ['||'], ['&&'], ['|'], ['^'], ['&'], ['==','!='],
  ['<','>','<=','>='], ['<<','>>'], ['+','-'], ['*','/','%']
].flatMap((ops,i) => ops.map(op => [op,i+1])));

// Specializing a generic order can make hypotheses impossible or redundant.
// Check small Boolean instances exhaustively as a review filter only.
function boolFilter({types, statement, goal}) {
  const vars = [...types.keys()];
  if (vars.length > 8 || [...types.values()].some(t => t !== 'bool')) return 'domain';
  const env = new Map([['true',true],['false',false]]);
  let depth = 0;
  function value(tree) {
    if (env.has(tree)) return env.get(tree);
    if (!Array.isArray(tree)) throw Error('boolean literal');
    const [op,l,r] = tree;
    if (op === 'forallbool' || op === 'existsbool') {
      const slot = '#bound' + depth++;
      env.set(slot,false);
      const low = value(l);
      env.set(slot,true);
      const high = value(l);
      env.delete(slot);
      depth--;
      return op === 'forallbool' ? low && high : low || high;
    }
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
  const types = new Map();
  for (const arg of args.replace(/, +(?=@[NZ]>)/g, ',').split(', ')) {
    const [ty,id,extra] = arg.split(' ');
    if (!id || extra || types.has(id)) throw Error('parameter');
    types.set(id,ty);
  }
  function tree(s) {
    const bound = [];
    const input = s.match(/Eq<@(?:Seq|Set|Map)<@[NZ](?:, *@[NZ])?>>|@Seq<@[NZ]>|@?[a-zA-Z0-9_]+|<<|>>|<=|>=|==|!=|->|&&|\|\||[^\s]/g);
    let pos = 0;
    function take(expected) {
      if (input[pos++] !== expected) throw Error('delimiter');
    }
    function atom() {
      const t = input[pos++];
      if (t === 'forall' || t === 'exists') {
        take('(');
        const sorts = [];
        do {
          if (sorts.length) take(',');
          const sort = input[pos++], id = input[pos++];
          if (!['@Z','@N','bool','@Seq<@N>','@Seq<@Z>'].includes(sort) || !id || !/^\w+$/.test(id))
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
      if (types.has(t) || /^[0-9]+u?$/.test(t) || t === 'true' || t === 'false') return t;
      if (['!', '~', '@Z', '@N', 'size'].includes(t)) return [t,atom()];
      if (t === 'contains' || t === 'at' || t?.startsWith('Eq<')) {
        take('(');
        const set = expr();
        take(',');
        const item = expr();
        take(')');
        return [t,set,item];
      }
      if (t !== '(') throw Error('token');
      const body = expr();
      take(')');
      return body;
    }
    function expr(min = 0) {
      let lhs = atom();
      while (precedence.get(input[pos]) >= min) {
        const op = input[pos++];
        lhs = [op,lhs,expr(precedence.get(op) + (op === '->' ? 0 : 1))];
      }
      if (min === 0 && input[pos] === '?') {
        pos++;
        const yes = expr();
        take(':');
        lhs = ['?',lhs,yes,expr()];
      }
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

// Compare the MathComp boolean order and the propositional order only
// for mathematical naturals. Keep the actual declarations untouched.
function naturalOrder(statement, goal) {
  const bounds = new Set();
  function collect(t) {
    if (t[0] === '&&') { collect(t[1]); collect(t[2]); }
    if (t[0] === '<=' || t[0] === '<') bounds.add(JSON.stringify([t[1],t[2]]));
  }
  if (statement !== goal && statement[0] === '->') collect(statement[1]);
  function visit(t) {
    if (!Array.isArray(t)) return t;
    const [op,...parts] = t;
    const children = parts.map(visit);
    const [a,b,c] = children;
    if (op === '<=' && a[0] === '+' && a[2] === '1') return ['<',a[1],b];
    if (op === '?' && a[0] === '<' && c[0] === '-' &&
        JSON.stringify(b) === '["@N","0"]' &&
        JSON.stringify(a.slice(1)) === JSON.stringify(c.slice(1)) &&
        bounds.has(JSON.stringify([a[2],a[1]]))) return c;
    if (op === '&&' && a[0] === '->' && b[0] === '->' &&
        JSON.stringify(a.slice(1)) === JSON.stringify([b[2],b[1]]))
      return ['==',a[1],a[2]];
    return [op,...children];
  }
  return visit(statement);
}

// This pass can only withhold candidates from the optional review list.
// Keep published declarations, translated statements and evidence intact.
function scalarShape(statement, goal, domain) {
  const nonzero = new Set();
  const key = t => JSON.stringify(t);
  const literal = t => Array.isArray(t) && t[0] === domain ? t[1] : t;
  function collect(t) {
    if (!Array.isArray(t)) return;
    const [op,l,r] = t;
    if (op === '&&') { collect(l); collect(r); }
    if ((op === '!=' || op === '<') && literal(l) === '0') nonzero.add(key(r));
    if ((op === '!=' || op === '>') && literal(r) === '0') nonzero.add(key(l));
  }
  if (statement !== goal && statement[0] === '->') collect(statement[1]);
  function negate(t) {
    if (t === 'true') return 'false';
    if (t === 'false') return 'true';
    const [op,l,r] = t;
    if (op === '!') return l;
    if (op === '==') return ['!=',l,r];
    if (op === '!=') return ['==',l,r];
    if (op === '<') return ['<=',r,l];
    if (op === '<=') return ['<',r,l];
    return ['!',t];
  }
  function visit(t) {
    if (!Array.isArray(t)) return t;
    const [op,...parts] = t;
    if (op === '?' && ['==','!='].includes(parts[0][0])) {
      const [cmp,x,y] = parts[0];
      const v = literal(y) === '0' ? x : literal(x) === '0' ? y : undefined;
      if (v !== undefined && (nonzero.has(key(v)) || /^[1-9][0-9]*$/.test(literal(v))))
        return visit(parts[cmp === '==' ? 2 : 1]);
    }
    const a = parts.map(visit);
    const [l,r] = a;
    if (op === '>') return ['<',r,l];
    if (op === '>=') return ['<=',r,l];
    if (op === '!') return negate(l);
    if ((op === '==' || op === '!=') && (a.includes('true') || a.includes('false'))) {
      const i = a.findIndex(x => x === 'true' || x === 'false');
      return (a[i] === 'true') === (op === '==') ? a[1-i] : negate(a[1-i]);
    }
    if (op === '&&' && l[0] === '->' && r[0] === '->' &&
        key(l.slice(1)) === key([r[2],r[1]])) return ['==',l[1],l[2]];
    if (op === '||' && (key(l) === key(negate(r)) || key(r) === key(negate(l))))
      return 'true';
    return [op,...a];
  }
  return visit(statement);
}

function signature({types, statement, goal}, strict = false) {
  const carrier = types.values().next().value;
  if (!strict && (carrier === '@N' || carrier === '@Z') && [...types.values()].every(t => t === carrier)) {
    const unconditional = statement === goal;
    statement = scalarShape(statement, goal, carrier);
    if (unconditional) goal = statement;
    if (statement === 'true') return {best:'true', trivial:true};
  }
  if (types.size > 12) throw Error('arity');
  if (!strict && [...types.values()].every(t => t === '@N'))
    statement = naturalOrder(statement, goal);
  let best, trivial = false;
  function normalize(t, vars) {
    if (typeof t === 'string') return vars.get(t) ?? t;
    let [op,...terms] = t;
    let a = terms.map(x => normalize(x,vars));
    if (strict) {
      if (op === '>' || op === '>=') { a.reverse(); op = op.replace('>', '<'); }
      if (commutative.has(op)) a.sort();
      return op + '( ' + a.join(',') + ')';
    }
    // Conservative review filter. Typed literals and coerced numerals
    // may name the same constant in an otherwise identical statement.
    if ((op === '@Z' || op === '@N') && /^[012]$/.test(a[0])) return a[0];
    // Binary positive constructors encode small integers as e.g. 2 * 1.
    // Fold only closed mathematical literals. Never prune unsigned overflow.
    if (['+', '*'].includes(op) && a.every(x => /^[0-9]{1,6}$/.test(x)))
      return String(op === '+' ? Number(a[0]) + Number(a[1]) : Number(a[0]) * Number(a[1]));
    if (op === '?' && a[1] === a[2]) return a[1];
    if (op === '*' && a.includes('1')) return a[1-a.indexOf('1')];
    if (op === '+' && a.includes('0')) return a[1-a.indexOf('0')];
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
  // For larger statements distinguish each remaining variable in turn.
  // Alpha-renaming preserves the multiset of typed probe keys. Explore
  // every tie, and compare only complete bijective labellings. Temporary
  // placeholders can make unrelated terms look equal, so never use their
  // triviality flags. Bound work for highly symmetric expressions.
  let probes = 0;
  function* orders(left, prefix = []) {
    if (left.length <= 1) { yield prefix.concat(left); return; }
    let least, tied = [];
    const vars = new Map(prefix.map((v,i) => [v,types.get(v)+i]));
    for (const v of left) vars.set(v,types.get(v)+'#');
    for (const v of left) {
      if (++probes > 50000) throw Error('arity');
      vars.set(v,types.get(v)+prefix.length);
      const saved = trivial;
      const probe = normalize(statement,vars);
      trivial = saved;
      vars.set(v,types.get(v)+'#');
      if (least === undefined || probe < least) { least = probe; tied = []; }
      if (probe === least) tied.push(v);
    }
    for (const v of tied) yield* orders(left.filter(x => x !== v), prefix.concat(v));
  }
  const keys = [...types.keys()];
  for (const order of types.size > 6 ? orders(keys) : permutations(keys)) {
    const vars = new Map(order.map((v,i) => [v,types.get(v)+i]));
    const key = normalize(statement,vars);
    if (!best || key < best) best = key;
  }
  return {best,trivial};
}

// A count is nonnegative by its type. Empty support also makes a
// pointwise subset implication vacuous. This is a review filter only.
function trivialCountGoal(goal) {
  const zero = x => Array.isArray(x) && x[0] === '@N' && x[1] === '0';
  const [op,l,r] = goal;
  if (op === '<=' && zero(l)) return true;
  if (op === '->' && l[0] === '<' && zero(l[1]) && zero(l[2])) return true;
  if (op === '->' && r[0] === '!' && r[1][0] === '<' &&
      zero(r[1][1]) && zero(r[1][2])) return true;
  return false;
}

function inspect(source, id, law, published) {
  // --decisions is a review report. A signature hit may also be one
  // direction of a biconditional. Never substitute it for proof replay.
  function record(reason, target = '-') {
    counts.set(reason, (counts.get(reason) ?? 0) + 1);
    if (audit === '--decisions') console.log([source,id,reason,target].join('\t'));
  }
  const origin = listSource(id);
  if (published && origin) {
    if (listSources.has(origin)) throw Error('repeated List declaration ' + origin);
    listSources.add(origin);
  }
  let parsed, key, interval, view;
  try {
    parsed = parse(law);
    key = signature(parsed);
    // Review only. Suppress an endpoint rule with the same expression
    // over another carrier. The original domain and guards are never
    // changed for replay, and a saturating predecessor stays distinct.
    if (/^(IntervalInt\.|Generic(Int|Nat)\.ext_(Set|Finset)_d)/.test(id))
      interval = signature(parse(law.replaceAll('@N','@Z'))).best;
  } catch (e) {
    if (published) throw Error(id + ' ' + e.message);
    return record(e.message);
  }
  if (published && audit === '--audit') {
    const shape = signature(parsed,true).best;
    if (structural.has(shape)) console.error('same-form\t'+structural.get(shape)+'\t'+parsed.name);
    else if (existing.has(key.best)) console.error('possible-duplicate\t'+existing.get(key.best)+'\t'+parsed.name);
    else existing.set(key.best,parsed.name);
    structural.set(shape,parsed.name);
  }
  if (!published) {
    if (names.has(parsed.name)) return record('published',id);
    if (origin && listSources.has(origin)) return record('same-source');
    if (interval && intervalShapes.has(interval)) return record('interval-variant');
    if (key.trivial) return record('reflexive');
    if (id.startsWith('List.multiset_') && trivialCountGoal(parsed.goal))
      return record('constant-count');
    if (seen.has(key.best)) return record('equivalent',seen.get(key.best));
    if (/^List\.(multiset|vector)_/.test(id)) {
      const projection = collectionShape(parsed);
      if (!projection) return record('projection');
      const simplified = signature(projection);
      if (simplified.trivial) return record('projection');
      if (seen.has(simplified.best) || projected.has(simplified.best)) return record('same-projection');
      view = simplified.best;
    }
    if (id.startsWith('GenericBool.')) {
      const skip = boolFilter(parsed);
      if (skip) return record(skip);
    }
    const goalText = JSON.stringify(parsed.goal);
    for (const v of parsed.types.keys()) {
      if (goalText.includes(JSON.stringify(v))) continue;
      // An intermediate value can link hypotheses without appearing in
      // the result (transitivity, cancellation, substitution). Membership
      // witnesses likewise justify non-emptiness. Keep these for review.
      if (parsed.statement[0] === '->') {
        const premise = JSON.stringify(parsed.statement[1]);
        if (premise.split(JSON.stringify(v)).length > 2 ||
            (premise.includes(JSON.stringify(v)) && /contains\(|exists \(/.test(law)))
          continue;
      }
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
  if (view) projected.add(view);
  names.add(parsed.name);
  if (interval) intervalShapes.add(interval);
  if (!published && origin) listSources.add(origin);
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
    if (audit !== '--decisions') console.log(source+'\t'+id);
  }
}

if (local) {
  for (const law of lines(local)) inspect('', law.split('(')[0], law, true);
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
