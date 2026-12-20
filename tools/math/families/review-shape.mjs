// Diagnostic normal forms for collection views. These expressions are never
// emitted as laws. The kernel always checks the unsimplified declaration.
const key = JSON.stringify;
const is = (term, op) => Array.isArray(term) && term[0] === op;
const same = (l, r) => key(l) === key(r);
const swap = new Set(['==', '!=', '+', '*', '&&', '||']);
const truth = b => b ? 'true' : 'false';

function conjunctions(t) {
  return is(t, '&&') ? [...conjunctions(t[1]), ...conjunctions(t[2])] : [t];
}

// A quantified statement may also occur with its outermost variable exposed
// as an extra law parameter. Recognize such an instance without moving any
// binder in the translated declaration.
function instanceOf(hypothesis, target, types) {
  if (same(hypothesis, target)) return true;
  if (!Array.isArray(hypothesis) || !/^forall(@[NZ]|bool)$/.test(hypothesis[0])) return false;
  const sort = hypothesis[0].slice(6);
  function open(t, v) {
    if (Array.isArray(t)) return t.map(x => open(x, v));
    if (t === '#bound0') return v;
    return /^#bound[0-9]+$/.test(t) ? '#bound' + (Number(t.slice(6)) - 1) : t;
  }
  for (const [v, type] of types)
    if (type === sort && same(open(hypothesis[1], v), target)) return true;
  return false;
}

export function collectionShape({statement, goal, types}) {
  const hypotheses = statement === goal ? [] : conjunctions(statement[1]);
  // Use only unconditional equalities of natural indices and lengths.
  // Leave element equalities and proof-dependent choices alone.
  const substitutions = new Map();
  function root(t) {
    while (substitutions.has(key(t))) t = substitutions.get(key(t));
    return t;
  }
  const rank = t => is(t,'size') ? 0 : types.get(t) === '@N' ? 1 : 2;
  for (const h of hypotheses) {
    if (!is(h,'==')) continue;
    const a = root(h[1]), b = root(h[2]);
    if (rank(a) === 2 || rank(b) === 2 || same(a,b) || (is(a,'size') && is(b,'size'))) continue;
    if (rank(a) <= rank(b)) substitutions.set(key(b), a);
    else substitutions.set(key(a), b);
  }

  function simplify(t) {
    t = root(t);
    if (!Array.isArray(t)) return t;
    let [op,...parts] = t;
    let [a,b,c] = parts.map(simplify);
    if (op === '@N' && /^\d+$/.test(a)) return a;
    if (op === '!' && (a === 'true' || a === 'false')) return truth(a === 'false');
    if (op === '!' && is(a, '!')) return a[1];
    if (/^(forall|exists)/.test(op) && (a === 'true' || a === 'false')) return a;
    if (parts.length === 1) return [op,a];
    if (op === '?') {
      if (a === 'true' || same(b,c)) return b;
      if (a === 'false') return c;
      if (b === 'true' && c === 'false') return a;
      return [op,a,b,c];
    }
    if (/^\d{1,6}$/.test(a) && /^\d{1,6}$/.test(b)) {
      if (op === '<') return truth(Number(a) < Number(b));
      if (op === '<=') return truth(Number(a) <= Number(b));
      if (op === '==') return truth(a === b);
      if (op === '!=') return truth(a !== b);
    }
    if (op === '->') {
      if (same(a,b) || a === 'false' || b === 'true') return 'true';
      if (a === 'true') return b;
    }
    if (same(a,b)) {
      if (op === '&&' || op === '||') return a;
      if (['==','<=','>='].includes(op)) return 'true';
      if (['!=','<','>'].includes(op)) return 'false';
    }
    if (op === '&&' || op === '||') {
      const identity = truth(op === '&&'), absorbing = truth(op === '||');
      if (a === identity) return b;
      if (b === identity) return a;
      if (a === absorbing || b === absorbing) return absorbing;
    }
    if (op === '+' && a === '0') return b;
    if ((op === '+' || op === '-') && b === '0') return a;
    if (op === '*' && (a === '0' || b === '0')) return '0';
    if (op === '*' && (a === '1' || b === '1')) return a === '1' ? b : a;
    if (swap.has(op) && key(b) < key(a)) [a,b] = [b,a];
    return [op,a,b];
  }
  const result = simplify(goal);
  const premises = hypotheses.map(simplify).filter(p => p !== 'true');
  if (result === 'true' || premises.includes('false') ||
      premises.some(h => instanceOf(h, result, types))) return null;
  const cond = premises.reduce((l,r) => l ? ['&&',l,r] : r, null);
  const shape = cond ? ['->',cond,result] : result;
  const text = key(shape);
  const binders = new Map([...types].filter(([v]) => text.includes(key(v))));
  return {types:binders, statement:shape, goal:result};
}
