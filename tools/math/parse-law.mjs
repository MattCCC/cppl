// Parser for restricted, generated laws in offline review tools.
const precedence = new Map([
  ['->'], ['||'], ['&&'], ['|'], ['^'], ['&'], ['==','!='],
  ['<','>','<=','>='], ['<<','>>'], ['+','-'], ['*','/','%']
].flatMap((ops,i) => ops.map(op => [op,i+1])));

export function parse(line) {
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
