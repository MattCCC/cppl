// Differential test of the actual emitted expressions. No solver or evidence.
import {readFileSync} from 'node:fs';
import {strictEqual} from 'node:assert';
import {parse} from '../parse-law.mjs';

const table = readFileSync(0,'utf8').trim().split('\n');
strictEqual(table.length,104);
function value(expr,x,y) {
  if (typeof expr === 'string') return expr==='x'?x:expr==='y'?y:BigInt(expr);
  const [op,a,b,c] = expr, l = value(a,x,y);
  if (op==='@Z') return l;
  if (op==='?') return value(l?b:c,x,y);
  if (op==='&&') return l && value(b,x,y);
  const r=value(b,x,y);
  switch(op) {
    case '+':return l+r;
    case '-':return l-r;
    case '*':return l*r;
    case '/':return l/r;
    case '%':return l%r;
    case '<':return l<r;
    case '==':return l===r;
    default:throw Error(op);
  }
}
function narrow(type,x) {
  return (type.startsWith('U')?BigInt.asUintN:BigInt.asIntN)(Number(type.split('Int')[1]),x);
}
const operations = {
  Add:(x,y)=>x+y, Sub:(x,y)=>x-y, Mul:(x,y)=>x*y,
  Div:(x,y)=>y===0n?0n:x/y, Mod:(x,y)=>y===0n?x:x%y,
};
let cases=0;
for(const row of table) {
  const [type,op,...tokens]=row.split(' ');
  const {goal}=parse(`law math_test(@Z x, @Z y) proves (${tokens.join(' ')});`);
  const points=new Set(Array.from({length:256},(_,i)=>narrow(type,BigInt(i))));
  for(const n of [7n,8n,15n,16n,31n,32n,63n,64n])
    for(const delta of [-1n,0n,1n])
      for(const sign of [-1n,1n]) points.add(narrow(type,sign*(1n<<n)+delta));
  for(const x of points) {
    for(const y of operations[op]?points:[0n]) {
      const expected=operations[op]?narrow(type,operations[op](x,y)):narrow(op,x);
      strictEqual(value(goal,x,y),expected,`${type} ${op} ${x} ${y}`);
      cases++;
    }
  }
}
console.log(`${cases} fixed-width checks passed`);
