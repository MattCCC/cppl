// Encode a bounded subset of the rendered syntax. Never emit native
// source from a theorem or use this diagnostic representation for proof.
import { readFileSync, writeFileSync } from 'node:fs';
import { endianness } from 'node:os';
import { parse } from '../parse-law.mjs';

const [input, out, budget = '14'] = process.argv.slice(2);
if (endianness() !== 'LE' || !/^(?:[89]|1[0-8])$/.test(budget)) throw Error('expected LE and 8 through 18 bits');
const ops = ['literal','@Z','@N','bool','+','-','*','/','%','<','<=','>','>=',
             '==','!=','!','&&','||','->','?','castN','castZ'];
const programs = [], manifest = [], seen = new Set();
function encode({types, statement, goal}) {
  const numeric = [...types.values()].filter(t => t !== 'bool').length;
  const booleans = types.size - numeric;
  const width = Math.min(14,Math.floor((Number(budget) - booleans) / Math.max(1,numeric)));
  if (booleans > Number(budget) || (numeric && width < 2)) throw Error('arity');
  const code = new Uint32Array(128);
  const vars = new Map(), memo = new Map();
  let length = 0, shift = 0;
  function emit(op,x=0,y=0,z=0) {
    if (length >= 112) throw Error('size');
    const index = ops.indexOf(op);
    if (index < 0) throw Error('operator');
    code[16+length] = index | (x<<8) | (y<<16) | (z<<24);
    return length++;
  }
  for (const [name,type] of types) {
    if (!['@Z','@N','bool'].includes(type)) throw Error('domain');
    const bits = type === 'bool' ? 1 : width;
    vars.set(name,emit(type,shift,bits));
    shift += bits;
  }
  // CXXTYPE-012. A negative natural difference cannot witness anything.
  // Treat untyped literal-only differences conservatively as partial too.
  function signed(t) {
    if (!Array.isArray(t)) return types.get(t) === '@Z';
    if (t[0] === '@Z') return true;
    if (t[0] === '@N') return false;
    return t.slice(t[0] === '?' ? 2 : 1).some(signed);
  }
  function expr(t) {
    if (vars.has(t)) return vars.get(t);
    const key = JSON.stringify(t);
    if (memo.has(key)) return memo.get(key);
    let id;
    if (typeof t === 'string') {
      const n = t === 'true' ? 1 : t === 'false' ? 0 : Number(t);
      if (!Number.isInteger(n) || n < 0 || n > 32000) throw Error('literal');
      id = emit('literal',n & 255,n >> 8);
    } else {
      const [op,...parts] = t;
      if (op.startsWith('forall') || op.startsWith('exists')) throw Error('quantifier');
      id = emit(op === '@N' ? 'castN' : op === '@Z' ? 'castZ' : op,...parts.map(expr));
      if (op === '-' && !signed(t)) id = emit('castN',id);
    }
    memo.set(key,id);
    return id;
  }
  const premises = [];
  function split(t) {
    if (t[0] === '&&') { split(t[1]); split(t[2]); }
    else premises.push(expr(t));
  }
  if (statement !== goal) split(statement[1]);
  if (premises.length > 12) throw Error('guards');
  code.set(premises,4);
  code[3] = expr(goal);
  code[0] = length;
  code[1] = shift;
  code[2] = premises.length;
  return [code,width,[...types].map(pair => pair.join(':')).join(',')];
}
for (const line of readFileSync(input,'utf8').trimEnd().split('\n')) {
  const [source,id,law,...rest] = line.split('\t');
  const key = [source,id].join('\t');
  if (!id || !source || !law || rest.length || seen.has(key)) throw Error('invalid candidate table');
  seen.add(key);
  try {
    const [code,width,variables] = encode(parse(law));
    manifest.push([key,programs.length,code[1],code[2],width,variables].join('\t'));
    programs.push(Buffer.from(code.buffer));
  } catch (e) {
    manifest.push([key,'-',e.message].join('\t'));
  }
}
writeFileSync(out+'/programs',Buffer.concat(programs));
writeFileSync(out+'/manifest',manifest.join('\n')+'\n');
console.log(programs.length+' of '+seen.size+' declarations encoded');
