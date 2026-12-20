// Translation regressions only. No theorem prover is invoked.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {lower} from './law.mjs';
import {emit} from './emit.mjs';
import {surface} from './surface.mjs';
import {slots} from './slots.mjs';

const path=process.argv[2];
const fields=readFileSync(join(path,'original'),'utf8').trimEnd().split('\t');
const [version,source,name,origin,type]=fields;
assert.equal(version,'D1');
assert.equal(fields.length,7);
assert.equal(name,'Nat.add_le_add');
const parse=s=>lower(s,source,origin,'vvvvhh','prop');
const ast=parse(type);
const draft=emit(ast,source,name,origin);
assert.deepEqual(draft.missing,[]);
assert.deepEqual(ast.binders.map(b=>b[0]),['parameter','parameter','parameter','parameter','expects','expects']);
assert.equal(draft.text,readFileSync(join(path,'candidates'),'utf8').trimEnd().split('\t')[2]);
const statement=surface(ast,draft.text.slice(4,draft.text.indexOf('(')));
assert.equal(statement,readFileSync(join(path,'surface'),'utf8').trimEnd().split('\t')[2]);
assert.throws(()=>parse(type+' c:True'),/trailing/);
assert.throws(()=>parse(type.replace(/v:[0-9]+/,'v:12345')),/dangling/);
assert.throws(()=>parse(type.replace('a:4','a:4000')),/short/);
assert.throws(()=>parse(type.replace('a:4','a:-1')),/invalid/);
assert.throws(()=>lower(type,source,origin,'vvvh','prop'),/binder count/);
assert.throws(()=>lower(type,source,origin,'vvvvh?','prop'),/roles/);
for(const [before,after] of [['c:instAddNat','c:Int.instAdd'],['c:instLENat','c:Int.instLEInt'],
  ['c:HAdd.hAdd','c:HDiv.hDiv'],['c:HAdd.hAdd','c:HSub.hSub'],['c:LE.le','c:LT.lt']]){
  const altered=parse(type.replace(before,after));
  const result=emit(altered,source,name,origin);
  assert(result.missing.length>0 && slots(altered,result).length>0,before);
}
const variable=lower('p:x c:Nat d:t c:Nat v:0 l:x c:Nat v:2',source,origin,'v','data');
assert.throws(()=>surface(variable,'bad'),/not a proposition/);
assert.throws(()=>parse('x:unsupported:3 c:Nat'),/short/);
const opaque=lower('x:unsupported:1 v:3','stdlib','opaque','','prop');
assert(opaque.gaps.includes('opaque-scope'));
assert(emit(opaque,'stdlib','test','opaque').missing.length>0);
console.log('Declaration mapping and refusal checks passed');
