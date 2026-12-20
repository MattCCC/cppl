// Check the native proof side tables against D1. No C++L proof statuses
// are assigned here. In particular closure flags are provenance, not rules.
import {createReadStream,readFileSync,createWriteStream} from 'node:fs';
import {createGunzip} from 'node:zlib';
import {createInterface} from 'node:readline';
import {join} from 'node:path';
import {finished} from 'node:stream/promises';
import {once} from 'node:events';
import {bindDetails} from './details.mjs';

const [input,archive,dest]=process.argv.slice(2);
const lines=(path,gzip=false)=>{
  const file=createReadStream(path);
  const bytes=gzip?file.pipe(createGunzip()):file;
  return createInterface({input:bytes,crlfDelay:Infinity})[Symbol.asyncIterator]();
};
const summary=createWriteStream(dest,{flags:'wx'});
const flags=new Map([['propext',1],['Classical.choice',2],['Quot.sound',4],
 ['funext',8],['Set.ext',16],['Classical.em',32],['Classical.byContradiction',32]]);
const graph=new Map();
const roots=[];
function ref(id){
  if(!graph.has(id))graph.set(id,{parents:[],mask:flags.get(id)??0});
  return graph.get(id);
}
function register(name,kind,deps,root){
  const node=ref(name);
  if(node.kind)throw Error('duplicate '+name);
  node.kind=kind;
  if(kind==='axiom'&&!['propext','Classical.choice','Quot.sound'].includes(name))throw Error('unexpected axiom '+name);
  for(const d of deps)ref(d).parents.push(node);
  if(root)roots.push(name);
}
function arity(k){
  if(k==='p'||k==='l'||k==='a')return 2;
  if(k==='d')return 3;
  if(k==='r')return 1;
  if('cvnsu'.includes(k)&&k.length===1)return 0;
  throw Error('term opcode '+k);
}
function parse(text){
  const nodes=text.split(' ');
  for(let i=0;i<nodes.length;i++){
    const n=nodes[i].split(','), k=n[0], count=arity(k);
    if(k==='c'?n.length<2:n.length!==({l:5,p:5,d:6,r:4,a:3}[k]??2))throw Error('term shape');
    for(let j=n.length-count;j<n.length;j++){
      const v=Number(n[j]);
      if(!Number.isSafeInteger(v)||v<0||v>=i||String(v)!==n[j])throw Error('cyclic or missing child');
      n[j]=v;
    }
    nodes[i]=n;
  }
  return nodes;
}
function constants(nodes,id){
  const seen=new Set(),deps=new Set(),stack=[id];
  while(stack.length){
    const i=stack.pop();
    if(seen.has(i))continue;
    seen.add(i);
    const n=nodes[i];
    if(n[0]==='c')deps.add(n[1]);
    for(let j=n.length-arity(n[0]);j<n.length;j++)stack.push(n[j]);
  }
  return deps;
}
function same(deps,original){
  const items=original==='-'?[]:original.split(',');
  return items.length===deps.size&&items.every(x=>deps.has(x));
}
function typeMatches(nodes,id,original){
  // Read D1 in prefix order. Metadata can separate adjacent application
  // spines, so consume the exact argument count in the original token.
  const expected=original.split(' '),stack=[id];
  for(const t of expected){
    let i=stack.pop();
    if(i===undefined)return false;
    const n=nodes[i],k=n[0];
    if(k==='a'){
      const count=Number(t.slice(2));
      if(!t.startsWith('a:')||!Number.isSafeInteger(count)||count<=0||count>expected.length)return false;
      for(let j=0;j<count;j++){
        if(nodes[i][0]!=='a')return false;
        stack.push(nodes[i][2]);
        i=nodes[i][1];
      }
      stack.push(i);
      continue;
    }
    const token=k==='c'?'c:'+n[1]+(n.length===2?'':'@['+n.slice(2).join('%2C%20')+']'):
      k==='p'?({e:'p',i:'h',s:'s',j:'j'})[n[1]]+':'+n[2]:
      k==='l'?'l:'+n[2]:k==='r'?'r:'+n[1]+':'+n[2]:k==='s'?'unsupported':k+':'+n[1];
    if(token!==t)return false;
    for(let j=1;j<=arity(k);j++)stack.push(n[n.length-j]);
  }
  return stack.length===0;
}
async function lean(){
  const original=lines(join(input,'math-public.ir'));
  let expected=(await original.next()).value?.split('\t');
  for await(const row of lines(join(archive,'lean.t1.gz'),true)){
    const parts=row.split('\t');
    const [format,source,name,origin,kind,,ty,body,dump]=parts;
    if(format!=='T1'||source!=='lean'||parts.length!==9)throw Error('lean header');
    const nodes=parse(dump);
    if(!nodes[ty]||(body!=='-'&&!nodes[body]))throw Error('bad roots '+name);
    const root=expected?.[2]===name;
    if(root){
      if(kind!=='theorem'||body==='-'||origin!==expected[3])throw Error('origin/body '+name);
      if(!typeMatches(nodes,ty,expected[4]))throw Error('type '+name);
      if(!same(constants(nodes,ty),expected[5])||!same(constants(nodes,body),expected[6]))
        throw Error('dependencies '+name);
      expected=(await original.next()).value?.split('\t');
    }
    register(name,kind,new Set(nodes.filter(n=>n[0]==='c').map(n=>n[1])),root);
  }
  if(expected||roots.length!==279034)throw Error('incomplete Lean closure '+expected?.[2]);
  const queue=[];
  for(const [id,n] of graph){
    if(!n.kind)throw Error('missing dependency '+id);
    if(n.mask)queue.push(n);
  }
  while(queue.length){
    const n=queue.pop();
    for(const parent of n.parents){
      if((parent.mask|n.mask)===parent.mask)continue;
      parent.mask|=n.mask;
      queue.push(parent);
    }
  }
  for(const name of roots)
    if(!summary.write('lean\t'+name+'\tbody\t'+graph.get(name).mask+'\n'))await once(summary,'drain');
  console.log(roots.length+' theorem roots, '+graph.size+' closure records');
}
async function rocq(){
  const original=lines(join(input,'math-boot.ir'));
  const standard=lines(join(input,'math-rocq.ir'));
  let count=0,available=0;
  for await(const row of lines(join(archive,'rocq.t1.gz'),true)){
    const parts=row.split('\t');
    const [format,source,name,,,,,value,slots]=parts;
    if(parts.length!==9||format!=='T1'||source!=='rocq')throw Error('rocq header');
    const d1='D1\t'+parts.slice(1,7).join('\t');
    const lib=name.startsWith('Stdlib.')?'stdlib':'mathcomp';
    if((await original.next()).value!==d1||
       (lib==='stdlib'&&(await standard.next()).value!==d1))throw Error('D1 mismatch '+name);
    if(value!=='-'){
      bindDetails(value,slots?slots.split(' '):[]);
      available++;
    }
    count++;
    if(!summary.write(lib+'\t'+name+'\t'+(value==='-'?'unavailable':'body')+'\tunknown\n'))
      await once(summary,'drain');
  }
  if(!(await original.next()).done||!(await standard.next()).done||count!==17585)throw Error('incomplete Rocq');
  console.log(count+' Rocq and MathComp records, '+available+' available bodies');
}
await rocq();
await lean();
summary.end();
await finished(summary);
