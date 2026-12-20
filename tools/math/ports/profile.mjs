// Count source constructs independently of adapter success. A reference
// counts only when it resolves to an outer hypothesis, not a local index.
import {createReadStream,readFileSync,writeFileSync} from 'node:fs';
import {createGunzip} from 'node:zlib';
import {createInterface} from 'node:readline';
import {join} from 'node:path';

const [run,dest]=process.argv.slice(2);
const nested=new Set(['explicit','implicit','strict','instance','lambda','let']);
function dependency(law){
  if(law.gaps.includes('unsupported'))return 'opaque-scope';
  const ids=new Set();
  for(let i=0;i<law.binders.length;i++)if(law.binders[i][0]==='expects')ids.add(i);
  if(!ids.size)return;
  // Domains of outer binders see exactly the preceding prefix. The
  // conclusion sees every binder. Local products add a level in their body.
  const work=law.binders.map((b,i)=>[b[2],i,i]);
  work.push([law.result,law.binders.length,law.binders.length]);
  while(work.length){
    const [i,depth,outer]=work.pop(), node=law.nodes[i];
    if(node[0]==='ref'){
      const index=depth-1-Number(node[1].slice(2));
      if(index<0)throw Error('scope');
      if(index<outer&&ids.has(index))return 'proof-reference';
    }
    const binds=nested.has(node[0]);
    for(let n=3;n<node.length;n++)work.push([node[n],depth+Number(binds&&n===node.length-1),outer]);
  }
}
function features(law){
  const flags=new Set(law.binders.map(b=>b[0]));
  const dep=dependency(law);
  if(dep)flags.add(dep);
  for(const node of law.nodes){
    if(node[0]==='lambda')flags.add('lambda');
    if(node[0]==='sort')flags.add('sort');
    if(node[0]==='apply'&&law.nodes[node[3]][0]==='ref')flags.add('applied-variable');
    if(node[0]==='apply'&&node[2]==='iff')flags.add('iff');
    if(node[0]==='apply'&&node[2]==='exists')flags.add('exists');
  }
  return flags;
}
const totals=new Map(), rows=[];
let propositions=0,data=0,hypotheses=0;
for(const line of readFileSync(join(run,'dag/shards'),'utf8').trimEnd().split('\n')){
  const id=line.split('\t')[0];
  if(!/^(lean|mathcomp|stdlib)-[0-9]{2}$/.test(id))throw Error('invalid shard');
  const stream=createReadStream(join(run,'dag',id+'.gz')).pipe(createGunzip());
  for await(const raw of createInterface({input:stream,crlfDelay:Infinity})){
    const {schema,source,name,law}=JSON.parse(raw);
    if(schema!=='port-1')throw Error('schema');
    if(law.sort==='data'){data++;continue;}
    propositions++;
    hypotheses+=law.binders.filter(b=>b[0]==='expects').length;
    const flags=features(law);
    for(const flag of flags)totals.set(flag,(totals.get(flag)??0)+1);
    if(flags.has('proof-reference'))rows.push(source+'\t'+name);
  }
}
if(propositions!==290827||data!==5792)throw Error('incomplete profile');
const lines=[['propositions',propositions],['data',data],['hypotheses',hypotheses],...[...totals].sort()];
if(dest)writeFileSync(dest,rows.join('\n')+'\n',{flag:'wx'});
console.log(lines.map(row=>row.join('\t')).join('\n'));
