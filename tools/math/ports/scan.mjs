// Read the entire pinned queue. Never propose a different rendering of an
// earlier candidate. Keep byte ranges, including those for failed imports.
import {createReadStream,readFileSync,openSync,writeSync,closeSync,writeFileSync,mkdirSync,realpathSync} from 'node:fs';
import {createGunzip} from 'node:zlib';
import {createInterface} from 'node:readline';
import {join} from 'node:path';
import {schema} from './schema.mjs';

const [run,dest,phaseString]=process.argv.slice(2);
if(!/^[0-5]$/.test(phaseString))throw Error('usage: scan.mjs RUN NEW_DIR PHASE');
const phase=Number(phaseString);
mkdirSync(dest);
writeFileSync(join(dest,'originals'),realpathSync(run)+'\n');
const queue=new Map(),totals=new Map();
for(const row of readFileSync(join(run,'queue.tsv'),'utf8').trimEnd().split('\n')){
  const cols=row.split('\t'),key=cols.slice(0,2).join('\t');
  if(cols.length!==12||queue.has(key))throw Error('queue');
  queue.set(key,[cols[2],cols[3],cols[10],cols[11]]);
}
if(queue.size!==296619)throw Error('wrong corpus');
const out=file=>openSync(join(dest,file),'wx');
const diagnostics=out('diagnostics.tsv'),units=out('units.tsv'),schemas=out('schemas.tsv');
function put(fd,fields){
  const line=fields.join('\t')+'\n';
  if(writeSync(fd,line)!==Buffer.byteLength(line))throw Error('short write');
}
function count(status){
  totals.set(status,(totals.get(status)??0)+1);
}
function visit(record){
  const {schema:version,source,name,law}=record,key=source+'\t'+name;
  if(version!=='port-1'||!queue.has(key))throw Error('unknown or duplicate source '+key);
  const [prior,route,start,bytes]=queue.get(key);
  queue.delete(key);
  function log(stage,reason='-',node='-',features='-',levels='-'){
    count(stage);
    put(diagnostics,[source,name,start,bytes,prior,route,stage,reason,node,features,levels]);
  }
  if(route!=='blocked')return log('prior-'+prior);
  if(law.sort==='data')return log('definition');
  if(law.gaps.includes('external'))return log('external');
  if(law.gaps.includes('unsupported')||law.gaps.includes('polymorphic'))return log('decoder','detail-required');
  try{
    const result=schema(record,phase);
    put(schemas,[source,name,result.text]);
    if(result.form!=='open')put(units,[source,name,result.text]);
    log(result.form,'-','-',result.features,result.levels||'-');
  }catch(e){
    if(!['translation','limit','model'].includes(e.stage)||!Number.isInteger(e.id))throw e;
    log(e.stage,e.why,e.id);
  }
}
for(const line of readFileSync(join(run,'dag/shards'),'utf8').trimEnd().split('\n')){
  const id=line.split('\t')[0];
  if(!/^(lean|mathcomp|stdlib)-[0-9]{2}$/.test(id))throw Error('invalid shard');
  const stream=createReadStream(join(run,'dag',id+'.gz')).pipe(createGunzip());
  for await(const row of createInterface({input:stream,crlfDelay:Infinity}))visit(JSON.parse(row));
}
for(const fd of [diagnostics,units,schemas])closeSync(fd);
if(queue.size)throw Error('incomplete scan');
const report=[...totals].sort().map(r=>r.join('\t')).join('\n')+'\n';
writeFileSync(join(dest,'counts.tsv'),report,{flag:'wx'});
process.stdout.write(report);
