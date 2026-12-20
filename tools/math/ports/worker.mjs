import {readFileSync,createReadStream,writeFileSync,openSync,writeSync,closeSync} from 'node:fs';
import {createInterface} from 'node:readline';
import {workerData} from 'node:worker_threads';
import {gzipSync} from 'node:zlib';
import {lower} from './law.mjs';
import {emit} from './emit.mjs';
import {slots,display} from './slots.mjs';
import {surface} from './surface.mjs';

const {base,file,start,end,roles,source}=workerData;
const path=roles+'/'+(source==='lean'?'lean':'rocq')+'.roles';
const metadata=new Map();
for(const line of readFileSync(path,'utf8').trimEnd().split('\n')){
  const [name,roles,sort='prop']=line.split('\t');
  metadata.set(name,[roles==='-'?'':roles,sort]);
}
const data=openSync(base+'.gz','wx'), index=openSync(base+'.tsv','wx');
const ready=openSync(base+'.direct','wx');
const templates=openSync(base+'.templates.gz','wx');
const open=openSync(base+'.law.in.gz','wx');
const forms=[];
const pending=[];
const chunks=[];
let position=0,offset=start;
function flush(){
  if(!chunks.length)return;
  const buf=gzipSync(chunks.join(''),{level:3});
  if(writeSync(data,buf)!==buf.length)throw Error('short write');
  const source=gzipSync(pending.join(''),{level:3});
  if(writeSync(templates,source)!==source.length)throw Error('short template file');
  pending.length=0;
  const expressions=gzipSync(forms.join(''),{level:3});
  if(writeSync(open,expressions)!==expressions.length)throw Error('short Law file');
  forms.length=0;
  position+=buf.length;
  chunks.length=0;
}
const input=createReadStream(file,{start,end:end-1,highWaterMark:1024*1024});
for await (const line of createInterface({input,crlfDelay:Infinity})){
  const fields=line.split('\t'), [version,env,name,origin,type,types,bodies]=fields;
  const bytes=Buffer.byteLength(line)+1, at=offset;
  offset+=bytes;
  if(version!=='D1'||fields.length!==7||env!==(source==='lean'?'lean':'rocq'))throw Error('schema');
  if(source==='mathcomp'&&!name.startsWith('mathcomp.'))continue;
  if(source==='stdlib'&&!name.startsWith('Stdlib.'))throw Error('namespace');
  let law;
  try {law=lower(type,source,origin,...metadata.get(name));}
  catch(e){throw Error(source+' '+name+' '+e.message);}
  const draft=law.sort==='data'?{text:null,missing:['data']}:emit(law,source,name,origin);
  if(!draft.missing.length){
    if(draft.text.includes('{{'))throw Error('incomplete target');
    const line=[source,name,draft.text].join('\t')+'\n';
    if(writeSync(ready,line)!==Buffer.byteLength(line))throw Error('short target');
  }
  const row=JSON.stringify({schema:'port-1',source,name,origin,types,bodies,law,draft})+'\n';
  const target=law.nodes[law.result], head=target[0]==='apply'?law.nodes[target[3]]:target;
  const deps=slots(law,draft);
  if(draft.text!==null){
    pending.push([source,name,display(law,draft)].join('\t')+'\n');
    const targetName=draft.text.slice(4,draft.text.indexOf('('));
    forms.push([source,name,surface(law,targetName)].join('\t')+'\n');
  }
  const signature=[source,name,at,bytes,position,chunks.length,law.gaps.join(',')||'-',
    target[2],head[1],origin,law.binders.length,law.nodes.length,draft.missing.join(',')||'-',deps.join(',')||'-'].join('\t')+'\n';
  if(writeSync(index,signature)!==Buffer.byteLength(signature))throw Error('short index');
  chunks.push(row);
  if(chunks.length===128)flush();
}
if(offset!==end)throw Error('incomplete input');
flush();
closeSync(data);
closeSync(index);
closeSync(ready);
closeSync(templates);
closeSync(open);
writeFileSync(base+'.end',position+'\n',{flag:'wx'});
