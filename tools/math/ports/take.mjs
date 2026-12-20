// Random access to the relevant compressed members (128 declarations each).
// No proof state is written, restored, or inferred here.
import {existsSync,readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {display} from './slots.mjs';
import {surface} from './surface.mjs';
import {metadata,bindDetails} from './details.mjs';

const [run,out,...filters]=process.argv.slice(2);
if(!out)throw Error('take RUN NEW_DIRECTORY [key=value ...]');
const options=new Map();
for(const arg of filters){
  const pos=arg.indexOf('='), key=arg.slice(0,pos);
  if(pos<=0||pos===arg.length-1||options.has(key)||!['source','name','prefix','kind','route','old',
    'reason','op','symbol','module','limit','offset','against'].includes(key))throw Error('invalid filter');
  options.set(key,arg.slice(pos+1));
}
function number(key,defaultValue){
  const s=options.get(key)??String(defaultValue);
  if(!/^(0|[1-9][0-9]{0,5})$/.test(s))throw Error(key);
  return Number(s);
}
const limit=number('limit',128), offset=number('offset',0);
if(limit<1||limit>4096)throw Error('limit must be 1..4096');
const matches=(key,value)=>!options.has(key)||options.get(key)===value;
const split=s=>s.trimEnd().split('\n').filter(Boolean);
const pins=new Map();
for(const file of ['content.sha256','shards.sha256']){
  for(const row of split(readFileSync(join(run,file),'utf8'))){
    const [sha,path]=row.split('  ');
    if(!/^[a-f0-9]{64}$/.test(sha)||pins.has(path))throw Error('invalid pin');
    pins.set(path,sha);
  }
}
function checked(path){
  const buf=readFileSync(join(run,path));
  if(createHash('sha256').update(buf).digest('hex')!==pins.get(path))throw Error('stale '+path);
  return buf;
}
const targets=new Map();
for(const row of split(checked('targets.tsv').toString())){
  const [src,id,text]=row.split('\t');
  targets.set(src+'\t'+id,text);
}
const previous=new Set();
if(options.has('against')){
  for(const row of split(readFileSync(options.get('against'),'utf8'))){
    const t=row.split('\t');
    if(t.length!==3||!t[2].startsWith('law math_'))throw Error('invalid comparison TSV');
    previous.add(t[2]);
  }
}
const wanted=new Map();
for(const row of split(checked('queue.tsv').toString())){
  const [source,name,kind,route,first,old,,op]=row.split('\t');
  if(!matches('source',source)||!matches('name',name)||!matches('kind',kind)||!matches('route',route)||
     !matches('op',op)||!matches('reason',first)||!matches('old',old)||
     !name.startsWith(options.get('prefix')??''))continue;
  const key=source+'\t'+name;
  if(!previous.has(targets.get(key)))wanted.set(key,row);
}
const detailPath=join(run,'details');
const extras=existsSync(detailPath)?metadata(detailPath):null;
let skipped=0, selected=0;
const output={queue:[],surface:[],records:[],templates:[],candidates:[],original:[]};
for(const line of split(checked('dag/shards').toString())){
  const shard=line.split('\t')[0];
  if(!/^(lean|mathcomp|stdlib)-[0-9]{2}$/.test(shard))throw Error('shard name');
  if(!matches('source',shard.split('-')[0]))continue;
  const path='dag/'+shard;
  const rows=split(checked(path+'.tsv').toString());
  const end=Number(checked(path+'.end'));
  let buf,member,block;
  for(let n=0;n<rows.length;n++){
    const [src,name,,,start,index,,,,module,,,,symbols]=rows[n].split('\t');
    const key=src+'\t'+name;
    if(!wanted.has(key)||!matches('module',module)||
        (options.has('symbol')&&!symbols.split(',').includes(options.get('symbol'))))continue;
    if(skipped++<offset)continue;
    if(member!==start){
      const next=n-Number(index)+128;
      const stop=next<rows.length?Number(rows[next].split('\t')[4]):end;
      buf??=checked(path+'.gz');
      block=split(gunzipSync(buf.subarray(Number(start),stop)).toString());
      member=start;
    }
    const raw=block[Number(index)], obj=JSON.parse(raw);
    if(obj.source!==src||obj.name!==name||obj.schema!=='port-1')throw Error('mismatched index');
    output.queue.push(wanted.get(key));

    const {law,draft}=obj, syntax=[], stack=[law.root];
    while(stack.length){
      const node=law.nodes[stack.pop()];
      syntax.push(node[1]);
      for(let j=node.length-1;j>=3;j--)stack.push(node[j]);
    }
    if(extras && law.gaps.some(k=>['unsupported','polymorphic','sort'].includes(k))){
      if(!extras.has(key))throw Error('missing source details');
      obj.extra=bindDetails(syntax.join(' '),extras.get(key));
      output.records.push(JSON.stringify(obj));
    }else output.records.push(raw);
    output.original.push(['D1',src==='lean'?'lean':'rocq',name,obj.origin,
      syntax.join(' '),obj.types,obj.bodies].join('\t'));
    if(draft.text!==null){
      output.templates.push(key+'\t'+display(law,draft));
      output.surface.push(key+'\t'+surface(law,draft.text.slice(4,draft.text.indexOf('('))));
    }
    if(wanted.get(key).split('\t')[2]==='unverified'){
      if(!targets.has(key))throw Error('missing target');
      output.candidates.push(key+'\t'+targets.get(key));
    }
    if(++selected===limit)break;
  }
  if(selected===limit)break;
}
if(!selected)throw Error('no matching records');
mkdirSync(out);
for(const [file,rows] of Object.entries(output)){
  writeFileSync(join(out,file),rows.length?rows.join('\n')+'\n':'',{flag:'wx'});
}
console.log(selected+' selected, '+output.candidates.length+' distinct unverified candidates');
