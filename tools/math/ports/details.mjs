// Bind side information by original declaration and token occurrence.
// Equal D1 tokens can refer to distinct string literals or universe levels.
import {readFileSync,openSync,readSync,closeSync,writeFileSync,mkdirSync,copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';

const here=fileURLToPath(new URL('.',import.meta.url));
const pins=readFileSync(join(here,'details.sha256'),'utf8').trimEnd().split('\n');
export function metadata(path){
  const result=new Map();
  for(const pin of pins){
    const [sha,file]=pin.split('  '), buf=readFileSync(join(path,file));
    if(createHash('sha256').update(buf).digest('hex')!==sha)throw Error('wrong metadata '+file);
    for(const row of buf.toString().trimEnd().split('\n')){
      const [name,slots]=row.split('\t');
      const key=(file==='literals.tsv'?'lean':name.startsWith('mathcomp.')?'mathcomp':'stdlib')+'\t'+name;
      if(result.has(key))throw Error('repeated detail key');
      result.set(key,slots.split(' '));
    }
  }
  return result;
}
const utf8=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true});
export function bindDetails(syntax,slots){
  const stack=[0],parts=syntax.split(' '),extra=[];
  let index=0;
  for(let i=0;i<parts.length;i++){
    const t=parts[i], depth=stack.pop();
    if(depth===undefined)throw Error('trailing token');
    if(t==='unsupported'||t.startsWith('x:')){
      const data=slots[index++];
      if(!data)throw Error('missing metadata');
      let value;
      if(t==='unsupported'&&data.startsWith('utf8:')){
        const bytes=data.length===5?[]:data.slice(5).split('.').map(Number);
        if(!bytes.every(b=>Number.isInteger(b)&&b>=0&&b<=255))throw Error('byte');
        value={literal:utf8.decode(new Uint8Array(bytes))};
      }else if((t==='x:sort'&&data.startsWith('sort:'))||
               (t.startsWith('x:polymorphic:')&&data.startsWith('levels:'))){
        value={universe:Buffer.from(data.split(':')[1],'hex').toString('utf8')};
      }else if(t.startsWith('x:unsupported:')&&data.includes('/')){
        const [descriptor,edges]=data.split('/');
        const levels=edges===''?[]:edges.split('.').map(Number);
        if(levels.length!==Number(t.slice(14))||!levels.every(n=>Number.isSafeInteger(n)&&n>=0))
          throw Error('opaque arity');
        for(let j=levels.length-1;j>=0;j--)stack.push(depth+levels[j]);
        value={descriptor,levels};
      }else throw Error('metadata does not match syntax');
      extra.push([i,value]);
    }else if(t.startsWith('v:')){
      if(Number(t.slice(2))>=depth)throw Error('out of scope');
    }else if(t.startsWith('a:')){
      for(let j=0;j<=Number(t.slice(2));j++)stack.push(depth);
    }else if('phsjl'.includes(t[0]))stack.push(depth+1,depth);
    else if(t.startsWith('d:'))stack.push(depth+1,depth,depth);
    else if(t.startsWith('r:'))stack.push(depth);
    else if(!'ciknu'.includes(t[0]))throw Error('unknown D1 term');
  }
  if(stack.length||index!==slots.length)throw Error('incomplete metadata');
  return extra;
}

function assemble(run,dir,input){
  const info=metadata(dir), streams=new Map(),output=[];
  for(const [src,file] of [['lean','public'],['stdlib','rocq'],['mathcomp','boot']])
    streams.set(src,openSync(join(input,'math-'+file+'.ir'),'r'));
  const queue=readFileSync(join(run,'queue.tsv'),'utf8').trimEnd().split('\n');
  for(const line of queue){
    const [source,name,,,,,features,,,,offset,size]=line.split('\t');
    const key=source+'\t'+name;
    if(!features.split(',').some(f=>['sort','unsupported','polymorphic'].includes(f)))continue;
    if(!info.has(key))throw Error('unmatched '+key);
    const buf=Buffer.alloc(Number(size));
    if(readSync(streams.get(source),buf,0,buf.length,Number(offset))!==buf.length)throw Error('short record');
    const fields=buf.toString().split('\t');
    if(fields[0]!=='D1'||fields[2]!==name||fields.length!==7)throw Error('wrong D1 offset');
    const extra=bindDetails(fields[4],info.get(key));
    output.push(JSON.stringify({source,name,extra}));
    info.delete(key);
  }
  for(const fd of streams.values())closeSync(fd);
  if(info.size||output.length!==5665)throw Error('unmatched metadata');
  const dest=join(run,'details');
  mkdirSync(dest);
  for(const pin of pins){
    const file=pin.split('  ')[1];
    copyFileSync(join(dir,file),join(dest,file));
  }
  writeFileSync(join(dest,'slots.jsonl'),output.join('\n')+'\n',{flag:'wx'});
  console.log(output.length+' declarations with all D1 slots matched');
}
if(process.argv[1]===fileURLToPath(import.meta.url))assemble(...process.argv.slice(2));
