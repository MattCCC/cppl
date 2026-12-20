import {openSync,statSync,readSync,closeSync,mkdirSync,writeFileSync} from 'node:fs';
import {Worker} from 'node:worker_threads';
import {join} from 'node:path';

const [input,out,roles,parallel='4']=process.argv.slice(2);
if(!/^[1-8]$/.test(parallel))throw Error('jobs must be 1..8');
mkdirSync(out);
const tasks=[];
function partition(source,name,count){
  const file=join(input,'math-'+name+'.ir');
  const bytes=statSync(file).size,fd=openSync(file,'r'),buf=Buffer.alloc(64*1024);
  let start=0;
  for(let i=1;i<=count;i++){
    let end=Math.floor(bytes*i/count);
    while(end<bytes){
      const size=readSync(fd,buf,0,buf.length,end);
      if(!size)throw Error('unexpected end');
      const p=buf.subarray(0,size).indexOf(10);
      end+=(p===-1?size:p+1);
      if(p!==-1)break;
    }
    if(end<=start)throw Error('empty partition');
    const id=source+'-'+String(i).padStart(2,'0');
    tasks.push({id,source,file,start,end,roles,base:join(out,id)});
    start=end;
  }
  closeSync(fd);
}
partition('stdlib','rocq',1);
partition('mathcomp','boot',1);
partition('lean','public',32);
const manifest=tasks.map(({id,start,end})=>[id,start,end].join('\t')).join('\n')+'\n';
async function run(){
  while(tasks.length){
    const workerData=tasks.shift();
    await new Promise((resolve,reject)=>{
      const w=new Worker(new URL('./worker.mjs',import.meta.url),{workerData});
      w.on('error',reject);
      w.on('exit',code=>code===0?resolve():reject(Error('worker '+code)));
    });
  }
}
await Promise.all(Array.from({length:Number(parallel)},run));
writeFileSync(join(out,'shards'),manifest,{flag:'wx'});
