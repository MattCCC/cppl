import {createServer} from 'node:http';
import {createReadStream} from 'node:fs';
import {stat} from 'node:fs/promises';
import {resolve,extname,sep} from 'node:path';
import {fileURLToPath} from 'node:url';
const here=fileURLToPath(new URL('.',import.meta.url));
const root=resolve(here,process.argv.includes('--preview')?'dist-preview':'dist');
const mime={'.html':'text/html; charset=utf-8','.mjs':'text/javascript; charset=utf-8','.js':'text/javascript; charset=utf-8','.css':'text/css; charset=utf-8','.json':'application/json; charset=utf-8','.xml':'application/xml; charset=utf-8','.svg':'image/svg+xml','.png':'image/png','.txt':'text/plain; charset=utf-8','.md':'text/plain; charset=utf-8'};
const headers={'X-Content-Type-Options':'nosniff','Cache-Control':'no-store','Content-Security-Policy':"default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self'; font-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'; object-src 'none'"};
await stat(resolve(root,'index.html'));
createServer(async(req,res)=>{
  const send=async(path,status=200)=>{
    const s=await stat(path);if(!s.isFile())throw Error('Not a file');
    res.writeHead(status,{...headers,'Content-Type':mime[extname(path)]||'application/octet-stream','Content-Length':s.size});
    if(req.method==='HEAD')return res.end();
    const stream=createReadStream(path);stream.on('error',()=>res.destroy());stream.pipe(res);
  };
  try{
    if(!['GET','HEAD'].includes(req.method)){res.writeHead(405,{Allow:'GET, HEAD'}).end();return;}
    const url=new URL(req.url,'http://localhost');const decoded=decodeURIComponent(url.pathname);
    if(/[\\\x00-\x1f]/.test(decoded)||decoded.split('/').some(s=>s==='..'||s==='.')||!decoded.startsWith('/'))throw Error('Invalid path');
    let path=resolve(root,'.'+decoded);if(path!==root&&!path.startsWith(root+sep))throw Error('Invalid path');
    // Deployment control files are not public assets.
    if(decoded.split('/').some(s=>s.startsWith('.')||['_headers','_redirects'].includes(s)))throw Error('Not found');
    if(decoded.endsWith('/index.html')||decoded==='/index.html'){const target=decoded.slice(0,-10)||'/';res.writeHead(308,{Location:target+url.search}).end();return;}
    if((await stat(path)).isDirectory()){
      if(!decoded.endsWith('/')){res.writeHead(308,{Location:url.pathname+'/'+url.search}).end();return;}
      path=resolve(path,'index.html');
    }
    await send(path);
  }catch{if(res.headersSent){res.destroy();return;}try{await send(resolve(root,'404.html'),404);}catch{res.writeHead(404,headers).end('Not found');}}
}).listen(Number(process.env.PORT||3000),'127.0.0.1',()=>console.log(`Serving ${root} at http://127.0.0.1:${process.env.PORT||3000}`));
