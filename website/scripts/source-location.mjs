import {realpathSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {resolve} from 'node:path';
// A website/ checkout uses the same committed compiler/spec revision by default.
export function localSource(cwd=process.cwd(),env=process.env){
  if(env.CPPL_SOURCE_DIR) return resolve(cwd,env.CPPL_SOURCE_DIR);
  try{
    const root=execFileSync('git',['rev-parse','--show-toplevel'],{cwd,encoding:'utf8',stdio:['ignore','pipe','ignore']}).trim();
    if(resolve(root,'website')===realpathSync(cwd))return root;
  }catch{}
  return null;
}
