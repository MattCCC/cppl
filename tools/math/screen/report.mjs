// Work list only. A sampled witness needs independent investigation.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const [dir,file] = process.argv.slice(2);
const rows = path => readFileSync(dir+'/'+path,'utf8').trimEnd().split('\n').filter(Boolean);
const results = rows(file);
let index = 0;
for (const row of rows('manifest')) {
  const [source,id,slot,bits,guards,width,variables] = row.split('\t');
  if (slot === '-') {
    console.log([source,id,'unsupported',bits].join('\t'));
    continue;
  }
  assert.equal(Number(slot),index);
  const [mask,first] = results[index++].split('\t').map(Number);
  const all = (1 << Number(guards))-1;
  assert(Number.isInteger(mask) && mask >= 0 && mask <= ((all<<3)|7));
  const missing = all & ~(mask >> 3);
  const status = mask & 2 ? 'counterexample' : !(mask & 1) ? 'no-witness' :
    missing ? 'unwitnessed-guard' : 'sampled';
  let detail = '-';
  if (mask & 2) {
    assert(first >= 0 && first < 2**Number(bits));
    let offset = 0;
    detail = variables.split(',').filter(Boolean).map(pair => {
      const [name,type] = pair.split(':');
      const n = type === 'bool' ? 1 : Number(width);
      const raw = (first >>> offset) % 2**n;
      offset += n;
      return name+'='+(type === 'bool' ? !!raw : type === '@Z' ? raw - 2**(n-1) : raw);
    }).join(',');
  } else assert.equal(first,0xffffffff);
  console.log([source,id,status,detail,missing,(mask & 4) ? 'partial' : 'complete-grid'].join('\t'));
}
assert.equal(index,results.length);
