// Check provenance and diagnostics. Only cppl-recheck can establish a law.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';

const [, , mode, db, input, discovery, prior, repeat, retry, original, current, plan, received] = process.argv;
function rows(path, fields) {
  const file = readFileSync(path);
  const text = (path.endsWith('.gz') ? gunzipSync(file) : file).toString('utf8');
  if (!text) return [];
  assert(text.endsWith('\n'), path);
  return text.slice(0,-1).split('\n').map(line => {
    const row = line.split('\t');
    assert(row.length === fields && row.every(Boolean), path);
    return row;
  });
}
const key = (source, id) => source + '\t' + id;
const digest = law => createHash('sha256').update(law).digest('hex');
function keyed(lines) {
  const result = new Map();
  for (const [source, id, ...values] of lines) {
    const k = key(source,id);
    assert(!result.has(k), 'duplicate ' + k);
    result.set(k,values);
  }
  return result;
}
function replay(path, candidates, requireAll = false) {
  const results = keyed([
    ...rows(path+'/review',3).map(([s,id,law]) => [s,id,law,'replayed']),
    ...rows(path+'/rejected',4).map(([reason,s,id,law]) => {
      assert(['kernel-rejection','resource-limit'].includes(reason), id);
      return [s,id,law,reason];
    })
  ]);
  assert.equal(results.size,candidates.size,path);
  for (const [k,[law]] of candidates) {
    assert(results.get(k)?.[0] === law,'mismatched replay ' + k);
    if (requireAll) assert.equal(results.get(k)[1],'replayed',k);
  }
  return results;
}
function save(name, lines) {
  writeFileSync(db+'/'+name,lines.map(row => row.join('\t')).sort().join('\n')+'\n');
}
function capture() {
  const attempts = keyed(rows(input+'/candidates',3));
  const before = replay(prior,attempts);
  const after = replay(repeat,attempts);
  const timed = new Map([...after].filter(([,v]) => v[1] === 'resource-limit'));
  const slow = replay(retry,timed);
  save('attempts.tsv',[...attempts].map(([k,[law]]) =>
    [k,digest(law),before.get(k)[1],after.get(k)[1],slow.get(k)?.[1] ?? '-']));

  const packet = input+'/handoff/';
  const selected = keyed(rows(packet+'candidates',3));
  const selection = keyed(rows(packet+'selection.tsv',2));
  const decisions = keyed(rows(plan,4));
  const first = keyed(rows(input+'/final/candidates',3));
  const latest = keyed(rows(discovery+'/candidates',3));
  const additions = new Set(rows(db+'/additions',7).map(([,s,id]) => key(s,id)));
  const origins = new Map();
  for (const [stage,,source,id,,short] of rows(db+'/queue.tsv.gz',6)) {
    if (stage !== 'candidate') continue;
    const k = key(source,short);
    assert(first.has(k) && !origins.has(k),k);
    origins.set(k,id);
  }
  assert.equal(origins.size,first.size);
  assert.equal(selected.size,selection.size);
  assert.equal(selected.size,decisions.size);
  replay(received,selected,true);
  replay(original,selected,true);
  const now = new Map();
  const report = [];
  for (const [k,[law]] of selected) {
    assert(selection.has(k) && decisions.has(k) && first.get(k)?.[0] === law,k);
    const id = origins.get(k);
    assert(additions.delete(key(k.startsWith('lean\t')?'lean':'rocq',id)),k);
    assert(latest.has(k),k);
    now.set(k,latest.get(k));
    report.push([k,...decisions.get(k),id,digest(law),digest(latest.get(k)[0])]);
  }
  assert.equal(additions.size,0);
  replay(current,now,true);
  save('selection.tsv',report);
}
function validate() {
  const selection = keyed(rows(db+'/selection.tsv',7));
  const candidates = keyed(rows(input+(mode === 'check'?'/review':'/candidates'),3));
  const laws = mode === 'check' ? new Map(rows(discovery,2)) : null;
  const output = [];
  for (const [k,[status,target,,oldHash,newHash]] of selection) {
    assert(/^[0-9a-f]{64}$/.test(oldHash),k);
    assert(candidates.has(k) && digest(candidates.get(k)[0]) === newHash,'changed or absent '+k);
    const id = k.split('\t')[1];
    if (status === 'added' || status === 'published') {
      assert.equal(target,id);
      if (laws) assert(laws.get(id) === candidates.get(k)[0],k);
    } else if (status === 'equivalent' || status === 'stronger') {
      assert(target !== id && (!laws || laws.has(target)),k);
    } else {
      assert((status === 'projection' || status === 'numeral') && target === '-',k);
    }
    output.push(k+'\t'+candidates.get(k)[0]);
  }
  if (!laws) process.stdout.write(output.join('\n')+'\n');
  else console.log(selection.size+' checked handoff records');
}
if (mode === 'capture') capture();
else validate();
