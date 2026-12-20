// Union earlier seven-presentation experiments for scheduling only.
// Never infer a proof or use an outcome for a different declaration.
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
import { gunzipSync } from 'node:zlib';
import assert from 'node:assert/strict';

const [replay,db] = process.argv.slice(2);
const digest = data => createHash('sha256').update(data).digest('hex');
const wanted = new Set(), matches = new Map();
for (const row of readFileSync(join(replay,'rejected'),'utf8').split('\n').filter(Boolean)) {
  const [reason,src,id,law,...rest] = row.split('\t');
  assert(law && !rest.length);
  if (reason === 'kernel-rejection') wanted.add([src,id,digest(law)].join('\t'));
}
const schema = 'source id law_sha256 guard conditional disjunction dual logic quantified ordered'.split(' ').join('\t');
for (const line of readFileSync(join(db,'files.sha256'),'utf8').trimEnd().split('\n')) {
  const [hash,file] = line.split('  ');
  if (!/^[\w.-]+\.tsv\.gz$/.test(file)) continue;
  const data = readFileSync(join(db,file));
  assert.equal(digest(data),hash,file);
  const rows = gunzipSync(data).toString().trimEnd().split('\n');
  if (rows.shift() !== schema) continue;
  for (const row of rows) {
    const [src,id,sha,...modes] = row.split('\t');
    assert.equal(modes.length,7);
    const key = [src,id,sha].join('\t');
    if (!wanted.has(key)) continue;
    // The last matching record in the checksum manifest wins as a whole.
    // Do not splice a success from one session into another session.
    matches.set(key,row);
  }
}
console.log(schema);
for (const row of [...matches.values()].sort()) console.log(row);
console.error(matches.size+' already attempted, '+(wanted.size-matches.size)+' pending');
