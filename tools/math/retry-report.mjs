// Compare historical diagnostics with a new intake. Never reuse proof status.
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { gunzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

const [path, replay, group = '', limit = '32', offset = '0'] = process.argv.slice(2);
assert(/^[1-9]\d{0,3}$/.test(limit) && /^(0|[1-9]\d{0,8})$/.test(offset));
const records = gunzipSync(readFileSync(path)).toString().trimEnd().split('\n');
const header = records.shift().split('\t');
assert.equal(header.join(' '), 'source id law_sha256 guard conditional disjunction dual logic quantified ordered');
const history = new Map();
for (const record of records) {
  const [src, id, digest, ...results] = record.split('\t');
  const key = src + '\t' + id;
  assert(!history.has(key) && /^[a-f0-9]{64}$/.test(digest) && results.length === 7);
  assert(results.every(value => /^(unchanged|passed|duplicate|name-collision|kernel-rejection|resource-limit|unsupported-semantics)$/.test(value)));
  history.set(key, {digest, results});
}
const counts = new Map();
const seen = new Set();
const rows = readFileSync(join(replay, 'rejected'), 'utf8').split('\n').filter(Boolean).sort();
for (const row of rows) {
  const [reason, source, id, law, ...rest] = row.split('\t');
  assert(law && !rest.length);
  if (reason !== 'kernel-rejection') continue;
  const key = source + '\t' + id;
  assert(!seen.has(key), key);
  seen.add(key);
  const old = history.get(key);
  const digest = createHash('sha256').update(law).digest('hex');
  let kind, modes = [];
  if (!old) kind = 'new';
  else if (old.digest !== digest) kind = 'changed';
  else {
    if (group === 'matching') console.log([source, id, digest, ...old.results].join('\t'));
    const passed = old.results.includes('passed');
    const limited = old.results.includes('resource-limit');
    kind = passed ? 'review' : limited ? 'timeout' :
      old.results.every(value => value === 'unchanged') ? 'no-form' : 'failed';
    modes = header.slice(3).filter((_, i) => old.results[i] === (passed ? 'passed' : 'resource-limit'));
  }
  const pos = counts.get(kind) ?? 0;
  counts.set(kind, pos + 1);
  if (group === 'delta' && (kind === 'new' || kind === 'changed')) console.log(key);
  if (kind === group && pos >= +offset && pos < +offset + +limit)
    console.log(key + '\t' + (modes.join(',') || '-'));
}
if (!group) {
  for (const [kind, n] of [...counts].sort()) console.log(kind + '\t' + n);
} else {
  assert(['matching', 'delta', 'new', 'changed', 'review', 'timeout', 'no-form', 'failed'].includes(group));
}
