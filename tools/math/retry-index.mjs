// Diagnostic only. Join complete retry runs to their exact original statements.
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

const [prior, ...dirs] = process.argv.slice(2);
const modes = ['guard', 'conditional', 'disjunction', 'dual', 'logic', 'quantified', 'ordered'];
const hash = text => createHash('sha256').update(text).digest('hex');
function rows(dir, name) {
  const text = readFileSync(join(dir, name), 'utf8');
  if (!text) return [];
  assert(text.endsWith('\n'), name);
  return text.slice(0, -1).split('\n').map(line => line.split('\t'));
}
function index(records) {
  const table = new Map();
  for (const [source, id, law, ...rest] of records) {
    const key = source + '\t' + id;
    assert(law && !rest.length && !table.has(key), key);
    table.set(key, law);
  }
  return table;
}
const original = index(rows(prior, 'rejected')
  .filter(([why]) => why === 'kernel-rejection').map(row => row.slice(1)));
const results = new Map();
for (const dir of dirs) {
  const page = rows(dir, 'page.tsv');
  assert.equal(page.length, 1);
  const [[mode, limit, offset]] = page;
  assert(modes.includes(mode) && !results.has(mode) && offset === '0' && +limit >= original.size);
  const base = index(rows(dir, 'original.tsv'));
  assert.equal(base.size, original.size, mode);
  for (const [key, law] of original) assert(base.get(key) === law, key);
  const changed = index(rows(dir, 'changed.tsv'));
  const candidates = index(rows(dir, 'candidates'));
  const status = new Map();
  results.set(mode, status);
  function record(key, reason) {
    assert(original.has(key) && changed.has(key) && !status.has(key), key);
    assert.notEqual(changed.get(key), original.get(key), key);
    status.set(key, reason);
  }
  for (const [source, id, reason] of rows(dir, 'aliases')) {
    assert(['duplicate', 'name-collision'].includes(reason));
    const key = source + '\t' + id;
    assert(!candidates.has(key));
    record(key, reason);
  }
  if (candidates.size) {
    const [[proof]] = rows(dir, 'replay');
    const review = rows(proof, 'review');
    const rejected = rows(proof, 'rejected');
    const accounted = index([...review, ...rejected.map(row => row.slice(1))]);
    assert.equal(accounted.size, candidates.size, mode);
    for (const [key, law] of accounted) assert(candidates.get(key) === law, key);
    for (const [source, id] of review) {
      const key = source + '\t' + id;
      record(key, 'passed');
    }
    for (const [reason, source, id] of rejected) {
      assert(['kernel-rejection', 'unsupported-semantics', 'resource-limit'].includes(reason));
      record(source + '\t' + id, reason);
    }
  }
  for (const [key, law] of candidates) assert.equal(changed.get(key), law, key);
  assert.equal(status.size, changed.size);
}
assert.equal(results.size, modes.length);
console.log(['source', 'id', 'law_sha256', ...modes].join('\t'));
for (const key of [...original.keys()].sort())
  console.log([key, hash(original.get(key)), ...modes.map(m => results.get(m).get(key) ?? 'unchanged')].join('\t'));
