import { execFileSync } from 'node:child_process';
import { mkdtempSync, realpathSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { selected, makeDoc, verifySnapshot, REPO } from './docs-utils.mjs';
import { localSource } from './source-location.mjs';

// Read immutable Git objects, never the dirty working tree. A build in website/
// reads the same checkout as the compiler; an explicit source/ref is optional.
export function importSource({ cwd = process.cwd(), env = process.env } = {}) {
  const local = localSource(cwd, env);
  const ref = env.CPPL_REF || (local ? 'HEAD' : 'dev');
  if (!/^[A-Za-z0-9][A-Za-z0-9._/-]*$/.test(ref) || ref.includes('..')) {
    throw new Error('Invalid CPPL_REF');
  }
  const tmp = mkdtempSync(join(tmpdir(), 'cppl-docs-'));
  const repo = local ? resolve(local) : join(tmp, 'source');
  const git = (args, where = repo) => execFileSync('git', args, {
    cwd: where, maxBuffer: 128 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'],
  });
  try {
    if (local && realpathSync(repo) !== realpathSync(git(['rev-parse', '--show-toplevel']).toString().trim())) {
      throw Error('CPPL_SOURCE_DIR must be the root of a CPPL checkout');
    }
    if (!local) {
      git(['init', repo], tmp);
      git(['remote', 'add', 'origin', `${REPO}.git`]);
      git(['fetch', '--depth=1', '--no-tags', 'origin', ref]);
    }
    const commit = git(['rev-parse', '--verify', `${local ? ref : 'FETCH_HEAD'}^{commit}`]).toString().trim();
    const tree = git(['ls-tree', '-r', '-z', commit]).toString('utf8').split('\0').filter(Boolean);
    const entries = tree.map(line => {
      const tab = line.indexOf('\t');
      const [mode, type, oid] = line.slice(0, tab).split(' ');
      return { mode, type, oid, path: line.slice(tab + 1) };
    });
    const inventory = entries.map(e => e.path).filter(selected).sort();
    const docs = entries.filter(e => selected(e.path)).sort((a,b) => a.path.localeCompare(b.path)).map(e => {
      if (e.type !== 'blob' || !['100644','100755'].includes(e.mode)) throw Error(`Not a regular Markdown file: ${e.path}`);
      const text = new TextDecoder('utf-8', { fatal: true }).decode(git(['cat-file', 'blob', e.oid]));
      return makeDoc(e.path, text);
    });
    const snapshot = { mode: 'upstream', repo: REPO, ref, commit,
      commitDate: git(['show', '-s', '--format=%cI', commit]).toString().trim(), inventory, docs };
    verifySnapshot(snapshot);
    const notices = {};
    for (const e of entries.filter(e => ['LICENSE.md','LICENSE','NOTICE','NOTICE.md'].includes(e.path))) {
      if (e.type !== 'blob' || !['100644','100755'].includes(e.mode)) throw Error(`Invalid notice: ${e.path}`);
      notices[e.path] = git(['cat-file', 'blob', e.oid]);
    }
    return { snapshot, notices };
  } finally { rmSync(tmp, { recursive: true, force: true }); }
}
