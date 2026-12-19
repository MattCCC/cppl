// Compare the cost of fresh sessions, repeated verification and replay.
// Run with node bench.ts /path/to/cppl-vir [iterations].
import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import { batch, type Call, type Provider } from "./typescript/vir.ts";
import { algebra, billing } from "./typescript/libraries.ts";

const [, , tool, count = "10"] = process.argv;
const n = Number(count);
assert.ok(Number.isInteger(n) && n > 0 && n <= 100);
const [provider] = batch(tool, [{ method: "pack", params: { document: algebra(), imports: [] } }]) as [Provider];
assert.equal(provider.format, "cppl-vir-package-1");
const params = { document: billing(provider.digest), imports: [provider] };
const [bundle] = batch(tool, [{ method: "bundle", params }]) as [{ digest: string }];
const verify = { method: "verify", params };
const replay = { method: "replay", params: { bundle, digest: bundle.digest } };
function measure(call: Call, reuse: boolean) {
  const calls = Array.from({ length: n }, () => call);
  const start = performance.now();
  const results = reuse ? batch(tool, calls) : calls.flatMap(item => batch(tool, [item]));
  const elapsedMs = performance.now() - start;
  for (const result of results as { success: boolean }[]) {
    assert.equal(result.success, true);
    assert.deepEqual(result, results[0]);
  }
  return { method: call.method, reuse, iterations: n, elapsedMs, perRequestMs: elapsedMs / n };
}
console.log(JSON.stringify({ verifier: provider.verifier, arch: process.arch,
  samples: [measure(verify, false), measure(verify, true), measure(replay, true)] }));
