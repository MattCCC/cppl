// SPEC: LAW-007, TU-004, PROOF-002, VERIFIED-001, TRUSTED-002, CONTRACT-001
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { generateKeyPairSync, sign } from "node:crypto";
import { addition, authenticated, batch, compatibility, model, type Profile, type Provider } from "./typescript/vir.ts";
import { algebra, billing } from "./typescript/libraries.ts";

const [tool, c, rust] = process.argv.slice(2);
const [profile, provider] = batch(tool, [
  { method: "capabilities", params: {} },
  { method: "pack", params: { document: algebra(), imports: [] } },
]) as [Profile, Provider];
assert.equal(provider.format, "cppl-vir-package-1", JSON.stringify(provider));
assert.deepEqual(compatibility(profile, provider), []);
assert.deepEqual(compatibility(profile, { ...provider, verifier: "stale" }), ["verifier"]);

const bytes = Buffer.from(JSON.stringify(provider));
const { privateKey, publicKey } = generateKeyPairSync("ed25519");
const signature = sign(null, bytes, privateKey);
const checked = authenticated(bytes, signature, publicKey, "arithmetic_v1", provider.digest);
assert.throws(() => authenticated(bytes, signature, publicKey, "other", provider.digest));
assert.throws(() => authenticated(Buffer.concat([bytes, Buffer.from(" ")]), signature, publicKey,
                                  "arithmetic_v1", provider.digest));

const params = { document: billing(checked.digest), imports: [checked] };
const [finance, archive] = batch(tool, [{ method: "pack", params }, { method: "bundle", params }]) as [Provider, { format: string; digest: string }];
assert.equal(finance.format, "cppl-vir-package-1", JSON.stringify(finance));
assert.equal(archive.format, "cppl-vir-bundle-2", JSON.stringify(archive));
const [replay] = batch(tool, [{ method: "replay", params: { bundle: archive, digest: archive.digest } }]) as [{success: boolean}];
assert.equal(replay.success, true);

for (const language of ["c", "cpp", "rust", "typescript"] as const) {
  const document = model("consumer", language, [
    { ...addition("Z", ["example.src", "1", "1"]), kind: "obligation", by: "billing_v1/invoice_order" },
  ], { billing_v1: finance.digest });
  const call = { method: "verify", params: { document, imports: [checked, finance] } };
  const [result] = batch(tool, [call]) as [{ success: boolean; sourceCorrespondence: string }];
  assert.equal(result.success, true, JSON.stringify(result));
  assert.equal(result.sourceCorrespondence, "UNVERIFIED");
  for (const executable of [c, rust].filter(Boolean)) {
    const input = JSON.stringify({ jsonrpc: "2.0", id: "1", ...call }) + "\n";
    const native = spawnSync(executable, [], { encoding: "utf8", input });
    assert.equal(native.status, 0, native.stderr);
    assert.deepEqual(JSON.parse(native.stdout), { jsonrpc: "2.0", id: "1", result });
  }
  document.semantics.signedOverflow = "wrap";
  const [invalid] = batch(tool, [call]) as [{success: boolean}];
  assert.equal(invalid.success, false);
}

const repeated = { method: "verify", params: { document: algebra(), imports: [] } };
const [cold, warm, stats] = batch(tool, [repeated, repeated, { method: "cache.stats", params: {} }]) as [unknown, unknown, {checkedHits: string}];
assert.deepEqual(warm, cold);
assert.ok(Number(stats.checkedHits) > 0, JSON.stringify(stats));
