// SPEC: LAW-007, TU-004, PROOF-002, VERIFIED-001, TRUSTED-002, CONTRACT-001
// SPEC: CASE-003, CASE-006, CASE-008, LOOP-002, LOOP-006, LOOP-009
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { generateKeyPairSync, sign } from "node:crypto";
import { addition, authenticated, batch, compatibility, model, type Profile, type Provider } from "./typescript/vir.ts";
import { algebra, billing } from "./typescript/libraries.ts";
import { isCase, make, match, when, type Call, type Law, type StructuredLoop } from "./typescript/vir.ts";

const [tool, c, rust] = process.argv.slice(2);
function compareClients(call: Call, result: unknown) {
  for (const executable of [c, rust].filter(Boolean)) {
    const input = JSON.stringify({ jsonrpc: "2.0", id: "1", ...call }) + "\n";
    const native = spawnSync(executable, [], { encoding: "utf8", input });
    assert.equal(native.status, 0, native.stderr);
    assert.deepEqual(JSON.parse(native.stdout), { jsonrpc: "2.0", id: "1", result });
  }
}

const tagged: Law = {
  kind: "law", name: "payload", params: [["item", "Maybe"]], at: ["maybe.rs","1","1"],
  requires: null, by: null, claim: when("item", ["some", "v", ["eq", "v", "v"]]),
};
const source = model("choices", "rust", [tagged]);
source.capabilities.push("sums", "machine");
source.types.Maybe = { kind: "optional", value: "u32" };
const [choices] = batch(tool, [{ method: "pack", params: { document: source, imports: [] } }]) as [Provider];
assert.equal(choices.format, "cppl-vir-package-1", JSON.stringify(choices));
const body: StructuredLoop = {
  kind: "loop", at: ["client.ts","3","1"], state: [["i","u32","n"]],
  invariants: [["le","i","n"]], decreases: "i", while: ["gt","i",["literal","u32","0"]],
  body: { kind: "continue", at: ["client.ts","4","1"], values: [["sub","i",["literal","u32","1"]]] },
  after: { kind: "return", at: ["client.ts","5","1"], value: make("Option", "some", "i") },
};
const client = model("consumer", "typescript", [
  { ...tagged, kind: "obligation", params: [["item", "Option"]], by: "choices/payload" },
  { kind: "function", name: "count", params: [["n","u32"]], returns: "Option", at: ["client.ts","2","1"],
    requires: [], ensures: isCase("result","some"), body },
  { kind: "function", name: "read", params: [["x","Option"]], returns: "u32", at: ["client.ts","6","1"],
    requires: [], ensures: when("x", ["some","v",["eq","result","v"]]),
    body: match("x", [["some","v","v"],["none",null,["literal","u32","0"]]]) },
], { choices: choices.digest });
client.capabilities.push("sums", "machine", "branches", "loops", "loopControl");
client.types.Option = { kind: "optional", value: "u32" };
const consume = { method: "verify", params: { document: client, imports: [choices] } };
const [accepted] = batch(tool, [consume]) as [{success: boolean}];
assert.equal(accepted.success, true, JSON.stringify(accepted));
compareClients(consume, accepted);
client.types.Option = { kind: "optional", value: "i32" };
const [mismatch] = batch(tool, [consume]) as [{success: boolean; diagnostics: {message: string}[]}];
assert.equal(mismatch.success, false);
assert.match(mismatch.diagnostics[0].message, /incompatible signature/);
compareClients(consume, mismatch);

// Equal payload types do not identify a variant arm. The error payload
// of an expected value may have a different type from its value payload.
const construct = model("construct", "typescript", [
  { kind: "function", name: "failure", at: body.at, params: [["n","i32"]], returns: "Reply",
    requires: [], body: make("Reply","error","n"),
    ensures: ["all",isCase("result","error"),when("result",["error","v",["eq","v","n"]])] },
  { kind: "function", name: "second", at: body.at, params: [["n","u32"]], returns: "Choice",
    requires: [], body: make("Choice","alternative<1>","n"),
    ensures: ["all",isCase("result","alternative<1>"),when("result",["alternative<1>","v",["eq","v","n"]])] },
]);
construct.types.Reply = { kind: "expected", value: "u32", error: "i32" };
construct.types.Choice = { kind: "variant", alternatives: ["u32","u32"] };
construct.capabilities.push("machine", "sums");
const builders = { method: "verify", params: { document: construct, imports: [] } };
const [built] = batch(tool, [builders]) as [{success: boolean}];
assert.equal(built.success, true, JSON.stringify(built));
compareClients(builders, built);
construct.declarations[1] = { ...construct.declarations[1], body: make("Choice","alternative<0>","n") };
const [wrongArm] = batch(tool, [builders]) as [{success: boolean}];
assert.equal(wrongArm.success, false);
assert.match(JSON.stringify(wrongArm), /UNRESOLVED/);

// Both break arguments read the old tuple. The second captures i before
// the first replaces it with zero. The normal exit keeps the empty option.
const zero = ["literal","u32","0"] as const;
const capture: StructuredLoop = {
  kind: "loop", at: body.at, state: [["i","u32","n"],["p","Option",make("Option","none",null)]],
  invariants: [["eq","i","n"],isCase("p","none")], decreases: "i", while: ["gt","i",zero],
  body: { kind: "break", at: body.at, values: [zero,make("Option","some","i")] },
  after: { kind: "return", at: body.at, value: match("p",[["none",null,zero],["some","v","v"]]) },
};
const snapshot = model("snapshot", "typescript", [
  { kind: "function", name: "capture", at: body.at, params: [["n","u32"]], returns: "u32",
    requires: [], body: capture, ensures: ["eq","result","n"] },
]);
snapshot.types.Option = { kind: "optional", value: "u32" };
snapshot.capabilities.push("machine", "sums", "branches", "loops", "loopControl");
const runCapture = { method: "verify", params: { document: snapshot, imports: [] } };
const [captured] = batch(tool, [runCapture]) as [{success: boolean}];
assert.equal(captured.success, true, JSON.stringify(captured));
compareClients(runCapture, captured);
capture.body = { kind: "break", at: body.at, values: [zero,make("Option","some",zero)] };
const [lost] = batch(tool, [runCapture]) as [{success: boolean}];
assert.equal(lost.success, false);
assert.match(JSON.stringify(lost), /UNRESOLVED/);

function nested(depth: number, level = 1): StructuredLoop {
  const name = "i" + level;
  const step = (index: number) => ["sub","i" + index,["literal","u32","1"]];
  return {
    kind: "loop", at: body.at, state: [[name,"u32","n"]], invariants: [["le",name,"n"]],
    decreases: name, while: ["gt",name,["literal","u32","0"]],
    body: level < depth ? nested(depth, level + 1) : { kind: "continue", at: body.at, values: [step(level)] },
    after: level === 1 ? { kind: "return", at: body.at, value: name }
                       : { kind: "continue", at: body.at, values: [step(level - 1)] },
  };
}
for (const depth of [4, 5]) {
  const document = model("depth", "typescript", [
    { kind: "function", name: "run", at: body.at, params: [["n","u32"]], returns: "u32",
      requires: [], body: nested(depth), ensures: ["eq","result",["literal","u32","0"]] },
  ]);
  document.capabilities.push("machine", "branches", "loops", "loopControl");
  const call = { method: "verify", params: { document, imports: [] } };
  const [answer] = batch(tool, [call]) as [{success: boolean; diagnostics: {message: string}[]}];
  assert.equal(answer.success, depth === 4, JSON.stringify(answer));
  if (depth === 5) assert.match(answer.diagnostics[0].message, /loop nesting budget exceeded/);
  compareClients(call, answer);
}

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

// The provider requires x = y. Applying it at (x, x) leaves x = x.
// Both local witnesses are true. Only the first has the requested type.
const conditional = addition("Z", ["conditional.src", "1", "1"]);
conditional.requires = ["eq", "x", "y"];
const [lemma] = batch(tool, [{ method: "pack", params: {
  document: model("conditional", "typescript", [conditional]), imports: [],
} }]) as [Provider];
assert.equal(lemma.format, "cppl-vir-package-1");
for (const variable of ["x", "y"]) {
  const witness = addition("Z", ["caller.src", "1", "1"]);
  witness.name = "witness";
  witness.claim = ["eq", variable, variable];
  const target = addition("Z", ["caller.src", "2", "1"]);
  target.by = { law: "conditional/commute_Z", arguments: ["x", "x"], premise: witness.name };
  target.claim = ["eq", ["add", "x", "x"], ["add", "x", "x"]];
  const document = model("caller", "rust", [witness, target], { conditional: lemma.digest });
  const [answer] = batch(tool, [{ method: "verify", params: { document, imports: [lemma] } }]) as [{ success: boolean }];
  assert.equal(answer.success, variable === "x", JSON.stringify(answer));
}

for (const language of ["c", "cpp", "rust", "typescript"] as const) {
  const document = model("consumer", language, [
    { ...addition("Z", ["example.src", "1", "1"]), kind: "obligation", by: "billing_v1/invoice_order" },
  ], { billing_v1: finance.digest });
  const call = { method: "verify", params: { document, imports: [checked, finance] } };
  const [result] = batch(tool, [call]) as [{ success: boolean; sourceCorrespondence: string }];
  assert.equal(result.success, true, JSON.stringify(result));
  assert.equal(result.sourceCorrespondence, "UNVERIFIED");
  compareClients(call, result);
  document.semantics.signedOverflow = "wrap";
  const [invalid] = batch(tool, [call]) as [{success: boolean}];
  assert.equal(invalid.success, false);
}

// Addition closes by definitional equality before cache lookup. The net
// contract also requires linear arithmetic, which exercises checked recall.
const fast = { method: "verify", params: { document: algebra(), imports: [] } };
const repeated = { method: "verify", params };
const [initial, again, cold, warm, stats] = batch(tool,
  [fast, fast, repeated, repeated, { method: "cache.stats", params: {} }]) as
  [unknown, unknown, {success: boolean}, unknown, {checkedHits: string}];
assert.deepEqual(initial, again);
assert.equal(cold.success, true);
assert.deepEqual(warm, cold);
assert.ok(Number(stats.checkedHits) > 0, JSON.stringify(stats));

// Each edit changes a serialized field while the consumer pin stays fixed.
// Follow the batch with an intact request to check recovery within a session.
const vectors: string[] = [];
function mutate(value: unknown): void {
  if (!value || typeof value !== "object") return;
  for (const [key, current] of Object.entries(value)) {
    if (typeof current === "string" && current.length > 0) {
      const owner = value as Record<string, unknown>;
      owner[key] = current + "!";
      vectors.push(JSON.stringify({ jsonrpc: "2.0", id: String(vectors.length), method: "replay",
        params: { bundle: archive, digest: pin } }));
      owner[key] = current;
    } else mutate(current);
  }
}
const pin = archive.digest;
mutate(archive);
assert.ok(vectors.length > 30);
vectors.push(JSON.stringify({ jsonrpc: "2.0", id: "after", method: "replay",
  params: { bundle: archive, digest: pin } }));
const trial = spawnSync(tool, ["serve"], {
  input: vectors.join("\n") + "\n", encoding: "utf8", maxBuffer: 8 * 1024 * 1024, timeout: 60000,
});
assert.equal(trial.status, 0, trial.stderr);
const replies = trial.stdout.trimEnd().split("\n").map(line => JSON.parse(line));
assert.equal(replies.length, vectors.length);
const after = replies.pop();
assert.equal(after.id, "after");
assert.equal(after.result.success, true);
replies.forEach((reply, index) => {
  assert.equal(reply.id, String(index));
  assert.equal(reply.error?.code, -32602);
  assert.ok(!Object.hasOwn(reply, "result"));
});
