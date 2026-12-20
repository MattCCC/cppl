// Node with TypeScript stripping. Uses the locally selected cppl-vir executable.
import { spawnSync } from "node:child_process";
import { verify, type KeyObject } from "node:crypto";

export type Language = "c" | "cpp" | "rust" | "typescript";
export type Domain = "N" | "Z";
export type Term = string | readonly (Term | null)[];
export type KernelTerm = string | { bytes: string } | readonly KernelTerm[];
export type Location = [string, string, string];
export type Scalar = Domain | "bool" | "f32" | "f64" | `${"i" | "u"}${8 | 16 | 32 | 64}`;
export type Sum =
  | { kind: "optional"; value: Scalar }
  | { kind: "expected"; value: Scalar; error: Scalar }
  | { kind: "variant"; alternatives: Scalar[] };
export type Label = "some" | "none" | "error" | "value" | "valueless" | `alternative<${number}>`;
export type Arm = [Label, string | null, Term];
export type StructuredLoop = {
  kind: "loop"; at: Location; state: [string, string, Term][]; invariants: Term[];
  decreases: Term | null; while: Term; body: Control; after: Control;
};
export type Control =
  | StructuredLoop
  | { kind: "if"; at: Location; condition: Term; then: Control; else: Control }
  | { kind: "break" | "continue"; at: Location; values?: Term[] }
  | { kind: "return"; at: Location; value: Term };

export const isCase = (subject: string, label: Label): Term => ["is", subject, label];
export const when = (subject: string, [label, binder, claim]: Arm): Term =>
  ["when", subject, label, binder, claim];
export const match = (subject: string, arms: Arm[]): Term => ["match", subject, arms];
export const make = (type: string, label: Label, payload: Term | null): Term =>
  ["make", type, label, payload];
export type Law = {
  kind: "law" | "obligation"; at: Location; name: string;
  params: [string, string][]; requires: Term | null; claim: Term;
  by: null | string | { law: string; arguments: Term[]; premise?: string };
};
export type Provider = {
  format: "cppl-vir-package-1"; digest: string; verifier: string;
  kernel: string; core: string; document: Model;
};
export type Model = {
  format: "cppl-vir-1"; module: string; frontend: string;
  semantics: Record<string, string>; capabilities: string[]; unsupported: string[];
  imports: Record<string, string>; types: Record<string, string | Sum>;
  declarations: (Law | Record<string, unknown>)[];
};
export type Profile = {
  verifier: string; kernel: string; core: string; package: string;
  semantics: Record<string, string>; capabilities: string[];
};

// Explicit subsets for externally specified logical contracts only. Frontends
// must establish how input source operations map into the selected subset.
export const unsupported = {
  c: ["pointers", "volatile", "unsequencedEffects", "implicitConversions"],
  cpp: ["references", "exceptions", "overloads", "destructors"],
  rust: ["borrow", "panic", "wrapping", "unsafe", "drop"],
  typescript: ["number", "coercions", "exceptions", "async", "objects"],
};
const semantics = {
  abnormalExit: "none", effects: "none", evaluation: "pure-selected-branch",
  floating: "ieee754-rne", implementationDefined: "resolved", integers: "Z-N-fixed-width",
  lifetime: "values-only", memory: "none", nullability: "no-references", ownership: "none",
  signedOverflow: "undefined", undefinedBehavior: "prove-defined", unsignedOverflow: "modulo",
};

export function model(module: string, frontend: Language, declarations: Model["declarations"],
                      imports: Record<string, string> = {}): Model {
  return { format: "cppl-vir-1", module, frontend, imports, declarations, types: {},
    semantics: { ...semantics }, capabilities: ["math", "laws", "contracts", "imports", "lawArguments"],
    unsupported: [...unsupported[frontend]] };
}

// Finite specialization. No evidence is shared between different types.
export function addition(domain: Domain, at: Location): Law {
  if (domain !== "N" && domain !== "Z") throw Error("expected a mathematical domain");
  return { kind: "law", name: "commute_" + domain, params: [["x", domain], ["y", domain]],
    requires: null, at, claim: ["eq", ["add", "x", "y"], ["add", "y", "x"]], by: null };
}

export function record(identity: string, ...components: KernelTerm[]): KernelTerm {
  return ["value", { bytes: identity }, ...components];
}

export function indexed(extent: bigint, type: KernelTerm): KernelTerm {
  if (extent <= 0n) throw Error("expected positive extent");
  return ["indexed", extent.toString(), type];
}

export function compatibility(profile: Profile, provider: Provider): string[] {
  const issues: string[] = [];
  if (profile.package !== provider.format) issues.push("format");
  for (const key of ["verifier", "kernel", "core"] as const)
    if (profile[key] !== provider[key]) issues.push(key);
  const input = provider.document.semantics;
  for (const key of new Set([...Object.keys(input), ...Object.keys(profile.semantics)]))
    if (input[key] !== profile.semantics[key]) issues.push("semantics." + key);
  for (const capability of provider.document.capabilities)
    if (!profile.capabilities.includes(capability)) issues.push("capabilities." + capability);
  return issues.sort();
}

// Pin the publisher key and release digest out of band. Always submit the
// returned provider to the verifier as part of the actual consumer request.
export function authenticated(bytes: Buffer, signature: Buffer, key: KeyObject,
                              module: string, digest: string): Provider {
  if (bytes.length > 2097152 || key.type !== "public" || key.asymmetricKeyType !== "ed25519" ||
      !verify(null, bytes, key, signature)) throw Error("publisher authentication failed");
  const provider: Provider = JSON.parse(bytes.toString("utf8"));
  const text = JSON.stringify(provider);
  if (!(bytes.equals(Buffer.from(text)) || bytes.equals(Buffer.from(text + "\n"))) ||
      provider.format !== "cppl-vir-package-1" || provider.document.module !== module ||
      !/^[0-9a-f]{64}$/.test(digest) || provider.digest !== digest)
    throw Error("unexpected release");
  return provider;
}

export type Call = { method: string; params: Record<string, unknown> };

// One isolated session per batch. A result can contain success=false or
// conditional claims. Inspect it before using any artifact.
export function batch(tool: string, calls: Call[]): unknown[] {
  if (!calls.length) return [];
  const input = calls.map(({method, params}, i) =>
    JSON.stringify({ jsonrpc: "2.0", id: String(i), method, params }) + "\n").join("");
  const child = spawnSync(tool, ["serve"], {
    input, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, timeout: 60000,
  });
  if (child.error) throw child.error;
  if (child.status !== 0) throw Error("VIR transport failed");
  const lines = child.stdout.trimEnd().split("\n");
  if (lines.length !== calls.length) throw Error("incomplete VIR response");
  return lines.map((line, i) => {
    const reply = JSON.parse(line);
    if (reply.jsonrpc !== "2.0" || reply.id !== String(i)) throw Error("invalid VIR response");
    if (reply.error) throw Error(JSON.stringify(reply.error));
    if (!Object.hasOwn(reply, "result")) throw Error("missing VIR result");
    return reply.result;
  });
}
