// A tiny adapter for declared exact-integer operations on bigint cents.
// Run with node billing.ts <algebra digest> [native digest].
type Term = string | readonly Term[];
const integer = (value: bigint): Term => ["literal", "Z", value.toString()];
const zero = integer(0n);
const net = ["sub", "gross", "fee"];
const digest = process.argv[2];
if (!digest || !/^[0-9a-f]{64}$/.test(digest)) throw Error("expected an algebra digest");
const declarations: Record<string, unknown>[] = [
  {
    kind: "function", name: "net", at: ["billing.ts", "6", "7"],
    params: [["gross", "Cents"], ["fee", "Cents"]], returns: "Cents",
    requires: [["le", zero, "fee"], ["le", "fee", "gross"]],
    ensures: ["all", ["ge", "result", zero], ["le", "result", "gross"]],
    body: net,
  },
  {
    kind: "obligation", name: "invoice_order", at: ["billing.ts", "18", "5"],
    params: [["x", "Cents"], ["y", "Cents"]], requires: null,
    claim: ["eq", ["add", "x", "y"], ["add", "y", "x"]],
    by: "algebra/sum_commutes",
  },
];
const imports: Record<string, string> = { algebra: digest };
const capabilities = ["math", "laws", "contracts", "imports"];
const native = process.argv[3];
if (native !== undefined) {
  if (!/^[0-9a-f]{64}$/.test(native)) throw Error("expected a native digest");
  imports.native = native;
  capabilities.push("machine", "calls");
  // The host must validate both unsigned inputs before this boundary.
  const capped = ["call", "native/minimum", ["quoted", "limit"]];
  declarations.push({
    kind: "function", name: "cap_fee", at: ["billing.ts", "32", "9"],
    params: [["quoted", "u32"], ["limit", "u32"]], returns: "u32",
    requires: [], ensures: ["le", "result", "limit"], body: capped,
  });
}
console.log(JSON.stringify({
  format: "cppl-vir-1", module: "billing", frontend: "typescript",
  semantics: {
    "abnormalExit": "none",
    "effects": "none",
    "evaluation": "pure-selected-branch",
    "floating": "ieee754-rne",
    "implementationDefined": "resolved",
    "integers": "Z-N-fixed-width",
    "lifetime": "values-only",
    "memory": "none",
    "nullability": "no-references",
    "ownership": "none",
    "signedOverflow": "undefined",
    "undefinedBehavior": "prove-defined",
    "unsignedOverflow": "modulo"
  },
  capabilities,
  unsupported: ["number", "memory", "exceptions", "async"],
  types: { Cents: "Z" }, imports, declarations,
}));
