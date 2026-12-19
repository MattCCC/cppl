import { addition, model, type Model } from "./vir.ts";

// A concrete library per domain. Publish only after pack confirms every Law.
export function algebra(): Model {
  return model("arithmetic_v1", "typescript", [
    addition("Z", ["arithmetic.src", "1", "1"]),
    addition("N", ["arithmetic.src", "2", "1"]),
  ]);
}

// Exact cents. The caller must enforce the declared preconditions.
export function billing(digest: string): Model {
  const zero = ["literal", "Z", "0"];
  return model("billing_v1", "typescript", [
    { ...addition("Z", ["billing.src", "1", "1"]), name: "invoice_order", by: "arithmetic_v1/commute_Z" },
    { kind: "function", name: "net", at: ["billing.src", "2", "1"],
      params: [["gross", "Z"], ["fee", "Z"]], returns: "Z",
      requires: [["le", zero, "fee"], ["le", "fee", "gross"]],
      ensures: ["all", ["ge", "result", zero], ["le", "result", "gross"]],
      body: ["sub", "gross", "fee"] },
  ], { arithmetic_v1: digest });
}
