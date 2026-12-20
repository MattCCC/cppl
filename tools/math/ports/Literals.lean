import Mathlib
import Extract
open Lean

-- Match Extract.encode traversal order, including repeated arguments of
-- shared applications. Only fill the unsupported slots, never modify D1.
partial def stringSlots (e : Expr) (out : Array String) : Array String :=
  match e with
  | .forallE _ a b _ | .lam _ a b _ => stringSlots b (stringSlots a out)
  | .letE _ t v b _ => stringSlots b (stringSlots v (stringSlots t out))
  | .app f a => stringSlots a (stringSlots f out)
  | .proj _ _ x | .mdata _ x => stringSlots x out
  | .lit (.strVal s) =>
    out.push ("utf8:" ++ String.intercalate "." (s.toUTF8.data.toList.map toString))
  | .bvar .. | .const .. | .lit (.natVal _) | .sort .. => out
  | _ => out.push "unresolved"

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "CPPL_OUTPUT" | throwError "output"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    let .thmInfo info := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[idx.toNat]! == `Extract then continue
    if (info.type.find? (fun e => match e with
        | .lit (.strVal _) => true
        | _ => false)).isSome then names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing declaration {n}"
    let slots := stringSlots info.type #[]
    if slots.contains "unresolved" then throwError "unexpected expression {n}"
    out.putStrLn (atom n.toString ++ "\t" ++ String.intercalate " " slots.toList)
  out.flush
