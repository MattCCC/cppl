import Lean

open Lean

def atom (s : String) : String :=
  (((((s.replace "%" "%25").replace "\t" "%09").replace "\n" "%0A").replace " " "%20").replace "," "%2C").replace "\r" "%0D"

def deps (e : Expr) : String :=
  let names := (e.getUsedConstants.map fun n => atom n.toString).qsort (· < ·)
  if names.isEmpty then "-" else String.intercalate "," names.toList

partial def encode (e : Expr) : String :=
  match e with
  | .forallE n t b bi =>
    let k := match bi with
      | .default => "p" | .implicit => "h" | .strictImplicit => "s" | .instImplicit => "j"
    k ++ ":" ++ atom n.toString ++ " " ++ encode t ++ " " ++ encode b
  | .bvar n => "v:" ++ toString n
  | .const n us => "c:" ++ atom n.toString ++
      (if us.isEmpty then "" else "@" ++ atom (toString us))
  | .app .. =>
    let args := e.getAppArgs
    "a:" ++ toString args.size ++ " " ++ encode e.getAppFn ++ " " ++
      String.intercalate " " (args.toList.map encode)
  | .lit (.natVal n) => "n:" ++ toString n
  | .mdata _ b => encode b
  | .sort u => "u:" ++ atom (toString u)
  | .lam n t b _ => "l:" ++ atom n.toString ++ " " ++ encode t ++ " " ++ encode b
  | .letE n t v b _ => "d:" ++ atom n.toString ++ " " ++ encode t ++ " " ++ encode v ++ " " ++ encode b
  | .proj n i b => "r:" ++ atom n.toString ++ ":" ++ toString i ++ " " ++ encode b
  | _ => "unsupported"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := (args.headD "Mathlib").toName
  let env ← importModules #[{module := mod}] {} (leakEnv := true)
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if !n.isInternalOrNum then
      if let .thmInfo _ := ci then names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throw (IO.userError "missing theorem")
    let some idx := env.getModuleIdxFor? n | throw (IO.userError "missing module")
    let src := env.header.moduleNames[idx.toNat]!
    IO.println (String.intercalate "\t" ["D1", "lean", atom n.toString, atom src.toString,
      encode info.type, deps info.type, deps info.value])
