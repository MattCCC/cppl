import Lean

-- T1 is a side table. No upstream body or dependency carries proof authority
-- into C++L. Hash-cons by structural equality, including binder information.
open Lean

def escapeField (s : String) : String :=
  (((((s.replace "%" "%25").replace "\t" "%09").replace "\n" "%0A").replace " " "%20").replace "," "%2C").replace "\r" "%0D"

def key (n : Name) : String := escapeField n.toString

def visibility : BinderInfo → String
  | .default => "e"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "j"

structure Dag where
  ids : Std.HashMap ExprStructEq Nat := {}
  data : Array String := #[]

abbrev Build := StateT Dag IO

partial def visit (e : Expr) : Build String := do
  if let some id := (← get).ids[ExprStructEq.mk e]? then return toString id
  let row ← match e with
    | .forallE n t b bi => pure ["p", visibility bi, key n, ← visit t, ← visit b]
    | .lam n t b bi => pure ["l", visibility bi, key n, ← visit t, ← visit b]
    | .letE n t v b nd => pure ["d", key n, toString nd, ← visit t, ← visit v, ← visit b]
    | .bvar n => pure ["v", toString n]
    | .const n us => pure (["c", key n] ++ us.map (fun u => escapeField (toString u)))
    | .app f x => pure ["a", ← visit f, ← visit x]
    | .lit (.natVal n) => pure ["n", toString n]
    | .lit (.strVal s) => pure ["s", escapeField s]
    | .mdata _ b => return ← visit b
    | .sort u => pure ["u", escapeField (toString u)]
    | .proj n i b => pure ["r", key n, toString i, ← visit b]
    | .mvar .. | .fvar .. => throw (IO.userError "open declaration")
  let id := (← get).data.size
  modify fun s => { ids := s.ids.insert e id, data := s.data.push (String.intercalate "," row) }
  return toString id

def form : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "constructor"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"

def dump (env : Environment) (n : Name) : IO Unit := do
  let some info := env.find? n | throw (IO.userError s!"missing constant {n}")
  let some mid := env.getModuleIdxFor? n | throw (IO.userError s!"missing module for {n}")
  let build : Build (String × String) := do
    let ty ← visit info.type
    let body ← match info.value? true with
      | none => pure "-"
      | some v => visit v
    return (ty, body)
  let ((ty, body), dag) ← build.run {}
  let origin := key env.header.moduleNames[mid.toNat]!
  let params := String.intercalate "," (info.levelParams.map key)
  IO.println (String.intercalate "\t" ["T1", "lean", key n, origin, form info, params,
    ty, body, String.intercalate " " dag.data.toList])

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {} (leakEnv := true)
  let mut work : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    if let .thmInfo _ := ci then work := work.push n
  let mut seen : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw (IO.userError s!"missing dependency {n}")
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then work := work.push dep
  let mut names : Array Name := #[]
  for n in seen do names := names.push n
  for n in names.qsort Name.lt do dump env n
