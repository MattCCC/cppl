import Mathlib
import Extract
open Lean Meta

-- Classify nested products before erasing any binder syntax. The same
-- de Bruijn subterm can occur at different types in different scopes.
private partial def collectProducts (e : Expr) (out : String) : MetaM String := do
  if (e.find? fun t => t.isForall || t.isLambda).isNone then return out
  match e with
  | .forallE n t b bi =>
    let proof ← isProp t
    let code := if ← isProp e then (if proof then 'h' else 'q') else (if proof then 'd' else 'f')
    let out ← collectProducts t (out.push code)
    withLocalDecl n bi t fun x => collectProducts (b.instantiate1 x) out
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let body := b.instantiate1 x
      let proof ← isProp t
      let result ← inferType body
      let family := result.isSort && !result.isProp
      let code := if proof then 'p' else if family then 'a' else 'l'
      let out ← collectProducts t (out.push code)
      collectProducts body out
  | .app _ _ =>
    let mut out ← collectProducts e.getAppFn out
    for a in e.getAppArgs do out ← collectProducts a out
    return out
  | .mdata _ b | .proj _ _ b => collectProducts b out
  | .letE n t v b _ =>
    let out ← collectProducts t out
    let out ← collectProducts v out
    withLetDecl n t v fun x => collectProducts (b.instantiate1 x) out
  | _ => return out

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "CPPL_OUTPUT" | throwError "output"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    let .thmInfo _ := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[idx.toNat]! != `Extract then names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing declaration {n}"
    let tags ← withoutModifyingState do
      forallTelescope info.type fun xs goal => do
        let mut tags := ""
        for x in xs do
          let entry ← x.fvarId!.getDecl
          tags ← collectProducts entry.type tags
        collectProducts goal tags
    out.putStrLn (atom n.toString ++ "\t" ++ (if tags.isEmpty then "-" else tags))
  out.flush
