import Mathlib
import Extract
open Lean Meta

namespace CPPLSpecialize

-- Check the concrete operations used by the Boolean decoder in this environment.
example (a b : Bool) : a + b = Bool.xor a b := by decide +revert
example (a b : Bool) : a - b = Bool.xor a b := by decide +revert
example (a b : Bool) : a * b = (a && b) := by decide +revert
example (a : Bool) : -a = a := by decide +revert
example (a b : Bool) : min a b = (a && b) := by decide +revert
example (a b : Bool) : max a b = (a || b) := by decide +revert
example (a b : Bool) : HImp.himp a b = (!a || b) := by decide +revert
example (a : Bool) : HasCompl.compl a = (!a) := by decide +revert
example : (⊤ : Bool) = true := rfl
example : (⊥ : Bool) = false := rfl
example : (0 : Bool) = false := rfl
example : (1 : Bool) = true := rfl

-- Recover the standard instance at the concrete type. Never discard an
-- instance argument just because the head symbol has a familiar name.
partial def canonical (e : Expr) : MetaM Expr := do
  if e.isForall then
    return ← forallTelescope e fun xs body => do
      let body ← canonical body
      let mut out := body
      for x in xs.reverse do
        let decl ← x.fvarId!.getDecl
        out := .forallE decl.userName (← canonical decl.type) (out.abstract #[x]) decl.binderInfo
      return out
  if !e.isApp then return e
  let fn := e.getAppFn
  let mut args := e.getAppArgs
  let mut ty ← inferType fn
  for i in [:args.size] do
    let a := args[i]!
    if !ty.isForall then throwError "application"
    if ty.binderInfo.isInstImplicit then
      let std ← synthInstance ty.bindingDomain!
      unless ← isDefEq a std do throwError "nonstandard"
      args := args.set! i std
    else
      args := args.set! i (← canonical a)
    ty := ty.bindingBody!.instantiate1 a
  return mkAppN fn args

def instantiate (info : TheoremVal) (carrier : Name) : MetaM Expr := do
  let mut proof := mkConst info.name (info.levelParams.map fun _ => .zero)
  let mut ty ← inferType proof
  unless ty.isForall && ty.bindingDomain! == mkSort (.succ .zero) do throwError "carrier"
  proof := mkApp proof (mkConst carrier)
  ty := ty.bindingBody!.instantiate1 (mkConst carrier)
  while ty.isForall && ty.binderInfo.isInstImplicit do
    let inst ← synthInstance ty.bindingDomain!
    proof := mkApp proof inst
    ty := ty.bindingBody!.instantiate1 inst
  unless ty.isForall && ty.bindingDomain! == mkConst carrier do throwError "binder"
  let result ← canonical ty
  if result.hasMVar || result.hasFVar || result.hasLooseBVars then throwError "open"
  check proof
  unless ← isDefEq (← inferType proof) result do throwError "type mismatch"
  return result

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "CPPL_OUTPUT" | throwError "output"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let booleans := (← IO.getEnv "CPPL_BOOLEAN") == some "1"
  let intervals := (← IO.getEnv "CPPL_INTERVALS") == some "1"
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    if intervals then
      if n.getPrefix != ``Set then continue
    else if !n.getPrefix.isAnonymous then continue
    let .thmInfo info := ci | continue
    if !info.type.isForall || !info.type.bindingDomain!.isSort then continue
    if intervals && !info.type.getUsedConstants.any (fun key =>
        #[``Set.Icc, ``Set.Ico, ``Set.Ioc, ``Set.Ioo, ``Set.Ici, ``Set.Iic, ``Set.Iio, ``Set.Ioi].contains key) then
      continue
    names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing"
    let some idx := env.getModuleIdxFor? n | continue
    let src := env.header.moduleNames[idx.toNat]!
    for carrier in (if intervals then [``Int] else if booleans then [``Bool] else [``Int, ``Nat]) do
      let value ← withoutModifyingState do
        try return some (← instantiate info carrier)
        catch _ => return none
      let some result := value | continue
      let id := if intervals then "IntervalInt." ++ n.getString!
        else "Generic" ++ carrier.toString ++ "." ++ n.toString
      out.putStrLn (String.intercalate "\t" ["D1", "lean", id, atom src.toString,
        encode result, deps result, atom n.toString])
  out.flush
end CPPLSpecialize
