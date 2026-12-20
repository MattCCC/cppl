import Mathlib
import Extract
open Lean Meta

namespace CPPLLogic

-- Specialize only leading propositions and their Decidable instances.
-- All remaining binders, including the original hypotheses, stay in the
-- inferred result. No proof body or decision procedure is imported.
partial def applyProps (proof ty : Expr) (n : Nat) : MetaM Expr := do
  if ty.isForall then
    let dom := ty.bindingDomain!
    if dom == mkSort .zero then
      if n >= 8 then throwError "arity"
      let name := Name.mkSimple (String.singleton (Char.ofNat (97+n)))
      return ← withLocalDeclD name (mkConst ``Bool) fun b => do
        let p ← mkEq b (mkConst ``Bool.true)
        let body ← applyProps (mkApp proof p) (ty.bindingBody!.instantiate1 p) (n+1)
        mkLambdaFVars #[b] body
    if ty.binderInfo.isInstImplicit && dom.isAppOf ``Decidable then
      let inst ← synthInstance dom
      return ← applyProps (mkApp proof inst) (ty.bindingBody!.instantiate1 inst) n
  if n < 2 then throwError "arity"
  return proof

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "CPPL_OUTPUT" | throwError "output"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    let .thmInfo info := ci | continue
    if !info.type.isForall || info.type.bindingDomain! != mkSort .zero then continue
    if !n.toString.toList.all (fun c => c.isAlphanum || "_.'@".toList.contains c) then continue
    names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing"
    let some idx := env.getModuleIdxFor? n | continue
    let src := env.header.moduleNames[idx.toNat]!
    let value ← withoutModifyingState do
      try
        let p := mkConst n (info.levelParams.map fun _ => .zero)
        let proof ← applyProps p (← inferType p) 0
        check proof
        let ty ← inferType proof
        if ty.hasMVar || ty.hasFVar || ty.hasLooseBVars then throwError "open"
        return some ty
      catch _ => return none
    let some result := value | continue
    out.putStrLn (String.intercalate "\t" ["D1", "lean", "LogicBool." ++ n.toString,
      atom src.toString, encode result, deps result, atom n.toString])
  out.flush
end CPPLLogic
