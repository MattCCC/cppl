import Mathlib
import Extract
open Lean Meta

-- No specialization, instance synthesis, simplification or proof search.
-- Ask Lean about the domain of every product in the original telescope.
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
    let roles ← withoutModifyingState do
      forallTelescope info.type fun xs _ => do
        let mut roles := ""
        for x in xs do
          let decl ← x.fvarId!.getDecl
          let role ← if ← isProp decl.type then pure 'h'
                     else if decl.type.isProp then pure 'p'
                     else if decl.type.isSort then pure 't'
                     else if decl.binderInfo.isInstImplicit then pure 'i'
                     else if decl.type.isForall then pure 'f'
                     else pure 'v'
          roles := roles.push role
        return roles
    out.putStrLn (atom n.toString ++ "\t" ++ (if roles.isEmpty then "-" else roles))
  out.flush
