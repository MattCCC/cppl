import Mathlib
import Extract
open Lean Meta

-- Companion to D1. Preserve the formal order of level binders even for
-- variables appearing only in a constant's implicit universe arguments.
private def universes (ci : ConstantInfo) : String :=
  if ci.levelParams.isEmpty then "-"
  else String.intercalate "," (ci.levelParams.map fun u => atom u.toString)

private def category (env : Environment) (ci : ConstantInfo) : String :=
  if isClass env ci.name then "class" else
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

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
  let mut used : NameSet := {}
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing declaration {n}"
    out.putStrLn ("T\t" ++ atom n.toString ++ "\t" ++ universes (.thmInfo info))
    for k in info.type.getUsedConstants do used := used.insert k
  for k in used.toArray.qsort Name.lt do
    let some ci := env.find? k | throwError "missing symbol {k}"
    let some idx := env.getModuleIdxFor? k | throwError "missing module {k}"
    let origin := atom env.header.moduleNames[idx.toNat]!.toString
    let safety := if ci.isUnsafe || ci.isPartial then "unsafe" else "safe"
    out.putStrLn (String.intercalate "\t" ["S", atom k.toString, universes ci,
      category env ci, origin, safety, encode ci.type, deps ci.type])
  out.flush
