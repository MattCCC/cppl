import Extract

open Lean

-- Reconstruct the two complete source namespaces from the kernel's public
-- environment. No name or dependency is accepted from a candidate table.
private def replayCollections : IO Unit := do
  let some output ← IO.getEnv "CPPL_FAMILY_REPLAY" | throw (IO.userError "missing output")
  let env ← importModules #[{module := `Mathlib}] {}
  let mut names := #[]
  for (n, ci) in env.constants do
    if !n.isInternalOrNum && (n.toString.startsWith "Vector." || n.toString.startsWith "Multiset.") then
      if let .thmInfo _ := ci then names := names.push n
  let roots := names.qsort Name.lt
  let checked ← replayPublic env.toKernelEnv roots
  IO.FS.withFile output .write fun out => do
    for n in roots do
      let some (.thmInfo info) := checked.find? n | throw (IO.userError s!"missing theorem {n}")
      let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"missing module {n}")
      let src := env.header.moduleNames[idx.toNat]!
      out.putStrLn (String.intercalate "\t" ["D1", "lean", atom n.toString, atom src.toString,
        encode info.type, deps info.type, deps info.value])

#eval replayCollections
