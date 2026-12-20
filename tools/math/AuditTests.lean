import Extract

open Lean

-- Reconstruct enough of the real environment to distinguish an invalid
-- proof from a missing dependency. Each probe starts with the same state.
private def auditTests : CoreM Unit := do
  let source := (← getEnv).toKernelEnv
  let kernel := (← mkEmptyEnvironment 0).toKernelEnv
  let bootstrap : CheckM Unit := do
    visitProof source ``True.intro
    visitProof source ``False
  let (_, ready) ← bootstrap.run { kernel }
  let probe := fun (ty : Name) => checkDeclaration (.thmDecl {
    name := `CPPLTest.probe
    levelParams := []
    type := mkConst ty
    value := mkConst ``True.intro
  })
  let _ ← (probe ``True).run ready
  let mustReject := fun (label : String) (attempt : CheckM Unit) => do
    let rejected ← try
      let _ ← attempt.run ready
      pure false
    catch _ => pure true
    unless rejected do throwError "unexpected acceptance of {label}"
  mustReject "invalid proof" (probe ``False)
  mustReject "missing dependency" (visitProof source `CPPLTest.missing)
  mustReject "unexpected axiom" (visitProof source ``sorryAx)

#eval auditTests
