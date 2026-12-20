import Lean

-- Replay the public proof closure with the pinned Lean kernel. Work with
-- kernel names directly. Private declarations in different modules may
-- have the same normalized user name.
open Lean

structure Audit where
  kernel : Kernel.Environment
  visited : NameSet := {}
  axioms : NameSet := {}
  generated : NameSet := {}

abbrev CheckM := StateRefT Audit IO

def checkDeclaration (decl : Declaration) : CheckM Unit := do
  let next ← modifyGet fun state =>
    match state.kernel.addDeclCore 0 decl none with
    | .ok kernel => (none, { state with kernel })
    | .error err => (some err, state)
  if let some err := next then throw (IO.userError (← err.toMessageData {} |>.toString))

partial def visitProof (source : Kernel.Environment) (n : Name) : CheckM Unit := do
  if (← get).visited.contains n then return
  let some info := source.find? n | throw (IO.userError s!"missing dependency {n}")
  if info.isUnsafe || info.isPartial then throw (IO.userError s!"unsafe dependency {n}")
  modify fun s => { s with visited := s.visited.insert n }
  match info with
  | .inductInfo family =>
    let mut group := []
    for ind in family.all do
      let some (.inductInfo entry) := source.find? ind | throw (IO.userError s!"missing inductive {ind}")
      modify fun s => { s with visited := s.visited.insert ind }
      let mut fields := []
      for c in entry.ctors do
        let some (.ctorInfo ctor) := source.find? c | throw (IO.userError s!"missing constructor {c}")
        fields := { name := c, type := ctor.type : Constructor } :: fields
      group := { name := ind, type := entry.type, ctors := fields.reverse : InductiveType } :: group
    for ind in group do
      for dep in ind.type.getUsedConstants do visitProof source dep
      for ctor in ind.ctors do
        for dep in ctor.type.getUsedConstants do visitProof source dep
        modify fun s => { s with generated := s.generated.insert ctor.name }
    checkDeclaration (.inductDecl family.levelParams family.numParams group.reverse false)
  | .quotInfo _ =>
    if !(← get).kernel.quotInit then
      visitProof source ``Eq
      checkDeclaration .quotDecl
    modify fun s => { s with generated := s.generated.insert n }
  | _ =>
    for dep in info.getUsedConstantsAsSet do visitProof source dep
    match info with
    | .ctorInfo _ | .recInfo _ => modify fun s => { s with generated := s.generated.insert n }
    | .axiomInfo a =>
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw (IO.userError s!"unexpected upstream axiom {n}")
      modify fun s => { s with axioms := s.axioms.insert n }
      checkDeclaration (.axiomDecl a)
    | .defnInfo d => checkDeclaration (.defnDecl d)
    | .thmInfo thm => checkDeclaration (.thmDecl thm)
    | .opaqueInfo op => checkDeclaration (.opaqueDecl op)
    | _ => throw (IO.userError s!"unhandled declaration {n}")

def replayPublic (source : Kernel.Environment) (names : Array Name) : IO Kernel.Environment := do
  let kernel := (← mkEmptyEnvironment 0).toKernelEnv
  let run : CheckM Unit := do
    for i in [:names.size] do
      visitProof source names[i]!
      if (i+1) % 10000 == 0 then IO.eprintln s!"Checked {i+1} theorem roots"
  let (_, audit) ← run.run { kernel }
  for n in audit.generated do
    let valid := match source.find? n, audit.kernel.find? n with
      | some (.ctorInfo x), some (.ctorInfo y) => x == y
      | some (.recInfo x), some (.recInfo y) => x == y
      | some (.quotInfo x), some (.quotInfo y) =>
        x.toConstantVal == y.toConstantVal && match x.kind, y.kind with
        | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
        | _, _ => false
      | _, _ => false
    unless valid do throw (IO.userError s!"inconsistent generated constant {n}")
  for ax in audit.axioms do IO.eprintln s!"axiom {ax}"
  IO.eprintln s!"Replayed {names.size} public theorems"
  return audit.kernel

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
  let audit := args == ["Mathlib", "--replay"]
  let checked ← if audit then replayPublic env.toKernelEnv (names.qsort Name.lt)
                else pure env.toKernelEnv
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := checked.find? n | throw (IO.userError s!"missing theorem {n}")
    let some idx := env.getModuleIdxFor? n | throw (IO.userError "missing module")
    let src := env.header.moduleNames[idx.toNat]!
    IO.println (String.intercalate "\t" ["D1", "lean", atom n.toString, atom src.toString,
      encode info.type, deps info.type, deps info.value])
