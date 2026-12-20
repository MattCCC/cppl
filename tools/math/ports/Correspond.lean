import Mathlib
import Extract
import CorrespondModels
import SchemaBridges
open Lean Meta

/- Rebuild the denotation of a parsed C++L statement. The input is a
   prefix tree with a closed vocabulary and lexical binder indices.
   Never parse input as Lean source or use the upstream theorem to fill a
   hole. The source signature enters only after reconstruction. -/
namespace CPPLCorrespondence

private def binary (op : String) (x y : Expr) : MetaM Expr := do
  match op with
  | "+" => mkAdd x y
  | "-" =>
    unless (← isDefEq (← inferType x) (mkConst ``Int)) do throwError "partial subtraction"
    mkSub x y
  | "*" => mkMul x y
  | "<" => mkAppM ``LT.lt #[x,y]
  | "<=" => mkAppM ``LE.le #[x,y]
  | ">" => mkAppM ``LT.lt #[y,x]
  | ">=" => mkAppM ``LE.le #[y,x]
  | "==" => mkEq x y
  | "!=" => mkAppM ``Ne #[x,y]
  | "&&" => pure (mkApp2 (mkConst ``And) x y)
  | "||" => pure (mkApp2 (mkConst ``Or) x y)
  | "<==>" => pure (mkApp2 (mkConst ``Iff) x y)
  | "==>" | "function" => mkArrow x y
  | "natSub" => pure (mkApp2 (mkConst ``Nat.sub) x y)
  | "natDiv" => pure (mkApp2 (mkConst ``Nat.div) x y)
  | "natMod" =>
    unless (← isDefEq (← inferType x) (mkConst ``Nat)) &&
        (← isDefEq (← inferType y) (mkConst ``Nat)) do throwError "expected naturals"
    mkAppM ``HMod.hMod #[x,y]
  | "euclidDiv" => pure (mkApp2 (mkConst ``Int.ediv) x y)
  | "euclidMod" => pure (mkApp2 (mkConst ``Int.emod) x y)
  | "truncDiv" => pure (mkApp2 (mkConst ``Int.tdiv) x y)
  | "truncMod" => pure (mkApp2 (mkConst ``Int.tmod) x y)
  | "call" => pure (mkApp x y)
  | _ => throwError "unknown target operation {op}"

private def levelName (i : Nat) : Name := Name.mkSimple s!"u{i}"

private partial def readExpr (tokens : Array String) (pos : Nat) (xs : Array Expr) :
    MetaM (Expr × Nat) := do
  let some op := tokens[pos]? | throwError "short expression"
  let next := pos + 1
  if op.startsWith "sort:" then
    let some i := (op.drop 5).toNat? | throwError "invalid universe binder"
    return (mkSort (.succ (.param (levelName i))),next)
  if op.startsWith "@N:" || op.startsWith "@Z:" then
    let some n := (op.drop 3).toNat? | throwError "invalid numeral"
    return (if op.startsWith "@N:" then mkNatLit n else mkIntLit n, next)
  if op.startsWith "v" && op != "value" then
    let some i := (op.drop 1).toNat? | throwError "invalid variable"
    let some v := xs[i]? | throwError "out of scope"
    return (v,next)
  match op with
  | "@N" => return (mkConst ``Nat,next)
  | "@Z" => return (mkConst ``Int,next)
  | "@Prop" => return (mkSort 0,next)
  | "bool" => return (mkConst ``Bool,next)
  | "true" => return (mkConst ``True,next)
  | "false" => return (mkConst ``False,next)
  | _ => pure ()
  let (x,k) ← readExpr tokens next xs
  match op with
  | "all" | "some" | "premise" =>
    if op == "premise" && !(← isProp x) then throwError "non-propositional premise"
    return ← withLocalDeclD `slot x fun v => do
      let (body,stop) ← readExpr tokens k (xs.push v)
      if op == "some" then
        let p ← mkLambdaFVars #[v] body
        return (← mkAppM ``Exists #[p],stop)
      return (← mkForallFVars #[v] body,stop)
  | "neg" =>
    unless (← isDefEq (← inferType x) (mkConst ``Int)) do throwError "expected integer"
    return (← mkAppM ``Neg.neg #[x],k)
  | "!" => return (mkNot x,k)
  | "fin" => return (mkApp (mkConst ``Fin) x,k)
  | "value" => return (← mkAppM ``Fin.val #[x],k)
  | "toInt" => return (← mkAppOptM ``Nat.cast #[some (mkConst ``Int),none,some x],k)
  | "holds" => return (← mkEq x (mkConst ``Bool.true),k)
  | "decide" => return (← mkDecide x,k)
  | "?" =>
    let (a,t) ← readExpr tokens k xs
    let (b,stop) ← readExpr tokens t xs
    return (← mkAppM ``ite #[x,a,b],stop)
  | _ =>
    let (y,stop) ← readExpr tokens k xs
    return (← binary op x y,stop)

private def reconstruct (recipe : String) : MetaM Expr := do
  let tokens := (recipe.splitOn " ").toArray
  let (e,stop) ← readExpr tokens 0 #[]
  let e ← instantiateMVars e
  if stop != tokens.size || e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasSorry then
    throwError "incomplete expression"
  return e

-- The certificate is explicit reflexivity or transitivity over a fixed
-- vocabulary of congruences. Neither proof may cite the source theorem.
private def certificate (levels : List Name) (original rebuilt proof : Expr) : Declaration :=
  .thmDecl {
    name := `CPPLCorrespondence.checked
    levelParams := levels
    type := mkApp3 (mkConst ``Eq [1]) (mkSort 0) original rebuilt
    value := proof }

private def accepts (env : Environment) (levels : List Name) (a b proof : Expr) : Bool :=
  !proof.hasMVar && !proof.hasSorry &&
    (env.toKernelEnv.addDeclCore 2000000 (certificate levels a b proof) none).isOk

private def compareTypes (env : Environment) (models graphs : Simp.Context)
    (levels : List Name) (original rebuilt : Expr) : MetaM (String × Option Expr) := do
  let .ok ty := Kernel.check env {} rebuilt | return ("invalid-type",none)
  if !ty.isProp then return ("not-proposition",none)
  let prop := mkSort 0
  let proof := mkApp2 (mkConst ``Eq.refl [1]) prop original
  if accepts env levels original rebuilt proof then return ("defeq",some proof)
  let (r,_) ← Meta.simp rebuilt graphs
  let right := mkApp4 (mkConst ``Eq.symm [1]) prop rebuilt r.expr (← r.getProof)
  if accepts env levels original rebuilt right then return ("transport",some right)
  let (l,_) ← Meta.simp original models
  let trans := mkApp6 (mkConst ``Eq.trans [1]) prop original l.expr rebuilt (← l.getProof) right
  let trans ← instantiateMVars trans
  if accepts env levels original rebuilt trans then return ("transport",some trans)
  return ("conversion-refused",none)

private def controls (env : Environment) (models graphs : Simp.Context) : MetaM Unit := do
  let p := "all @N all @N premise != v1 @N:0 == natDiv v0 v1 @N:1"
  let test := fun a b label => do
    let (result,_) ← compareTypes env models graphs [] (← reconstruct a) (← reconstruct b)
    unless label == result do throwError "expected {label}, got {result} for {b}"
  test p p "defeq"
  for q in ["all @N all @N == natDiv v0 v1 @N:1",
            "all @N all @N premise != v0 @N:0 == natDiv v0 v1 @N:1",
            "all @N all @N premise != v1 @N:0 == natDiv v1 v0 @N:1",
            "all @N all @N premise != v1 @N:0 == natMod v0 v1 @N:1"] do
    test p q "conversion-refused"
  test "all @N == v0 v0" "all @Z == v0 v0" "conversion-refused"
  test "all @Z all @Z == euclidDiv v0 v1 v0" "all @Z all @Z == truncDiv v0 v1 v0" "conversion-refused"
  test "all @Prop all @Prop == v0 v1" "all @Prop all @Prop <==> v0 v1" "transport"
  test "all @Prop all @Prop == v0 v1" "all @Prop all @Prop ==> v0 v1" "conversion-refused"
  test "all @N all @N == natMod v1 v0 @N:0"
    "all @N all @N == natMod v0 v1 @N:0" "conversion-refused"
  test "all @N some @N == v0 v1" "all @N all @N == v0 v1" "conversion-refused"
  for bad in ["v0", "== @N:0", "true false", "unknown true true", "- @N:1 @N:2"] do
    let parsed ← try
      let _ ← reconstruct bad
      pure true
    catch _ => pure false
    if parsed then throwError "invalid expression accepted: {bad}"

set_option maxHeartbeats 0 in
run_meta do
  let some source ← IO.getEnv "CPPL_PAIRS" | throwError "missing pairs"
  let some dest ← IO.getEnv "CPPL_COMPARE" | throwError "missing output"
  let mut results := #[]
  let models ← ruleContext modelRules
  let graphs ← ruleContext graphRules
  let env ← getEnv
  controls env models graphs
  let lines ← IO.FS.lines source
  let mut wanted : Std.HashSet String := {}
  let mut modules : Std.HashSet String := {}
  for line in lines do
    let [id,_,_,_,_,_,moduleName,_,_,_] := line.splitOn "\t" | throwError "bad comparison pair"
    if wanted.contains id then throwError "duplicate ID {id}"
    wanted := wanted.insert id
    modules := modules.insert moduleName
  -- Traverse just the selected imported modules, including Lean Init.
  -- Validate every hit again against the kernel name and pinned D1 row.
  let moduleNames := env.header.moduleNames
  let mut names : Std.HashMap String Name := {}
  for mod in moduleNames, data in env.header.moduleData do
    if !modules.contains (atom mod.toString) then continue
    for ci in data.constants do
      let .thmInfo info := ci | continue
      let n := info.name
      if n.isInternalOrNum then continue
      let id := atom n.toString
      if !wanted.contains id then continue
      if names.contains id then throwError "ambiguous declaration {n}"
      names := names.insert id n
  let mut roots := NameSet.empty
  for n in modelRules ++ graphRules ++ [``CPPLSchema.natSub, ``CPPLSchema.natDiv,
      ``CPPLSchema.natMod, ``CPPLSchema.truncDiv, ``CPPLSchema.truncMod,
      ``CPPLSchema.euclidDiv, ``CPPLSchema.euclidMod] do
    roots := roots.insert n
  let mut certs : Array (String × Declaration) := #[]
  for line in lines do
    let [id, target, stage, proof, d1, recipe, moduleName, ty, direct, body] := line.splitOn "\t"
      | throwError "bad comparison pair"
    let some n := names[id]? | throwError "unknown upstream theorem {id}"
    let some (.thmInfo info) := env.find? n | throwError "missing {id}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module"
    unless atom moduleNames[idx.toNat]!.toString == moduleName &&
        encode info.type == ty && deps info.type == direct && deps info.value == body do
      throwError "source drift {id}"
    let (outcome,cert?) ← if recipe.startsWith "skip:" then pure (recipe,none)
      else withoutModifyingState do
        let tokens := recipe.splitOn " "
        let count := (tokens.takeWhile (· == "level")).length
        if count != info.levelParams.length then return ("universe-binders",none)
        let levels := (List.range count).map levelName
        let original := info.type.instantiateLevelParams info.levelParams (levels.map Level.param)
        let some rebuilt ← (try some <$> reconstruct (String.intercalate " " (tokens.drop count))
            catch _ => pure none) | return ("unsupported-expression",none)
        let (result,term) ← compareTypes env models graphs levels original rebuilt
        let some certificateProof := term | return (result,none)
        if certificateProof.getUsedConstants.contains n then throwError "circular proof {id}"
        return (result,some (certificate levels original rebuilt certificateProof))
    roots := roots.insert n
    let mut proofDeps := "-"
    if let some (.thmDecl d) := cert? then
      for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
        roots := roots.insert dep
      certs := certs.push (id, .thmDecl d)
      proofDeps := deps d.value
    results := results.push (String.intercalate "\t" [id,target,stage,proof,d1,outcome,proofDeps])
  -- Reconstruct the dependency closure once in an empty kernel. Certificates
  -- are checked independently, so none can use an earlier result as a lemma.
  let kernel ← replayPublic env.toKernelEnv roots.toList.toArray
  for (id,cert) in certs do
    if let .error e := kernel.addDeclCore 0 cert none then
      throwError "certificate replay failed for {id}: {e.toMessageData {}}"
  IO.eprintln s!"Replayed {certs.size} correspondence certificates"
  let out ← IO.FS.Handle.mk dest .write
  for line in results do out.putStrLn line
  out.flush
end CPPLCorrespondence
