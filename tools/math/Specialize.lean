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

-- Some root declarations interleave instance arguments with ordinary
-- variables. Keep every non-instance binder, including proof premises.
partial def resolveLater (proof ty : Expr) : MetaM Expr := do
  if !ty.isForall then return proof
  let dom := ty.bindingDomain!
  if ty.binderInfo.isInstImplicit then
    let inst ← synthInstance dom
    return ← resolveLater (mkApp proof inst) (ty.bindingBody!.instantiate1 inst)
  withLocalDecl ty.bindingName! ty.binderInfo dom fun x => do
    let body ← resolveLater (mkApp proof x) (ty.bindingBody!.instantiate1 x)
    mkLambdaFVars #[x] body

def hasLaterInstance (t : Expr) : Bool :=
  match t with
  | .forallE _ _ body bi => bi.isInstImplicit || hasLaterInstance body
  | _ => false

def instantiate (info : TheoremVal) (carrier : Expr) : MetaM Expr := do
  let mut proof := mkConst info.name (info.levelParams.map fun _ => .zero)
  let mut ty ← inferType proof
  unless ty.isForall && ty.bindingDomain! == mkSort (.succ .zero) do throwError "carrier"
  proof := mkApp proof carrier
  ty := ty.bindingBody!.instantiate1 carrier
  while ty.isForall && ty.binderInfo.isInstImplicit do
    let inst ← synthInstance ty.bindingDomain!
    proof := mkApp proof inst
    ty := ty.bindingBody!.instantiate1 inst
  unless ty.isForall && ty.bindingDomain! == carrier do throwError "binder"
  if (carrier == mkConst ``Int || carrier == mkConst ``Nat) && info.name.getPrefix.isAnonymous &&
      hasLaterInstance ty then
    let resolved ← observing? (resolveLater proof ty)
    if let some p := resolved then
      proof := p
      ty ← inferType p
  let result ← canonical ty
  if result.hasMVar || result.hasFVar || result.hasLooseBVars then throwError "open"
  check proof
  unless ← isDefEq (← inferType proof) result do throwError "type mismatch"
  return result

example (a b : Set Int) : min a b = a ∩ b := rfl
example (a b : Set Int) : max a b = a ∪ b := rfl
example (a b : Set Int) : HImp.himp a b = aᶜ ∪ b := by
  ext x
  simp [himp_eq]
  tauto
example (a b : Set Int) : a ≤ b ↔ a ⊆ b := Iff.rfl
example : (⊤ : Set Int) = Set.univ := rfl
example : (⊥ : Set Int) = ∅ := rfl
example (a b : Bool) : symmDiff a b = Bool.xor a b := by decide +revert
example (a b : Bool) : a \ b = (a && !b) := by decide +revert
example (x : Int) : IsUnit x ↔ x = 1 ∨ x = -1 := Int.isUnit_iff
example (n : Nat) : IsUnit n ↔ n = 1 := Nat.isUnit_iff
example (x : Int) (m : Nat) :
    x.bmod m = (if x % (m : Int) < ((m : Int) + 1) / 2 then
      x % (m : Int) else x % (m : Int) - m) := rfl
example (a b : Bool) : bihimp a b = (a == b) := by decide +revert
example (a b : Set Int) (x : Int) : x ∈ symmDiff a b ↔ ¬ (x ∈ a ↔ x ∈ b) := by
  change (x ∈ a ∧ x ∉ b) ∨ (x ∈ b ∧ x ∉ a) ↔ _
  tauto
example (a b : Set Int) (x : Int) : x ∈ bihimp a b ↔ (x ∈ a ↔ x ∈ b) := by
  rw [bihimp, himp_eq, himp_eq]
  simp
  tauto

-- Limit the extra search to modules containing supported scalar operations.
-- Module membership is only a scheduling hint. Instance synthesis, type
-- checking and the decoder's operator checks are still required.
def scalarModule (src : Name) : Bool :=
  ["Init.", "Std.", "Batteries.", "Mathlib.Algebra.", "Mathlib.Order.",
   "Mathlib.Data.", "Mathlib.Logic.", "Mathlib.Tactic.", "Mathlib.RingTheory.",
   "Mathlib.NumberTheory.", "Mathlib.Combinatorics."].any src.toString.startsWith

-- Unfold only designated predicates. The source theorem applied to
-- concrete arguments must still have the resulting type definitionally.
def wrappers : List Name :=
  [``Function.Injective, ``Function.LeftInverse, ``Function.RightInverse,
   ``Function.Involutive, ``Function.Semiconj, ``Function.Commute,
   ``Monotone, ``StrictMono, ``Antitone, ``StrictAnti, ``MonotoneOn, ``AntitoneOn,
   ``StrictMonoOn, ``StrictAntiOn, ``Set.EqOn, ``Set.InjOn, ``Function.comp,
   ``Function.const, ``id, ``Function.update, ``Function.IsFixedPt,
   ``Commute, ``AddCommute, ``SemiconjBy, ``AddSemiconjBy, ``AddLECancellable,
   ``IsRelPrime, ``CovBy, ``WCovBy, ``IsGreatest, ``IsLeast, ``IsMax, ``IsMin,
   ``Function.Surjective, ``Function.Bijective, ``Set.SurjOn, ``Set.BijOn,
   ``Set.MapsTo, ``Function.swap, ``Function.onFun,
   ``IsSquare, ``IsIdempotentElem, ``IsLeftRegular, ``IsRightRegular, ``IsRegular,
   ``IsCoprime, ``IsCompl, ``Disjoint, ``Codisjoint]

def scalarWrappers : List Name :=
  [``Order.succ, ``Order.pred, ``Bot.bot, ``Top.top, ``Int.cast,
   ``HSMul.hSMul, ``SMul.smul, ``Nat.cast]

example (n a : Nat) : n • a = n * a := rfl
example (n a : Int) : n • a = n * a := rfl
example (n : Nat) (a : Int) : n • a = Int.ofNat n * a := rfl

-- The optional pass uses only explicit Mathlib equivalences. Keep the
-- equality proof and transport the theorem before checking the result.
def rules : List (Name × Bool) :=
  [(``Int.isCoprime_iff_nat_coprime,false), (``Nat.isCoprime_iff,false),
   (``Nat.coprime_iff_isRelPrime,true), (``Nat.prime_iff,true),
   (``Int.associated_iff_natAbs,false), (``Int.isUnit_iff,false),
   (``Nat.isUnit_iff,false), (``isMin_iff_eq_bot,false), (``isMax_iff_eq_top,false),
   (``Order.covBy_iff_add_one_eq,false), (``wcovBy_iff_eq_or_covBy,false),
   (``Nat.coprime_iff_gcd_eq_one,true), (``Nat.isAddUnit_iff,false),
   (``AddCommGroup.modEq_iff_int_modEq,false), (``isCompl_iff,false), (``Int.modEq_iff_dvd,false)]

def triggers : List Name :=
  [``CovBy, ``WCovBy, ``Nat.gcd, ``IsAddUnit, ``AddCommGroup.ModEq,
   ``Prime, ``IsCoprime, ``IsRelPrime, ``IsUnit, ``Associated, ``IsMin, ``IsMax,
   ``IsCompl, ``Int.ModEq, ``Int.floor, ``Int.ceil, ``Nat.floor, ``Nat.ceil]

def simpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for (decl, inv) in rules do
    thms ← thms.addConst decl (inv := inv)
  Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

def expose (ctx : Option Simp.Context) (info : TheoremVal) (carrier : Expr) : MetaM Expr := do
  let mut proof := mkConst info.name (info.levelParams.map fun _ => .zero)
  let mut ty ← inferType proof
  let mut fuels := 0
  while ty.isForall && fuels < 12 do
    let dom := ty.bindingDomain!
    if dom == mkSort (.succ .zero) then
      proof := mkApp proof carrier
      ty := ty.bindingBody!.instantiate1 carrier
    else if ty.binderInfo.isInstImplicit then
      let inst ← synthInstance dom
      proof := mkApp proof inst
      ty := ty.bindingBody!.instantiate1 inst
    else break
    fuels := fuels + 1
  -- Keep the earlier predicate applications byte-stable, including any
  -- top and bottom values that appear while unfolding disjointness.
  if let some ctx := ctx then
    let (r, _) ← Meta.simp ty ctx
    let shape := fun (t : Expr) => forallTelescope t fun xs _ => xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return (d.binderInfo, ← isProp d.type)
    unless (← shape ty) == (← shape r.expr) do throwError "changed telescope"
    proof ← instantiateMVars (← mkEqMP (← r.getProof) proof)
    if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars then throwError "open proof"
    ty := r.expr
  let expandScalars := ctx.isSome || !info.type.getUsedConstants.any (fun k => wrappers.contains k)
  let unfolded ← Meta.transform ty (pre := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if ctx.isSome && e.isApp then
      let f := e.getAppFn.constName
      if f == ``Int.floor || f == ``Int.ceil || f == ``Nat.floor || f == ``Nat.ceil then
        let a := e.appArg!
        if ← isDefEq e a then return .visit a
        if (← inferType a) == mkConst ``Int then
          let b := mkApp (mkConst ``Int.toNat) a
          if ← isDefEq e b then return .visit b
    if expandScalars && e.isApp && scalarWrappers.contains e.getAppFn.constName then
      let f := e.getAppFn.constName
      if f == ``HSMul.hSMul || f == ``SMul.smul then
        unless e.getAppNumArgs == (if f == ``HSMul.hSMul then 6 else 5) do return .continue
        let mut a := e.appFn!.appArg!
        let b := e.appArg!
        let ta ← inferType a
        let tb ← inferType b
        if ta == mkConst ``Nat && tb == mkConst ``Int then
          a := mkApp (mkConst ``Int.ofNat) a
        if tb == mkConst ``Int || tb == mkConst ``Nat then
          let p ← mkAppM ``HMul.hMul #[a,b]
          unless ← isDefEq e p do throwError "scalar action"
          return .visit p
      if f == ``Nat.cast && (← isDefEq (← inferType e) (mkConst ``Nat)) then
        return .visit e.appArg!
      if f == ``Order.succ || f == ``Order.pred then
        let op := if f == ``Order.succ then ``Nat.succ else ``Nat.pred
        if ← isDefEq (← inferType e) (mkConst ``Nat) then
          return .visit (mkApp (mkConst op) e.appArg!)
      if f == ``Bot.bot || f == ``Top.top then
        if ← isDefEq (← inferType e) (mkConst ``Nat) then
          return .visit (mkNatLit 0)
        if ← isDefEq (← inferType e) (mkConst ``Bool) then
          return .visit (mkConst (if f == ``Bot.bot then ``Bool.false else ``Bool.true))
      if f == ``Int.cast && (← isDefEq (← inferType e) (mkConst ``Int)) then
        return .visit e.appArg!
    if wrappers.contains e.getAppFn.constName then
      if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
  if !unfolded.isForall || unfolded.bindingDomain! != carrier then throwError "domain"
  let result ← canonical unfolded
  if result.hasMVar || result.hasFVar || result.hasLooseBVars then throwError "open"
  check proof
  check result
  unless ← isDefEq (← inferType proof) result do throwError "mismatch"
  return result

def emitExposed (env : Environment) (out : IO.FS.Handle) (rewrite : Bool) : MetaM Unit := do
  let ctx ← if rewrite then some <$> simpCtx else pure none
  let keyPrefix := if rewrite then "Rewritten" else "Exposed"
  let eligible := if rewrite then triggers else wrappers ++ scalarWrappers
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    let .thmInfo info := ci | continue
    if !n.toString.toList.all (fun c => c.isAlphanum || "_.'@".toList.contains c) then continue
    if info.type.getUsedConstants.any (fun k => eligible.contains k) then
      names := names.push n
  for n in names.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | throwError "missing"
    let some idx := env.getModuleIdxFor? n | continue
    let src := env.header.moduleNames[idx.toNat]!
    if !scalarModule src then continue
    for carrier in [``Int, ``Nat, ``Bool] do
      let val ← withoutModifyingState do
        try return some (← expose ctx info (mkConst carrier))
        catch _ => return none
      let some result := val | continue
      out.putStrLn (String.intercalate "\t" ["D1", "lean", keyPrefix ++ carrier.toString ++ "." ++ n.toString,
        atom src.toString, encode result, deps result, atom n.toString])

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "CPPL_OUTPUT" | throwError "output"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let rewrite := (← IO.getEnv "CPPL_REWRITE") == some "1"
  if rewrite || (← IO.getEnv "CPPL_EXPOSE") == some "1" then
    emitExposed env out rewrite
    out.flush
    return
  let sets := (← IO.getEnv "CPPL_LATTICE") == some "1"
  let booleans := (← IO.getEnv "CPPL_BOOLEAN") == some "1"
  let intervals := (← IO.getEnv "CPPL_INTERVALS") == some "1"
  let nested := (← IO.getEnv "CPPL_NESTED") == some "1"
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if n.isInternalOrNum then continue
    if nested then
      if n.getPrefix.isAnonymous then continue
      if !n.toString.toList.all (fun c => c.isAlphanum || "_.'@".toList.contains c) then continue
    else if intervals then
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
    if nested && !scalarModule src then continue
    for carrier in (if intervals || sets then [``Int] else if booleans then [``Bool] else [``Int, ``Nat]) do
      let concrete := if sets then mkApp (mkConst ``Set [.zero]) (mkConst ``Int) else mkConst carrier
      let value ← withoutModifyingState do
        try return some (← instantiate info concrete)
        catch _ => return none
      let some result := value | continue
      let id := if nested && sets then "NestedSet." ++ n.toString
        else if nested then "Nested" ++ carrier.toString ++ "." ++ n.toString
        else if intervals then "IntervalInt." ++ n.getString!
        else if sets then "GenericSet." ++ n.toString
        else "Generic" ++ carrier.toString ++ "." ++ n.toString
      out.putStrLn (String.intercalate "\t" ["D1", "lean", id, atom src.toString,
        encode result, deps result, atom n.toString])
  out.flush
end CPPLSpecialize
