import GeneralModels

/- Local, one-directional model identities. No default simp set, source
   theorem, decision procedure or arbitrary reduction to True is admitted
   as a rule of the correspondence pass. -/
namespace CPPLCorrespondence
open Lean Meta

theorem floorDiv (x y : Int) :
    x.fdiv y = if y < 0 then (-x) / (-y) else x / y := by
  split
  · rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  · exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)

theorem floorMod (x y : Int) :
    x.fmod y = if y < 0 then -((-x) % (-y)) else x % y := by
  split
  · rw [← Int.fmod_eq_emod_of_nonneg (-x) (by omega), Int.neg_fmod_neg, neg_neg]
  · exact Int.fmod_eq_emod_of_nonneg _ (by omega)

theorem sign (x : Int) :
    x.sign = if x < 0 then -1 else if x = 0 then 0 else 1 := by
  split
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  split
  · subst x
    rfl
  · exact Int.sign_eq_one_of_pos (by omega)

theorem propNe (p q : Prop) : (p ≠ q) ↔ ¬ (p ↔ q) :=
  not_congr (CPPLGeneral.propObservation p q)

theorem finNe {n : Nat} (x y : Fin n) : (x ≠ y) ↔ x.val ≠ y.val :=
  not_congr Fin.ext_iff

theorem boolNot (a : Bool) : (!a) = decide (¬ (a = true)) := by cases a <;> rfl

theorem dictionary {A : Type u} {B : Type v} (P : SMul B A → Prop) :
    (∀ d, P d) ↔ (∀ f : B → A → A, P ⟨f⟩) :=
  ⟨fun h f => h ⟨f⟩, fun h d => h d.smul⟩

theorem returnValue (f : Nat) (P : Nat → Prop) : (∃ z, z = f ∧ P z) ↔ P f := by
  exact (CPPLGeneral.graph f (· = f) P fun _ => Iff.rfl).symm

def modelRules : List Name :=
  [``boolNot, ``dictionary, ``floorDiv, ``floorMod, ``sign, ``propNe, ``finNe, ``Fin.ext_iff,
   ``CPPLGeneral.propObservation, ``CPPLGeneral.setObservation, ``CPPLGeneral.subset,
   ``CPPLGeneral.inhabited, ``CPPLGeneral.member, ``CPPLGeneral.natDivides, ``CPPLGeneral.intDivides,
   ``CPPLGeneral.sub, ``CPPLGeneral.neg, ``CPPLGeneral.avg, ``CPPLGeneral.dist, ``CPPLGeneral.half,
   ``CPPLGeneral.bit, ``CPPLGeneral.odd, ``CPPLGeneral.compareEq, ``CPPLGeneral.compareLe,
   ``CPPLGeneral.compareLt, ``CPPLGeneral.boolean, ``CPPLGeneral.xor, ``CPPLGeneral.majority,
   ``CPPLGeneral.prime, ``CPPLGeneral.coprime]

def graphRules : List Name :=
  [``CPPLGeneral.abs, ``CPPLGeneral.toNat, ``CPPLGeneral.gcd, ``CPPLGeneral.lcm,
   ``CPPLGeneral.sqrt, ``returnValue]

def ruleContext (names : List Name) : MetaM Simp.Context := do
  let mut rules : SimpTheorems := {}
  for n in names do rules ← rules.addConst n
  Simp.mkContext { maxSteps := 10000, failIfUnchanged := false } #[rules]

end CPPLCorrespondence
