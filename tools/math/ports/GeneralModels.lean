import Mathlib

/- SCHEMA-041 through SCHEMA-053. Exact source characterisations, including
   the zero cases. No axiom or proof is exported to the C++L kernel. -/
set_option autoImplicit false
namespace CPPLGeneral

-- Each existential replaces one observed value in its actual proposition.
theorem graph (f : Nat) (R P : Nat → Prop) (h : ∀ z, R z ↔ z = f) :
    P f ↔ ∃ z, R z ∧ P z := by
  constructor
  · intro p
    exact ⟨f, (h f).mpr rfl, p⟩
  · rintro ⟨z, hz, p⟩
    exact (h z).mp hz ▸ p

theorem gcd (x y z : Nat) :
    (x % z = 0 ∧ y % z = 0 ∧ ∀ d : Nat, x % d = 0 ∧ y % d = 0 → z % d = 0) ↔
      z = x.gcd y := by
  simp only [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨a,b,c⟩
    exact Nat.dvd_antisymm (Nat.dvd_gcd a b) (c _ ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩)
  · rintro rfl
    exact ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right .., fun _ h => Nat.dvd_gcd h.1 h.2⟩

theorem lcm (x y z : Nat) :
    (z % x = 0 ∧ z % y = 0 ∧ ∀ d : Nat, d % x = 0 ∧ d % y = 0 → d % z = 0) ↔
      z = x.lcm y := by
  simp only [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨a,b,c⟩
    exact Nat.dvd_antisymm (c _ ⟨Nat.dvd_lcm_left .., Nat.dvd_lcm_right ..⟩) (Nat.lcm_dvd a b)
  · rintro rfl
    exact ⟨Nat.dvd_lcm_left .., Nat.dvd_lcm_right .., fun _ h => Nat.lcm_dvd h.1 h.2⟩

theorem sqrt (x z : Nat) :
    (z * z ≤ x ∧ x < (z + 1) * (z + 1)) ↔ z = x.sqrt := by
  rw [← Nat.le_sqrt, ← Nat.sqrt_lt]
  omega

theorem abs (x : Int) (z : Nat) :
    ((z : Int) = if x < 0 then -x else x) ↔ z = x.natAbs := by
  split <;> omega

theorem toNat (x : Int) (z : Nat) :
    ((z : Int) = if x < 0 then 0 else x) ↔ z = x.toNat := by
  split <;> omega

theorem intGcd (x y : Int) : x.gcd y = x.natAbs.gcd y.natAbs := rfl
theorem intLcm (x y : Int) : x.lcm y = x.natAbs.lcm y.natAbs := rfl
theorem sub (x y : Nat) : Int.subNatNat x y = (x : Int) - y := Int.subNatNat_eq_coe
theorem neg (x : Nat) : Int.negOfNat x = -(x : Int) := rfl
theorem avg (x y : Nat) : x.avg y = (x + y) / 2 := rfl
theorem dist (x y : Nat) : x.dist y = x - y + (y - x) := rfl
theorem half (x : Nat) : x.div2 = x / 2 := Nat.div2_val _
theorem bit (b : Bool) (x : Nat) : Nat.bit b x = if b then 2 * x + 1 else 2 * x := by cases b <;> rfl
theorem odd (x : Nat) : x.bodd = decide (x % 2 = 1) := by
  rw [Nat.mod_two_of_bodd]
  cases x.bodd <;> rfl
theorem compareEq (x y : Nat) : Nat.beq x y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp
theorem compareLe (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  simp
theorem compareLt (x y : Nat) : Nat.blt x y = decide (x < y) := by
  change Nat.ble (x+1) y = decide (x < y)
  exact compareLe _ _
theorem natDivides (x y : Nat) : x ∣ y ↔ y % x = 0 := Nat.dvd_iff_mod_eq_zero
theorem intDivides (x y : Int) : x ∣ y ↔ y % x = 0 := Int.dvd_iff_emod_eq_zero
theorem natMax (x y : Nat) : max x y = if x ≤ y then y else x := rfl
theorem natMin (x y : Nat) : min x y = if x ≤ y then x else y := rfl
theorem intMax (x y : Int) : max x y = if x ≤ y then y else x := rfl
theorem intMin (x y : Int) : min x y = if x ≤ y then x else y := rfl
theorem boolean (x : Bool) : x.toNat = if x then 1 else 0 := by cases x <;> rfl
theorem xor (x y : Bool) : Bool.xor x y = decide (x ≠ y) := by cases x <;> cases y <;> rfl
theorem exclusive (p q : Prop) : Xor' p q ↔ (p ∧ ¬q) ∨ (q ∧ ¬p) := Iff.rfl
theorem majority (a b c : Bool) :
    Bool.atLeastTwo a b c = decide ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem balanced (x : Int) (m : Nat) :
    x.bdiv m = if m = 0 then 0 else if x % m < (↑((m + 1) / 2) : Int) then x / m else x / m + 1 := rfl
theorem prime (x : Nat) :
    x.Prime ↔ 2 ≤ x ∧ ∀ d : Nat, x % d = 0 → d = 1 ∨ d = x := by
  simp only [Nat.prime_def, Nat.dvd_iff_mod_eq_zero]
theorem coprime (x y : Nat) :
    x.Coprime y ↔ ∀ d : Nat, x % d = 0 ∧ y % d = 0 → d = 1 := by
  simp only [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h d hd
    exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd.1 hd.2)
  · intro h
    exact h _ ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩

section Predicates
universe u v
variable {A : Type u} {B : Type v}
-- Membership observations are definitionally equal, including when
-- the carrier is infinite. No equality on predicate functions is used.
theorem setType : Set A = (A → Prop) := rfl
theorem setElement (s : Set A) : Set.Elem s = {a : A // s a} := rfl
-- These correspondences use extensionality in Lean. Keep that
-- provenance separate from the C++L proof of the resulting observation.
theorem propObservation (p q : Prop) : (p = q) ↔ (p ↔ q) :=
  ⟨fun h => h ▸ Iff.rfl, propext⟩
theorem setObservation (s t : Set A) : (s = t) ↔ ∀ a, s a ↔ t a :=
  ⟨fun h => by subst t; exact fun _ => Iff.rfl, Set.ext⟩
theorem collect (p : A → Prop) (a : A) : a ∈ setOf p ↔ p a := Iff.rfl
theorem member (s : Set A) (a : A) : a ∈ s ↔ s a := Iff.rfl
theorem subset (s t : Set A) : s ⊆ t ↔ ∀ a : A, s a → t a := by
  constructor
  · intro h a ha
    exact h ha
  · intro h a ha
    exact h a ha
theorem inhabited (s : Set A) : s.Nonempty ↔ ∃ a : A, s a := Iff.rfl
theorem universeSet (a : A) : a ∈ (Set.univ : Set A) ↔ True := Iff.rfl
theorem empty (a : A) : a ∈ (∅ : Set A) ↔ False := Iff.rfl
theorem single (a b : A) : a ∈ ({b} : Set A) ↔ a = b := Iff.rfl
theorem insertSet (s : Set A) (a b : A) : a ∈ insert b s ↔ a = b ∨ s a := Iff.rfl
theorem inter (s t : Set A) (a : A) : a ∈ s ∩ t ↔ s a ∧ t a := Iff.rfl
theorem union (s t : Set A) (a : A) : a ∈ s ∪ t ↔ s a ∨ t a := Iff.rfl
theorem diff (s t : Set A) (a : A) : a ∈ s \ t ↔ s a ∧ ¬t a := Iff.rfl
theorem complement (s : Set A) (a : A) : a ∈ sᶜ ↔ ¬s a := Iff.rfl
theorem image (f : A → B) (s : Set A) (b : B) : b ∈ f '' s ↔ ∃ a, s a ∧ f a = b := Iff.rfl
theorem preimage (f : A → B) (s : Set B) (a : A) : a ∈ f ⁻¹' s ↔ s (f a) := Iff.rfl
theorem range (f : A → B) (b : B) : b ∈ Set.range f ↔ ∃ a, f a = b := Iff.rfl
end Predicates

section FunctionModels
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

theorem matrix : Matrix A B C = (A → B → C) := rfl
theorem relation (s : SetRel A B) : (fun p : A × B => s (p.1, p.2)) = s := rfl
theorem relationBack (r : A → B → Prop) :
    (fun a b => (fun p : A × B => r p.1 p.2) (a,b)) = r := rfl

theorem vectorLength {n : Nat} (v : Vector A n) : v.toList.length = n := Vector.length_toList
theorem vectorEquality {n : Nat} (x y : Vector A n) : x.toList = y.toList ↔ x = y := Vector.toList_inj
theorem vectorBack (xs : List A) (n : Nat) (h : xs.length = n) :
    ∃ v : Vector A n, v.toList = xs := by
  refine ⟨⟨xs.toArray, by simp [h]⟩, ?_⟩
  simp

-- Each supported dictionary is exactly one binary function. The
-- correspondence supplies no algebraic property of that function.
theorem modelSMul (d : SMul A B) (f : A → B → B) :
    SMul.mk d.smul = d ∧ (SMul.mk f).smul = f := ⟨rfl,rfl⟩
theorem modelPow (d : Pow A B) (f : A → B → A) :
    Pow.mk d.pow = d ∧ (Pow.mk f).pow = f := ⟨rfl,rfl⟩
theorem modelVAdd (d : VAdd A B) (f : A → B → B) :
    VAdd.mk d.vadd = d ∧ (VAdd.mk f).vadd = f := ⟨rfl,rfl⟩
theorem modelVSub (d : VSub A B) (f : B → B → A) :
    VSub.mk d.vsub = d ∧ (VSub.mk f).vsub = f := ⟨rfl,rfl⟩
theorem modelHAdd (d : HAdd A B C) (f : A → B → C) :
    HAdd.mk d.hAdd = d ∧ (HAdd.mk f).hAdd = f := ⟨rfl,rfl⟩
theorem modelHSub (d : HSub A B C) (f : A → B → C) :
    HSub.mk d.hSub = d ∧ (HSub.mk f).hSub = f := ⟨rfl,rfl⟩
theorem modelHMul (d : HMul A B C) (f : A → B → C) :
    HMul.mk d.hMul = d ∧ (HMul.mk f).hMul = f := ⟨rfl,rfl⟩
theorem modelHDiv (d : HDiv A B C) (f : A → B → C) :
    HDiv.mk d.hDiv = d ∧ (HDiv.mk f).hDiv = f := ⟨rfl,rfl⟩
theorem modelHMod (d : HMod A B C) (f : A → B → C) :
    HMod.mk d.hMod = d ∧ (HMod.mk f).hMod = f := ⟨rfl,rfl⟩
theorem modelHPow (d : HPow A B C) (f : A → B → C) :
    HPow.mk d.hPow = d ∧ (HPow.mk f).hPow = f := ⟨rfl,rfl⟩
theorem modelHSMul (d : HSMul A B C) (f : A → B → C) :
    HSMul.mk d.hSMul = d ∧ (HSMul.mk f).hSMul = f := ⟨rfl,rfl⟩

theorem smulCall [d : SMul A B] (a : A) (b : B) : a • b = d.smul a b := rfl
theorem powCall [d : Pow A B] (a : A) (b : B) : a ^ b = d.pow a b := rfl
end FunctionModels

-- Record the source-side dependency closure independently of any
-- target proof. In particular, fail the build on sorryAx or a new axiom.
open Lean in
run_cmd do
  let bridges := [``graph, ``gcd, ``lcm, ``sqrt, ``abs, ``toNat, ``intGcd, ``intLcm, ``sub,
    ``neg, ``avg, ``dist, ``half, ``bit, ``odd, ``compareEq, ``compareLe, ``compareLt, ``natDivides,
    ``intDivides, ``natMax, ``natMin, ``intMax, ``intMin, ``boolean, ``xor, ``exclusive,
    ``majority, ``balanced, ``prime, ``coprime, ``setType, ``collect, ``member, ``subset, ``inhabited,
    ``setElement, ``propObservation, ``setObservation,
    ``universeSet, ``empty, ``single, ``insertSet, ``inter, ``union, ``diff, ``complement,
    ``image, ``preimage, ``range,
    ``matrix, ``relation, ``relationBack, ``vectorLength, ``vectorEquality, ``vectorBack,
    ``modelSMul, ``modelPow, ``modelVAdd, ``modelVSub, ``modelHAdd, ``modelHSub,
    ``modelHMul, ``modelHDiv, ``modelHMod, ``modelHPow, ``modelHSMul, ``smulCall, ``powCall]
  for name in bridges do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected bridge theorem {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected upstream axiom {ax} in {name}"
    let deps := (axs.toList.map Name.toString).mergeSort
    IO.println s!"{name}\t{if deps.isEmpty then "-" else String.intercalate "," deps}"

end CPPLGeneral
