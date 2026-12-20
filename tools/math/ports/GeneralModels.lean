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

-- Record the source-side dependency closure independently of any
-- target proof. In particular, fail the build on sorryAx or a new axiom.
open Lean in
run_cmd do
  let bridges := [``graph, ``gcd, ``lcm, ``sqrt, ``abs, ``toNat, ``intGcd, ``intLcm, ``sub,
    ``neg, ``avg, ``dist, ``half, ``bit, ``odd, ``compareEq, ``compareLe, ``compareLt, ``natDivides,
    ``intDivides, ``natMax, ``natMin, ``intMax, ``intMin, ``boolean, ``xor, ``exclusive,
    ``majority, ``balanced, ``prime, ``coprime]
  for name in bridges do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected bridge theorem {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected upstream axiom {ax} in {name}"
    let deps := (axs.toList.map Name.toString).mergeSort
    IO.println s!"{name}\t{if deps.isEmpty then "-" else String.intercalate "," deps}"

end CPPLGeneral
