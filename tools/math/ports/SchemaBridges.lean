import Mathlib

-- The finite carrier must be exact, including the impossible tag cases.
-- These facts check the source correspondence. C++L replays the concrete
-- goals separately.
namespace CPPLSchema

def tag : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

def exchange (n : Nat) : Nat := if n = 0 then 2 else if n = 1 then 1 else 0

example (x : Ordering) : tag x < 3 := by cases x <;> decide
example (n : Nat) (h : n < 3) : ∃ o : Ordering, tag o = n := by
  interval_cases n
  · exact ⟨.lt, rfl⟩
  · exact ⟨.eq, rfl⟩
  · exact ⟨.gt, rfl⟩
example (x y : Ordering) : tag x = tag y ↔ x = y := by cases x <;> cases y <;> decide
example (x : Ordering) : tag x.swap = exchange (tag x) := by cases x <;> decide
example {α : Sort u} (x : α) : id x = x := rfl

example (i j : Fin n) : i ≤ j ↔ i.val ≤ j.val := Iff.rfl
example (i j : Fin n) : i < j ↔ i.val < j.val := Iff.rfl
example (i j : Fin n) : i = j ↔ i.val = j.val := Fin.ext_iff
example (n i : Nat) (h : i < n) : (Fin.mk i h).val = i := rfl
example {α : Type u} {p : α → Prop} (x y : Subtype p) : x = y ↔ x.val = y.val := Subtype.ext_iff
example {α : Type u} (x : α) : (ULift.up.{v} x).down = x := rfl
example {α : Sort u} (x y : α) : HEq x y ↔ x = y := heq_iff_eq
example (i : Nat) : (i : Int) = Int.ofNat i := rfl

end CPPLSchema
