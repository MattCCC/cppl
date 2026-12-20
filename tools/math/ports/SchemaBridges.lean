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

-- SCHEMA-013. The guard outside each partial operation is essential.
theorem natSub (a b : Nat) : a - b = if a < b then 0 else a - b := by
  split <;> omega
theorem natDiv (a b : Nat) : a / b = if b = 0 then 0 else a / b := by
  split <;> simp_all
theorem natMod (a b : Nat) : a % b = if b = 0 then a else a % b := by
  split <;> simp_all
theorem truncDiv (a b : Int) : a.tdiv b = if b = 0 then 0 else a.tdiv b := by
  split <;> simp_all [Int.tdiv_zero]
theorem truncMod (a b : Int) : a.tmod b = if b = 0 then a else a.tmod b := by
  split <;> simp_all [Int.tmod_zero]

private theorem adjust (a b : Int) :
    (a < 0 ∧ a.tmod b ≠ 0) ↔ ¬ (0 ≤ a ∨ b ∣ a) := by
  have zero : a.tmod b = 0 ↔ b ∣ a := by
    refine ⟨fun h => ⟨a.tdiv b, ?_⟩, Int.tmod_eq_zero_of_dvd⟩
    have := Int.mul_tdiv_add_tmod a b
    omega
  simp [zero]

theorem euclidDiv (a b : Int) :
    a / b = if b = 0 then 0 else
      if a < 0 ∧ a.tmod b ≠ 0 then a.tdiv b - (if 0 < b then 1 else -1) else a.tdiv b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [if_neg hb, Int.ediv_eq_tdiv]
  by_cases h : 0 ≤ a ∨ b ∣ a
  · simp [h, show ¬ (a < 0 ∧ a.tmod b ≠ 0) from fun p => (adjust a b).mp p h]
  rw [if_neg h, if_pos ((adjust a b).mpr h)]
  split
  · rw [Int.sign_eq_one_of_pos (by omega)]
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]

theorem euclidMod (a b : Int) :
    a % b = if b = 0 then a else
      if a < 0 ∧ a.tmod b ≠ 0 then a.tmod b + (if 0 < b then b else -b) else a.tmod b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [if_neg hb, Int.emod_eq_tmod]
  by_cases h : 0 ≤ a ∨ b ∣ a
  · simp [h, show ¬ (a < 0 ∧ a.tmod b ≠ 0) from fun p => (adjust a b).mp p h]
  rw [if_neg h, if_pos ((adjust a b).mpr h), Int.natCast_natAbs]
  split
  · rw [abs_of_pos (by omega : 0 < b)]
  · rw [abs_of_neg (by omega : b < 0)]

-- SCHEMA-014. A finite set is observed through membership. A partial
-- map model retains a witness at its key rather than choosing a default.
theorem member {α : Type u} (s : Finset α) (a : α) : a ∈ s ↔ a ∈ (s : Set α) := Iff.rfl
theorem mapAt {α β : Type u} (s : Finset α) (f : {x // x ∈ s} → β)
    (k : α) (h h' : k ∈ s) : f ⟨k,h⟩ = f ⟨k,h'⟩ := rfl

end CPPLSchema
