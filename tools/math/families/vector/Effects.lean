import Mathlib
set_option autoImplicit false
namespace CPPLVectorEffects
variable (xs : List ℤ) (p : ℤ → Option Bool) (f : ℤ → Option (Option ℤ))

-- A failed computation is distinct from a successful search with no hit.
-- Stop on either failure or a decisive value, including at the first key.
example : List.findM? p xs =
    match xs.find? (fun x => p x != some false) with
    | none => some none
    | some x => if (p x).isSome then some (some x) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | none => simp [List.findM?, h]
    | some b => cases b <;> simp [List.findM?, h, ih]

example : List.findSomeM? f xs =
    match xs.find? (fun x => f x != some none) with
    | none => some none
    | some x => f x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.findSomeM?, h]
    | some b => cases b <;> simp [List.findSomeM?, h, ih]

example : List.allM p xs =
    match xs.find? (fun x => p x != some true) with
    | none => some true
    | some x => if (p x).isSome then some false else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | none => simp [List.allM, h]
    | some b => cases b <;> simp [List.allM, h, ih]

example : List.anyM p xs =
    match xs.find? (fun x => p x != some false) with
    | none => some false
    | some x => if (p x).isSome then some true else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | none => simp [List.anyM, h]
    | some b => cases b <;> simp [List.anyM, h, ih]

variable {n : ℕ} (s : Vector ℤ n)
example : LawfulMonad Option := inferInstance
example (j : ℕ) (h : j < n) :
    j + 1 ≤ n ∧ n - (j + 1) = n - 1 - j ∧ n - (j + 1) < n := by omega
example : (List.findM? (m := Option) (fun x : ℤ => if x = 1 then none else some true)
    [0, 1]) = some (some 0) := by decide
example : (List.findM? (m := Option) (fun x : ℤ => if x = 1 then none else some true)
    [1, 0]) = none := by decide
example : (List.findM? (m := Option) (fun _ : ℤ => some false)
    [0, 1]) = some none := by decide
example : s.allM p = s.toList.allM p := Vector.allM_toList.symm
example : s.anyM p = s.toList.anyM p := Vector.anyM_toList.symm
example : s.findM? p = s.toList.findM? p := Vector.findM?_toList.symm
example : s.findSomeM? f = s.toList.findSomeM? f := Vector.findSomeM?_toList.symm
example : s.findRevM? p = s.toArray.reverse.findM? p := by
  rw [← Vector.findRevM?_toArray, Array.findRevM?_eq_findM?_reverse]
example : s.findSomeRevM? f = s.toArray.reverse.findSomeM? f := by
  rw [← Vector.findSomeRevM?_toArray, Array.findSomeRevM?_eq_findSomeM?_reverse]
example : s.toArray.findM? p = s.toList.findM? p := by simp
example : s.toArray.findSomeM? f = s.toList.findSomeM? f := by simp
example : s.toArray.allM p = s.toList.allM p := Vector.allM_toArray.trans Vector.allM_toList.symm
example : s.toArray.anyM p = s.toList.anyM p := Vector.anyM_toArray.trans Vector.anyM_toList.symm
end CPPLVectorEffects
