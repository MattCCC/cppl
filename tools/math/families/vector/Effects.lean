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

section Folds
variable (step : ℤ → ℤ → Option ℤ) (init : ℤ)

-- A state records the result on a prefix. A missing state or a missing
-- transition yields none, independent of the remaining input.
example (table : ℤ → Option (ℤ → Option ℤ)) (x : ℤ) (q : Option ℤ) :
    (q.bind fun z => (table z).bind fun row => row x) =
      match q with
      | none => none
      | some z => match table z with
        | none => none
        | some row => row x := by
  cases q with
  | none => rfl
  | some z => cases ht : table z <;> simp [ht]

private theorem foldPrefix (i : ℕ) (h : i < xs.length) :
    (xs.take (i+1)).foldlM step init =
      ((xs.take i).foldlM step init).bind fun z => step z xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.foldlM_append]
  cases he : (xs.take i).foldlM step init with
  | none => rfl
  | some z => simp

example (state : ℕ → Option ℤ) (start : state 0 = some init)
    (next : ∀ i, ∀ h : i < xs.length,
      state (i+1) = (state i).bind fun z => step z xs[i]) :
    state xs.length = xs.foldlM step init := by
  have inv (i : ℕ) (hi : i ≤ xs.length) : state i = (xs.take i).foldlM step init := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [next i hi, ih (by omega), foldPrefix xs step init i hi]
  simpa using inv xs.length le_rfl

example (state : ℕ → Option ℤ) (start : state 0 = none)
    (next : ∀ i, ∀ h : i < xs.length,
      state (i+1) = (state i).bind fun z => step z xs[i]) :
    state xs.length = none := by
  have inv (i : ℕ) (hi : i ≤ xs.length) : state i = none := by
    induction i with
    | zero => exact start
    | succ i ih => rw [next i hi, ih (by omega)]; rfl
  exact inv xs.length le_rfl

example (q : ℤ → Prop) (h : ∀ a ∈ s, q a) (g : ℤ → { x // q x } → Option ℤ) :
    (s.attachWith q h).foldlM g init =
      s.attach.foldlM (fun acc a => g acc ⟨a.val, h a.val a.property⟩) init := by
  exact Vector.foldlM_attachWith h
example (q : ℤ → Prop) (h : ∀ a ∈ s, q a) (g : { x // q x } → ℤ → Option ℤ) :
    (s.attachWith q h).foldrM g init =
      s.attach.foldrM (fun a acc => g ⟨a.val, h a.val a.property⟩ acc) init :=
  Vector.foldrM_attachWith h

example : s.foldlM step init = s.toList.foldlM step init := by
  cases s
  rw [Vector.foldlM_mk, ← Array.foldlM_toList]
  rfl
example : s.foldrM step init = s.toList.reverse.foldlM (fun z x => step x z) init := by
  cases s
  rw [Vector.foldrM_mk, ← Array.foldrM_toList, List.foldlM_reverse]
  rfl
end Folds
end CPPLVectorEffects
