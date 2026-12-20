import Mathlib
set_option autoImplicit false
namespace CPPLMaps
-- A finite map lookup supplies exactly one optional value for each key.
-- Missing keys do not supply a default payload to an optional function.
variable (m n : Int → Option Int) (f : Int → Int) (p : Int → Bool) (x y : Int)
example : y ∈ m x ↔ m x = some y := Iff.rfl
example : (m x).isNone = !(m x).isSome := by cases m x <;> rfl
example : (m x).getD y = if h : (m x).isSome then (m x).get h else y := by
  cases m x <;> rfl
example : (m x).filter p = match m x with
    | none => none
    | some a => if p a then some a else none := by
  cases m x <;> rfl
example : (m x).all p = match m x with | none => true | some a => p a := by
  cases m x <;> rfl
example : (m x).any p = match m x with | none => false | some a => p a := by
  cases m x <;> rfl
example : (m x).map f = match m x with | none => none | some a => some (f a) := by
  cases m x <;> rfl
example : (m x).bind n = match m x with | none => none | some a => n a := by
  cases m x <;> rfl
example : (m x).or (n y) = if (m x).isSome then m x else n y := by
  cases m x <;> rfl
example : Option.guard p x = if p x then some x else none := by
  cases h : p x <;> simp [Option.guard, h]
variable (g h : Int → Int)
example : Function.Involutive f ↔ ∀ a, f (f a) = a := Iff.rfl
example : Function.LeftInverse g f ↔ ∀ a, g (f a) = a := Iff.rfl
example : Function.RightInverse g f ↔ ∀ a, f (g a) = a := Iff.rfl
example : Function.Commute f g ↔ ∀ a, f (g a) = g (f a) := Iff.rfl
example : Function.Semiconj f g h ↔ ∀ a, f (g a) = h (f a) := Iff.rfl
example : (f ∘ g) x = f (g x) := rfl
end CPPLMaps
