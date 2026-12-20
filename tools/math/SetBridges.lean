import Mathlib
set_option autoImplicit false
namespace CPPLSets
variable (f g : Int → Int) (s t : Set Int) (x : Int)
example : x ∈ f '' s ↔ ∃ y ∈ s, f y = x := Iff.rfl
example : x ∈ f ⁻¹' t ↔ f x ∈ t := Iff.rfl
example : Set.MapsTo f s t ↔ ∀ ⦃y⦄, y ∈ s → f y ∈ t := Iff.rfl
example : Set.EqOn f g s ↔ ∀ ⦃y⦄, y ∈ s → f y = g y := Iff.rfl
example : Set.InjOn f s ↔ ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → f y = f z → y = z := Iff.rfl
example : Set.SurjOn f s t ↔ ∀ ⦃z⦄, z ∈ t → ∃ y ∈ s, f y = z := Iff.rfl
example : Set.BijOn f s t ↔ Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t := Iff.rfl
example : Set.LeftInvOn g f s ↔ ∀ ⦃y⦄, y ∈ s → g (f y) = y := Iff.rfl
example : Set.RightInvOn g f s ↔ ∀ ⦃y⦄, y ∈ s → f (g y) = y := Iff.rfl
end CPPLSets
