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
example (a b : Int) : x ∈ Set.uIcc a b ↔ (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := Set.mem_uIcc
example : s.Nonempty ↔ ∃ z, z ∈ s := Iff.rfl
example : s.OrdConnected ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃z⦄, a ≤ z ∧ z ≤ b → z ∈ s :=
  Set.ordConnected_def
example : x ∈ Set.range f ↔ ∃ z, f z = x := Iff.rfl
example : (f ∘ g) x = f (g x) := rfl
example (b : Int → Int → Int) :
    x ∈ Set.image2 b s t ↔ ∃ y ∈ s, ∃ z ∈ t, b y z = x := Iff.rfl
example (r : Int → Set Int) : x ∈ ⋃ i, r i ↔ ∃ i, x ∈ r i := Set.mem_iUnion
example (r : Int → Set Int) : x ∈ ⋂ i, r i ↔ ∀ i, x ∈ r i := Set.mem_iInter
end CPPLSets
