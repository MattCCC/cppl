import Mathlib
set_option autoImplicit false
namespace CPPLOrder
example (a b : Nat) : a ⋖ b ↔ a + 1 = b := by
  rw [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨h, p⟩
    specialize p (a + 1) (by omega) (by omega)
    omega
  · intro h
    exact ⟨by omega, fun c h₁ h₂ => by omega⟩
example (a b : Int) : a ⋖ b ↔ a + 1 = b := by
  rw [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨h, p⟩
    specialize p (a + 1) (by omega) (by omega)
    omega
  · intro h
    exact ⟨by omega, fun c h₁ h₂ => by omega⟩
example (a b : Bool) : a ⋖ b ↔ a < b := Bool.covBy_iff
example (a b : Bool) : a ⩿ b ↔ a ≤ b := Bool.wcovBy_iff
example {α : Type} [PartialOrder α] (a b : α) : a ⩿ b ↔ a = b ∨ a ⋖ b :=
  wcovBy_iff_eq_or_covBy
example (s : Set Int) : IsAtom s ↔ ∃ x, s = {x} := Set.isAtom_iff
example (s : Set Int) : IsCoatom s ↔ ∃ x, s = {x}ᶜ := Set.isCoatom_iff s
example (s : Set Int) : IsMin s ↔ s = ∅ := isMin_iff_eq_bot
example (s : Set Int) : IsMax s ↔ s = Set.univ := isMax_iff_eq_top
example (s t : Set Int) : s ⋖ t ↔ ∃ x ∉ s, insert x s = t := Set.covBy_iff_exists_insert
end CPPLOrder
