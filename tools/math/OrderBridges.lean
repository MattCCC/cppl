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
section Intervals
variable (a b x : Nat)
example : Order.succ a = a + 1 := rfl
example : Order.pred a = a - 1 := rfl
example : a - b = if a < b then 0 else a - b := by split <;> omega
example : x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b := Finset.mem_Icc
example : x ∈ Finset.Ico a b ↔ a ≤ x ∧ x < b := Finset.mem_Ico
example : x ∈ Finset.Ioc a b ↔ a < x ∧ x ≤ b := Finset.mem_Ioc
example : x ∈ Finset.Ioo a b ↔ a < x ∧ x < b := Finset.mem_Ioo
example : x ∈ Finset.Iic b ↔ x ≤ b := Finset.mem_Iic
example : x ∈ Finset.Iio b ↔ x < b := Finset.mem_Iio
example : x ∈ Finset.uIcc a b ↔ (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := by
  rw [Finset.mem_uIcc]
  omega
example (s t : Finset Nat) : Disjoint s t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t → False := Finset.disjoint_left
variable {α : Type} [LinearOrder α] (l r y : α)
example : y ∈ Set.uIoc l r ↔ (l < y ∧ y ≤ r) ∨ (r < y ∧ y ≤ l) := by
  rcases le_total l r with h | h
  · rw [Set.uIoc_of_le h, Set.mem_Ioc]
    exact or_iff_left (fun q => (not_lt_of_ge (q.2.trans h)) q.1) |>.symm
  · rw [Set.uIoc_of_ge h, Set.mem_Ioc]
    exact or_iff_right (fun q => (not_lt_of_ge (q.2.trans h)) q.1) |>.symm
example : y ∈ Set.uIoo l r ↔ (l < y ∧ y < r) ∨ (r < y ∧ y < l) := by
  rcases le_total l r with h | h
  · rw [Set.uIoo_of_le h, Set.mem_Ioo]
    exact or_iff_left (fun q => (not_lt_of_ge (q.2.le.trans h)) q.1) |>.symm
  · rw [Set.uIoo_of_ge h, Set.mem_Ioo]
    exact or_iff_right (fun q => (not_lt_of_ge (q.2.le.trans h)) q.1) |>.symm
example (s t : Set α) : Disjoint s t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t → False := Set.disjoint_left
end Intervals
end CPPLOrder
