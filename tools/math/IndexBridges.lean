import Mathlib
set_option autoImplicit false
namespace CPPLIndices
open scoped Fin.NatCast
variable {n m : Nat} {p : Fin n → Prop}
example : (∃ i, p i) ↔ ∃ i, ∃ h : i < n, p ⟨i, h⟩ := Fin.exists_iff
example : (∀ i, p i) ↔ ∀ i, ∀ h : i < n, p ⟨i, h⟩ := Fin.forall_iff
example (h : n = m) (i : Fin n) : (Fin.cast h i).val = i.val := rfl
example [NeZero n] (a : Nat) : (Fin.ofNat n a).val = a % n := Fin.val_ofNat n a
example [NeZero n] (a : Nat) : (a : Fin n).val = a % n := Fin.val_natCast a n
example [NeZero n] (i : Fin n) : (-i).val = if i.val = 0 then 0 else n - i.val := by
  rw [Fin.val_neg]
  have h : i = 0 ↔ i.val = 0 := Fin.ext_iff
  simp only [h]
end CPPLIndices
