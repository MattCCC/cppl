import Mathlib
set_option autoImplicit false
namespace CPPLMultisetOrder
open Multiset
variable (a b k : ℤ) (s t : Multiset ℤ)

-- All four integer intervals have unit multiplicity on precisely
-- the elements satisfying the corresponding pair of bounds.
private theorem indicator (h : s.Nodup) : s.count k = if k ∈ s then 1 else 0 := by
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    have := Multiset.nodup_iff_count_le_one.mp h k
    have := Multiset.count_pos.mpr hk
    omega
  · rw [if_neg hk, Multiset.count_eq_zero.mpr hk]

example : (Icc a b).count k = if a ≤ k ∧ k ≤ b then 1 else 0 := by
  simp only [indicator k (Icc a b) nodup_Icc, mem_Icc]
example : (Ico a b).count k = if a ≤ k ∧ k < b then 1 else 0 := by
  simp only [indicator k (Ico a b) nodup_Ico, mem_Ico]
example : (Ioc a b).count k = if a < k ∧ k ≤ b then 1 else 0 := by
  simp only [indicator k (Ioc a b) nodup_Ioc, mem_Ioc]
example : (Ioo a b).count k = if a < k ∧ k < b then 1 else 0 := by
  simp only [indicator k (Ioo a b) nodup_Ioo, mem_Ioo]
example : min a b = if a < b then a else b := by split <;> omega
example : max a b = if a > b then a else b := by split <;> omega
example : s ⊂ t ↔ s ⊆ t ∧ ¬ t ⊆ s := Iff.rfl
example : (∅ : Multiset ℤ) = 0 := rfl
example : k ∈ s.toFinset ↔ 0 < s.count k := mem_toFinset.trans count_pos.symm
example (u : Finset ℤ) : u.val.count k = if k ∈ u then 1 else 0 :=
  indicator k _ u.nodup
example (u v : Finset ℤ) : u = v ↔ ∀ x, x ∈ u ↔ x ∈ v := Finset.ext_iff
example (u v : Finset ℤ) : u ⊂ v ↔ u ⊆ v ∧ ¬ v ⊆ u := Iff.rfl
example (u v : Finset ℤ) : Disjoint u v ↔ ∀ ⦃x⦄, x ∈ u → x ∉ v := Finset.disjoint_left
example (u : Finset ℤ) : u.Nonempty ↔ ∃ x, x ∈ u := Iff.rfl
example (u v : Finset ℤ) : k ∈ u ∪ v ↔ k ∈ u ∨ k ∈ v := Finset.mem_union
example (u v : Finset ℤ) : k ∈ u ∩ v ↔ k ∈ u ∧ k ∈ v := Finset.mem_inter
example (u : Finset ℤ) : k ∈ insert a u ↔ k = a ∨ k ∈ u := Finset.mem_insert
example (u : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    k ∈ u.filter p ↔ k ∈ u ∧ p k := Finset.mem_filter

end CPPLMultisetOrder
