import Mathlib
open Std
set_option autoImplicit false

namespace CPPLDictionary

-- These are specializations at the concrete instances used by the adapter.
-- In particular, representative keys agree with the integer used to query them.
variable (k a v fallback : Int)
example : ((k == a) = true) ↔ k = a := beq_iff_eq
example : compare k a = Ordering.eq ↔ k = a := Std.compare_eq_iff_eq

section
variable (m : ExtHashMap Int Int)
example : m.contains a = m[a]?.isSome := ExtHashMap.contains_eq_isSome_getElem?
example : m.getD a fallback = m[a]?.getD fallback := ExtHashMap.getD_eq_getD_getElem?
example : m.getKeyD a fallback = (m.getKey? a).getD fallback :=
  ExtHashMap.getKeyD_eq_getD_getKey?
example (h : a ∈ m) : m.getKey? a = some a := ExtHashMap.getKey?_eq_some h
example (h : a ∉ m) : m.getKey? a = none := ExtHashMap.getKey?_eq_none h
example : m[a]? = some v ↔ ∃ h : a ∈ m, m[a] = v := ExtHashMap.getElem?_eq_some_iff
example : (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  simp only [ExtHashMap.getElem?_insert, beq_iff_eq]
example : (m.insertIfNew k v)[a]? = if k = a ∧ k ∉ m then some v else m[a]? := by
  simp only [ExtHashMap.getElem?_insertIfNew, beq_iff_eq]
example : (m.erase k)[a]? = if k = a then none else m[a]? := by
  simp only [ExtHashMap.getElem?_erase, beq_iff_eq]
example (p : Int → Int → Bool) : (m.filter p)[a]? = m[a]?.filter (p a) := by
  exact ExtHashMap.getElem?_filter'
end

section
variable (s : ExtHashSet Int)
example : s.contains a = (s.get? a).isSome := ExtHashSet.contains_eq_isSome_get?
example (h : a ∈ s) : s.get? a = some a := ExtHashSet.get?_eq_some h
example (h : a ∉ s) : s.get? a = none := ExtHashSet.get?_eq_none h
example : s.getD a fallback = (s.get? a).getD fallback := ExtHashSet.getD_eq_getD_get?
example : a ∈ s.insert k ↔ k = a ∨ a ∈ s := by simp only [ExtHashSet.mem_insert, beq_iff_eq]
example : a ∈ s.erase k ↔ k ≠ a ∧ a ∈ s := by
  simp [ExtHashSet.mem_erase, ne_eq]
end

example (m : HashMap Int Int) : m.isEmpty = true ↔ ∀ a, a ∉ m :=
  HashMap.isEmpty_iff_forall_not_mem
example (s : HashSet Int) : s.isEmpty = true ↔ ∀ a, a ∉ s :=
  HashSet.isEmpty_iff_forall_not_mem
example (m : TreeMap Int Int) : m.isEmpty = true ↔ ∀ a, a ∉ m :=
  TreeMap.isEmpty_iff_forall_not_mem
example (s : TreeSet Int) : s.isEmpty = true ↔ ∀ a, a ∉ s :=
  TreeSet.isEmpty_iff_forall_not_mem
example (m : TreeMap Int Int) : a ∈ m.erase k ↔ k ≠ a ∧ a ∈ m := by
  simp only [TreeMap.mem_erase, ne_eq, Std.compare_eq_iff_eq]
example (s : TreeSet Int) : a ∈ s.erase k ↔ k ≠ a ∧ a ∈ s := by
  simp only [TreeSet.mem_erase, ne_eq, Std.compare_eq_iff_eq]

end CPPLDictionary
