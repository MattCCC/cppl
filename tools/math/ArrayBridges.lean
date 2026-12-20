import Mathlib
set_option autoImplicit false
namespace CPPLArrays
variable {α β : Type} (xs ys : Array α) (a : α) (n i j : Nat)
example : xs.toList = ys.toList ↔ xs = ys := Array.toList_inj
example : xs.toList.length = xs.size := Array.length_toList
example : a ∈ xs.toList ↔ a ∈ xs := Array.mem_toList_iff
example : (xs.push a).toList = xs.toList ++ [a] := Array.toList_push
example : xs.pop.toList = xs.toList.dropLast := Array.toList_pop
example : (xs ++ ys).toList = xs.toList ++ ys.toList := Array.toList_append
example : xs.reverse.toList = xs.toList.reverse := Array.toList_reverse
example : (Array.replicate n a).toList = List.replicate n a := Array.toList_replicate
example (f : α → β) : (xs.map f).toList = xs.toList.map f := Array.toList_map
example (s : List α) : s.toArray.toList = s := List.toList_toArray
example (s : List α) : (Array.mk s).toList = s := rfl
example : (Array.emptyWithCapacity n : Array α).toList = [] := by
  rw [Array.emptyWithCapacity_eq, Array.toList_empty]
example : (xs.extract i j).toList = (xs.toList.take j).drop i := by
  rw [Array.toList_extract, List.extract_eq_drop_take, List.drop_take]
example (h : i < xs.size) : xs.toList[i] = xs[i] := Array.getElem_toList h
example (h : i < xs.size) : (xs.set i a h).toList = xs.toList.set i a :=
  Array.toList_set xs i a h
example (h : i < xs.size) : (xs.eraseIdx i h).toList = xs.toList.eraseIdx i :=
  Array.toList_eraseIdx
example (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).toList = (xs.toList.set i xs[j]).set j xs[i] :=
  Array.toList_swap xs i j hi hj
end CPPLArrays
