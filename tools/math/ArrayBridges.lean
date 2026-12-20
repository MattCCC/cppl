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
variable (p : α → Bool)
example : xs.toList.countP p = xs.countP p := Array.countP_toList
example [BEq α] : xs.toList.count a = xs.count a := Array.count_toList
example [BEq α] : (xs.erase a).toList = xs.toList.erase a := Array.toList_erase xs a
example : (xs.eraseIdxIfInBounds i).toList = xs.toList.eraseIdx i := Array.toList_eraseIdxIfInBounds
example : (xs.setIfInBounds i a).toList = xs.toList.set i a := Array.toList_setIfInBounds
example : (xs.takeWhile p).toList = xs.toList.takeWhile p := Array.toList_takeWhile
example : (xs.filter p).toList = xs.toList.filter p := Array.toList_filter
example : xs.toList.all p = xs.all p := Array.all_toList
example : xs.toList.any p = xs.any p := Array.any_toList
example (l : List α) : (xs ++ l).toList = xs.toList ++ l := Array.toList_appendList
example (h : i ≤ xs.size) : (xs.insertIdx i a h).toList = xs.toList.insertIdx i a :=
  Array.toList_insertIdx h
variable (l : List α)
example : xs.toList[i]? = xs[i]? := Array.getElem?_toList
example : xs.toList.getLast? = xs.back? := by
  rw [List.getLast?_eq_getElem?, Array.back?_eq_getElem?, Array.length_toList, Array.getElem?_toList]
example : l.head? = l[0]? := List.head?_eq_getElem?
example : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
example (h : i < l.length) : l[i]? = some l[i] := List.getElem?_eq_getElem h
example (h : l.length ≤ i) : l[i]? = none := List.getElem?_eq_none h
example (x y : Option α) : x = y ↔
    (x.isSome = y.isSome ∧ ∀ hx hy, x.get hx = y.get hy) := by
  cases x <;> cases y <;> simp
example (x y : Option α) : x.or y = if x.isSome then x else y := by
  cases x <;> rfl
example : l.find? p = l[l.findIdx p]? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.findIdx_cons, h, ih]
example : xs.toList.find? p = xs.find? p := Array.find?_toList
example (c : Prop) [Decidable c] (x y : Option α) :
    (if c then x else y).isSome = if c then x.isSome else y.isSome := by
  by_cases h : c <;> simp [h]
end CPPLArrays
