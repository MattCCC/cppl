import Mathlib
set_option autoImplicit false
namespace CPPLMultisetComposition
open Multiset
variable (s t : Multiset ℤ) (x y a b : ℤ)
private theorem first : (t.map (Prod.mk a)).count (x,y) =
    if x = a then t.count y else 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons z u ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons]
    by_cases h : x = a <;> simp [h, Ne.symm]

private theorem second : (s.map (fun x => (x,b))).count (x,y) =
    if y = b then s.count x else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z u ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons]
    by_cases h : y = b <;> simp [h, Ne.symm]

example : (s ×ˢ t).count (x,y) = s.count x * t.count y := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z u ih =>
    rw [Multiset.cons_product, Multiset.count_add, first, ih, Multiset.count_cons]
    by_cases h : x = z <;> simp [h, add_mul, add_comm]

example : (s ×ˢ t).card = s.card * t.card := Multiset.card_product s t
example : (x,y) ∈ s.product t ↔ x ∈ s ∧ y ∈ t := Multiset.mem_product
example (l r : List ℤ) : (l : Multiset ℤ) ×ˢ (r : Multiset ℤ) = ↑(l ×ˢ r) :=
  Multiset.coe_product l r
example (q : ℤ → Multiset ℤ) : (s.bind q).count y =
    (s.map fun z => (q z).count y).sum := Multiset.count_bind
example (u : Multiset (Multiset ℤ)) : u.join.count x =
    (u.map (Multiset.count x)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons z u ih => simp [Multiset.join_cons, Multiset.count_add, ih]
example (l : List ℤ) (w : ℤ → ℕ) (i : ℕ) (hi : i < l.length) :
    ((l.take (i+1)).map w).sum = ((l.take i).map w).sum + w l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp
example (l : List ℤ) (w : ℤ → ℕ) :
    ((l : Multiset ℤ).map w).sum = (l.map w).sum := by simp
example (l r : List ℤ) (w : ℤ → ℕ) (h : l.Perm r) :
    (l.map w).sum = (r.map w).sum := (h.map w).sum_eq
end CPPLMultisetComposition
