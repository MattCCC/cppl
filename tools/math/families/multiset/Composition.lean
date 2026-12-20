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

-- Each injection preserves its own multiplicities, even when both
-- source multisets contain the same integer.
private theorem leftTag : (s.disjSum t).count (Sum.inl x) = s.count x := by
  unfold Multiset.disjSum
  rw [Multiset.count_add]
  have l : (s.map (Sum.inl : ℤ → ℤ ⊕ ℤ)).count (.inl x) = s.count x := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z u ih => simp [Multiset.count_cons, ih]
  have r : (t.map (Sum.inr : ℤ → ℤ ⊕ ℤ)).count (.inl x) = 0 := by simp
  rw [l, r, add_zero]

private theorem rightTag : (s.disjSum t).count (Sum.inr x) = t.count x := by
  unfold Multiset.disjSum
  rw [Multiset.count_add]
  have r : (t.map (Sum.inr : ℤ → ℤ ⊕ ℤ)).count (.inr x) = t.count x := by
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons z u ih => simp [Multiset.count_cons, ih]
  have l : (s.map (Sum.inl : ℤ → ℤ ⊕ ℤ)).count (.inr x) = 0 := by simp
  rw [l, r, zero_add]

example (u v : Multiset ℤ) :
    s.disjSum t ≤ u.disjSum v ↔ ∀ k, s.count k ≤ u.count k ∧ t.count k ≤ v.count k := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h k
    simpa only [leftTag, rightTag] using And.intro (h (.inl k)) (h (.inr k))
  · rintro h (k|k)
    · simpa only [leftTag] using (h k).1
    · simpa only [rightTag] using (h k).2

example : (s.disjSum t).card = s.card + t.card := Multiset.card_disjSum s t
example (g : ℤ ⊕ ℤ → ℤ) :
    (s.disjSum t).map g = s.map (fun x => g (.inl x)) + t.map (fun x => g (.inr x)) := by
  simp [Multiset.disjSum]
example : (s.ndinsert x).card = s.card + if 0 < s.count x then 0 else 1 := by
  by_cases h : x ∈ s
  · simp [Multiset.count_pos, h]
  · simp [h]
example : s.attach.card = s.card := Multiset.card_attach
example : s.attach.Nodup ↔ s.Nodup := Multiset.nodup_attach
example : s.attach.map Subtype.val = s := Multiset.attach_map_val s
example : s.toList = [] ↔ s = 0 := Multiset.toList_eq_nil
example : s.toList = [x] ↔ s = {x} := Multiset.toList_eq_singleton_iff
example : s.toList.length = s.card := Multiset.length_toList s
example : s.toList.prod = s.prod := Multiset.prod_toList s
example : s.toList.sum = s.sum := Multiset.sum_toList s

section Antidiagonal
variable (n i j : ℕ) (u : Multiset (ℕ × ℕ))

theorem diagonalCount :
    (Multiset.Nat.antidiagonal n).count (i, j) = if i + j = n then 1 else 0 := by
  by_cases h : i + j = n
  · rw [if_pos h]
    exact Multiset.count_eq_one_of_mem (Multiset.Nat.nodup_antidiagonal n)
      (Multiset.Nat.mem_antidiagonal.mpr h)
  · rw [if_neg h, Multiset.count_eq_zero, Multiset.Nat.mem_antidiagonal]
    exact h

example : (Multiset.Nat.antidiagonal n).card = n + 1 := Multiset.Nat.card_antidiagonal n
example : (↑(List.Nat.antidiagonal n) : Multiset (ℕ × ℕ)).count (i,j) =
    if i + j = n then 1 else 0 := by
  rw [← Multiset.Nat.antidiagonal.eq_1, diagonalCount]

theorem swapCount : (u.map Prod.swap).count (i, j) = u.count (j, i) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a v ih =>
    rcases a with ⟨x, y⟩
    simp [Multiset.count_cons, ih, and_comm]

private def step (inc : Bool) (x : ℕ) := if inc then x + 1 else x
private def back (inc : Bool) (x : ℕ) := if inc then x - 1 else x

private theorem preimage (inc : Bool) (x y : ℕ) :
    x = step inc y ↔ (inc = false ∨ 0 < x) ∧ back inc x = y := by
  cases inc <;> simp [step, back]
  omega

private theorem shiftCount (left right : Bool) :
    (u.map (Prod.map (step left) (step right))).count (i, j) =
      if (left = false ∨ 0 < i) ∧ (right = false ∨ 0 < j) then
        u.count (back left i, back right j) else 0 := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a v ih =>
    rcases a with ⟨x, y⟩
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons]
    by_cases h : left = false ∨ 0 < i <;> by_cases k : right = false ∨ 0 < j <;>
      simp [Prod.map, preimage, h, k]

example : (u.map (Prod.map Nat.succ id)).count (i, j) =
    if 0 < i then u.count (i - 1, j) else 0 := by
  simpa [step, back, id_def] using shiftCount i j u true false
example : (u.map (Prod.map id Nat.succ)).count (i, j) =
    if 0 < j then u.count (i, j - 1) else 0 := by
  simpa [step, back, id_def] using shiftCount i j u false true
example : (u.map (Prod.map Nat.succ Nat.succ)).count (i, j) =
    if 0 < i ∧ 0 < j then u.count (i - 1, j - 1) else 0 := by
  simpa [step, back] using shiftCount i j u true true
end Antidiagonal
end CPPLMultisetComposition
