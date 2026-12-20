import Mathlib
set_option autoImplicit false
namespace CPPLMultisetObservations
open Multiset

variable (s : Multiset ℤ) (xs ys : List ℤ) (a : ℤ) (f : ℤ → ℤ)

-- A count of a mapped value counts all preimages with their multiplicities.
example : (s.map f).count a = (s.filter fun x => a = f x).card :=
  Multiset.count_map f s a
example : (s.map f).card = s.card := Multiset.card_map _ _
example : (xs : Multiset ℤ).map f = ↑(xs.map f) := map_coe _ _
example : (xs : Multiset ℤ) = ↑ys ↔ xs.Perm ys := coe_eq_coe
example : (xs : Multiset ℤ) ≤ ↑ys ↔ xs.Subperm ys := coe_le
example : (xs : Multiset ℤ) ⊆ ↑ys ↔ xs ⊆ ys := coe_subset
example : Disjoint (xs : Multiset ℤ) ↑ys ↔ xs.Disjoint ys := coe_disjoint _ _
example : (xs : Multiset ℤ).Nodup ↔ xs.Nodup := coe_nodup
example : (xs : Multiset ℤ) = {a} ↔ xs = [a] := coe_eq_singleton
example : (xs : Multiset ℤ).ndunion ↑ys = ↑(xs ∪ ys) := coe_ndunion _ _
example : (xs : Multiset ℤ).ndinter ↑ys = ↑(xs ∩ ys) := coe_ndinter _ _
example : (xs : Multiset ℤ).ndinsert a = ↑(insert a xs) := coe_ndinsert _ _
example : (xs : Multiset ℤ) ∩ ↑ys = ↑(xs.bagInter ys) := coe_inter _ _
example : (xs : Multiset ℤ) - ↑ys = ↑(xs.diff ys) := coe_sub _ _
example : (xs : Multiset ℤ).dedup = ↑xs.dedup := coe_dedup _
example : (xs : Multiset ℤ).erase a = ↑(xs.erase a) := coe_erase _ _
example (b : ℤ) : ((s.erase a).map f).count b =
    if 0 < s.count a ∧ b = f a then (s.map f).count b - 1 else (s.map f).count b := by
  simp only [count_pos]
  by_cases ha : a ∈ s
  · have he := congrArg (fun t : Multiset ℤ => (t.map f).count b) (cons_erase ha)
    simp only [map_cons, count_cons] at he
    by_cases hb : b = f a <;> simp [ha, hb] at he ⊢ <;> omega
  · simp [ha]
example : (s.toList : Multiset ℤ) = s := coe_toList s
example : (xs.reverse : Multiset ℤ) = ↑xs := coe_reverse xs
example : s.toFinset.card = s.dedup.card := card_toFinset s
example : Multiset.foldl (fun x y => x * y) 1 s = 1 * s.prod := by
  rw [← Multiset.prod_eq_foldl, one_mul]
example : Multiset.foldr (fun x y => x * y) 1 s = 1 * s.prod := by
  rw [← Multiset.prod_eq_foldr, one_mul]
example : Multiset.foldl (fun x y => x + y) 0 s = 0 + s.sum := by
  rw [← Multiset.sum_eq_foldl, zero_add]
example : Multiset.foldr (fun x y => x + y) 0 s = 0 + s.sum := by
  rw [← Multiset.sum_eq_foldr, zero_add]
example {α : Type} [SemilatticeSup α] [OrderBot α] (t : Multiset α) :
    t.sup = @Multiset.fold α (fun x y => x ⊔ y) ⟨sup_comm⟩ ⟨sup_assoc⟩ ⊥ t :=
  Multiset.sup.eq_1 t
example {α : Type} [SemilatticeInf α] [OrderTop α] (t : Multiset α) :
    t.inf = @Multiset.fold α (fun x y => x ⊓ y) ⟨inf_comm⟩ ⟨inf_assoc⟩ ⊤ t :=
  Multiset.inf.eq_1 t
example (l : List ℕ) : (l : Multiset ℕ).sup = l.foldr (fun x y => x ⊔ y) ⊥ :=
  Multiset.sup_coe l
example (l : List ℕᵒᵈ) : (l : Multiset ℕᵒᵈ).inf = l.foldr (fun x y => x ⊓ y) ⊤ :=
  Multiset.inf_coe l

-- Prefix equations and independence of the representative, including
-- maps that are not injective.
variable (i : ℕ) (h : i < xs.length)
include h in
example : (xs.take (i+1)).count a =
    (xs.take i).count a + if xs[i] = a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, List.count_cons]
  simp
include h in
private theorem erasePrefix : (xs.take (i+1)).erase a =
    (xs.take i).erase a ++ (if xs[i] = a ∧ a ∉ xs.take i then [] else [xs[i]]) := by
  rw [List.take_succ_eq_append_getElem h]
  by_cases ha : a ∈ xs.take i
  · rw [List.erase_append_left _ ha, if_neg (fun p => p.2 ha)]
  · rw [List.erase_append_right _ ha, List.erase_of_not_mem ha]
    by_cases he : xs[i] = a
    · simp [ha, he]
    · rw [if_neg (fun p => he p.1), List.erase_of_not_mem (by simpa using Ne.symm he)]
include h in
example : (((xs.take (i+1)).erase a).map f).sum =
    (((xs.take i).erase a).map f).sum + if xs[i] = a ∧ (xs.take i).count a = 0 then 0 else f xs[i] := by
  rw [erasePrefix xs a i h, List.map_append, List.sum_append]
  simp only [List.count_eq_zero]
  split <;> simp
include h in
example : (((xs.take (i+1)).erase a).map f).prod =
    (((xs.take i).erase a).map f).prod * if xs[i] = a ∧ (xs.take i).count a = 0 then 1 else f xs[i] := by
  rw [erasePrefix xs a i h, List.map_append, List.prod_append]
  simp only [List.count_eq_zero]
  split <;> simp
include h in
example : ((xs.take (i+1)).map f).count a =
    ((xs.take i).map f).count a + if f xs[i] = a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.count_append]
  rw [List.map_singleton, List.count_cons]
  simp
include h in
example : ((xs.take (i+1)).map f).sum = ((xs.take i).map f).sum + f xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]
  simp
include h in
example : ((xs.take (i+1)).map f).prod = ((xs.take i).map f).prod * f xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.prod_append]
  simp
example (hp : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum ∧ (xs.map f).prod = (ys.map f).prod ∧
    ∀ x, (xs.map f).count x = (ys.map f).count x := by
  have he : (xs.map f : Multiset ℤ) = ↑(ys.map f) := coe_eq_coe.mpr (hp.map f)
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [← sum_coe, ← sum_coe, he]
  · rw [← prod_coe, ← prod_coe, he]
  · rw [← coe_count, ← coe_count, he]

example (n k : ℕ) : (range n).count k = if k < n then 1 else 0 := by
  by_cases hk : k ∈ range n
  · rw [if_pos (mem_range.mp hk)]
    have := nodup_iff_count_le_one.mp (nodup_range n) k
    have := count_pos.mpr hk
    omega
  · rw [if_neg (mt mem_range.mpr hk), count_eq_zero.mpr hk]

example (t : Multiset ℕ) (b k : ℕ) :
    (t.map (fun x => b + x)).count k = if k < b then 0 else t.count (k-b) := by
  split
  · apply count_eq_zero.mpr
    intro hm
    obtain ⟨x, _, he⟩ := mem_map.mp hm
    omega
  · have eq : b + (k-b) = k := by omega
    have hc := count_map_eq_count' (fun x => b+x) t (fun _ _ h => Nat.add_left_cancel h) (k-b)
    rw [eq] at hc
    exact hc

-- For infimum the carrier is the order dual of the naturals. Its top
-- is zero and its meet is the ordinary maximum.
example (t : Multiset ℕ) (b : ℕ) :
    t.sup = b ↔ (∀ x ∈ t, x ≤ b) ∧ (b = 0 ∨ b ∈ t) := by
  constructor
  · rintro rfl
    refine ⟨fun _ h => le_sup h, ?_⟩
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      rw [sup_cons]
      change max a t.sup = 0 ∨ max a t.sup ∈ a ::ₘ t
      rcases le_total a t.sup with h | h
      · rw [max_eq_right h, mem_cons]
        tauto
      · rw [max_eq_left h]; simp
  · rintro ⟨h, rfl | hb⟩
    · exact le_antisymm (sup_le.mpr h) (Nat.zero_le _)
    · exact le_antisymm (sup_le.mpr h) (le_sup hb)
example (t : Multiset ℕ) :
    (show Multiset ℕᵒᵈ from t).inf = (show ℕᵒᵈ from t.sup) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | @cons a t ih =>
    rw [inf_cons, sup_cons, ih]
    rfl

example (p : ℤ → Prop) (h : ∀ a ∈ s, p a) :
    s.pmap (fun a (_ : p a) => f a) h = s.map f := pmap_eq_map p f s h
example (g : ℤ → Option ℤ) :
    (xs : Multiset ℤ).filterMap g = ↑(xs.filterMap g) := filterMap_coe _ _
include h in
example (g : ℤ → Option ℤ) :
    ((xs.take (i+1)).filterMap g).count a =
    ((xs.take i).filterMap g).count a + if g xs[i] = some a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.filterMap_append, List.count_append]
  cases he : g xs[i] with
  | none => simp [he]
  | some b =>
    simp only [List.filterMap_cons, he, List.filterMap_nil]
    rw [List.count_cons]
    by_cases hab : a = b
    · subst b; simp
    · simp [Ne.symm hab]

private def shifted (c x y : ℤ) := x + y + c
private def stepL (w : ℤ → ℤ) (x y : ℤ) := x + w y
private def stepR (w : ℤ → ℤ) (x y : ℤ) := w x + y
private theorem shiftComm (c : ℤ) : Std.Commutative (shifted c) :=
  ⟨by intros; unfold shifted; omega⟩
private theorem shiftAssoc (c : ℤ) : Std.Associative (shifted c) :=
  ⟨by intros; unfold shifted; omega⟩
private theorem stepLComm (w : ℤ → ℤ) : RightCommutative (stepL w) :=
  ⟨by intros; unfold stepL; omega⟩
private theorem stepRComm (w : ℤ → ℤ) : LeftCommutative (stepR w) :=
  ⟨by intros; unfold stepR; omega⟩

-- These equalities hold for every representative and arbitrary initial
-- value. The sum of the increments depends only on the multiset.
example (c : ℤ) : @Multiset.fold ℤ (shifted c) (shiftComm c) (shiftAssoc c) a ↑xs =
    a + (xs.map (fun x => x + c)).sum := by
  rw [@coe_fold_r ℤ (shifted c) (shiftComm c) (shiftAssoc c)]
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, shifted]; omega
example : @Multiset.foldl ℤ ℤ (stepL f) (stepLComm f) a ↑xs = a + (xs.map f).sum := by
  rw [@coe_foldl ℤ ℤ (stepL f) (stepLComm f)]
  clear h
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, stepL]; omega
example : @Multiset.foldr ℤ ℤ (stepR f) (stepRComm f) a ↑xs = a + (xs.map f).sum := by
  rw [@coe_foldr ℤ ℤ (stepR f) (stepRComm f)]
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, stepR]; omega
section
variable (g : ℤ → ℤ → ℤ)
example [LeftCommutative g] :
    Multiset.foldr g a s = Multiset.foldl (fun x y => g y x) a s :=
  Multiset.foldr_swap _ _ _
example [RightCommutative g] :
    Multiset.foldl g a s = Multiset.foldr (fun x y => g y x) a s :=
  Multiset.foldl_swap _ _ _
example [LeftCommutative g] :
    Multiset.foldr g a ↑xs = List.foldl (fun x y => g y x) a xs :=
  Multiset.coe_foldr_swap _ _ _
end
end CPPLMultisetObservations
