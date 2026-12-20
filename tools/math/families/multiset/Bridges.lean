import Mathlib

set_option autoImplicit false
namespace CPPLMultiset

variable (s t : Multiset ℤ) (a b : ℤ) (n : ℕ)

-- A finite lookup with zero default need not store exactly the support.
-- A map representing a bag can always omit its zero entries.
example : (if a ∈ s then some (s.count a) else none).getD 0 = s.count a := by
  by_cases h : a ∈ s
  · simp [h]
  · simp [h]

-- Conversely every finite map with natural payloads denotes a bag, even
-- when some present keys carry zero. The finite key set supplies support.
example (keys : Finset ℤ) (f : ℤ → ℕ) :
    ∃ bag : Multiset ℤ, ∀ x, bag.count x = if x ∈ keys then f x else 0 := by
  induction keys using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k keys hk ih =>
    obtain ⟨bag, hb⟩ := ih
    refine ⟨Multiset.replicate (f k) k + bag, ?_⟩
    intro x
    rw [Multiset.count_add, Multiset.count_replicate, hb]
    by_cases h : k = x
    · subst x
      simp [hk]
    · simp [h, Ne.symm h]

example : ∃ xs : List ℤ, ∀ x, xs.count x = s.count x := by
  refine ⟨s.toList, ?_⟩
  have h : (s.toList : Multiset ℤ) = s := by simp
  rw [Multiset.ext] at h
  simpa only [Multiset.coe_count] using h

example : s = t ↔ ∀ x, s.count x = t.count x := Multiset.ext
example : s ≤ t ↔ ∀ x, s.count x ≤ t.count x := Multiset.le_iff_count
example : s < t ↔ s ≤ t ∧ ¬ t ≤ s := lt_iff_le_not_ge
example : s ⊆ t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t := Multiset.subset_iff
example : Disjoint s t ↔ ∀ {x}, x ∈ s → x ∉ t := Multiset.disjoint_left
example : s.Nodup ↔ ∀ x, s.count x ≤ 1 := Multiset.nodup_iff_count_le_one
example : 0 < s.count a ↔ a ∈ s := Multiset.count_pos
example : (0 : Multiset ℤ).count a = 0 := by simp
example : ({b} : Multiset ℤ).count a = if a = b then 1 else 0 := Multiset.count_singleton _ _
example : (b ::ₘ s).count a = s.count a + if a = b then 1 else 0 := Multiset.count_cons _ _ _
example : (s + t).count a = s.count a + t.count a := Multiset.count_add _ _ _
example : (s - t).count a = s.count a - t.count a := Multiset.count_sub _ _ _
example : (s ∪ t).count a = max (s.count a) (t.count a) := Multiset.count_union _ _ _
example : (s ∩ t).count a = min (s.count a) (t.count a) := Multiset.count_inter _ _ _
example : (n • s).count a = n * s.count a := Multiset.count_nsmul _ _ _
example : (Multiset.replicate n b).count a = if b = a then n else 0 :=
  Multiset.count_replicate _ _ _
example : s.dedup.count a = if a ∈ s then 1 else 0 := Multiset.count_dedup _ _
example (p : ℤ → Prop) [DecidablePred p] :
    (s.filter p).count a = if p a then s.count a else 0 := Multiset.count_filter
example : (s.erase b).count a = if a = b then s.count a - 1 else s.count a := by
  by_cases h : a = b
  · subst b
    simp [Multiset.count_erase_self]
  · simp [h, Multiset.count_erase_of_ne h]
example : (s.ndinsert b).count a = if a = b ∧ s.count a = 0 then 1 else s.count a := by
  by_cases h : b ∈ s
  · rw [Multiset.ndinsert_of_mem h]
    by_cases e : a = b
    · subst b
      simp [Multiset.count_eq_zero, h]
    · simp [e]
  · rw [Multiset.ndinsert_of_notMem h, Multiset.count_cons]
    by_cases e : a = b
    · subst b
      simp [Multiset.count_eq_zero.mpr h]
    · simp [e]
example : (s.ndinter t).count a = if a ∈ t then s.count a else 0 := by
  rw [Multiset.ndinter.eq_1, Multiset.count_filter]
example : (s.ndunion t).count a = if a ∈ t then t.count a else if a ∈ s then 1 else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.cons_ndunion]
    by_cases h : a = b
    · subst b
      by_cases e : a ∈ s.ndunion t
      · rw [Multiset.ndinsert_of_mem e, ih]
        simp only [Multiset.mem_ndunion] at e
        by_cases f : a ∈ t <;> simp_all
      · rw [Multiset.ndinsert_of_notMem e, Multiset.count_cons, Multiset.count_eq_zero.mpr e]
        simp only [Multiset.mem_ndunion, not_or] at e
        simp [e.2]
    · by_cases e : b ∈ s.ndunion t
      · rw [Multiset.ndinsert_of_mem e, ih]
        simp [h]
      · rw [Multiset.ndinsert_of_notMem e, Multiset.count_cons, ih]
        simp [h]

-- Enumeration is an auxiliary witness only. Its order is unobservable.
example (xs : List ℤ) : (xs : Multiset ℤ) = s ↔ ∀ x, xs.count x = s.count x := by
  rw [Multiset.ext]
  simp
example (xs : List ℤ) : (xs : Multiset ℤ).card = xs.length := by simp
example (xs : List ℤ) (p : ℤ → Prop) [DecidablePred p] :
    (xs : Multiset ℤ).countP p = xs.countP (fun x => decide (p x)) := by simp
example (xs : List ℤ) (p : ℤ → Bool) (i : ℕ) (h : i < xs.length) :
    (xs.take (i+1)).countP p = (xs.take i).countP p + if p xs[i] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append]
  simp
example (xs : List ℤ) (i : ℕ) (h : i < xs.length) :
    (xs.take (i+1)).count a = (xs.take i).count a + if xs[i] = a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append]
  rw [List.count_cons]
  simp
example : (s.erase a).card = if a ∈ s then s.card - 1 else s.card := by
  by_cases h : a ∈ s
  · simp [h, Multiset.card_erase_of_mem h, Nat.pred_eq_sub_one]
  · simp [h]
example : (s + t).card = s.card + t.card := Multiset.card_add _ _
example : (a ::ₘ s).card = s.card + 1 := Multiset.card_cons _ _
example : (n • s).card = n * s.card := Multiset.card_nsmul _ _
example (p : ℤ → Prop) [DecidablePred p] : (s + t).countP p = s.countP p + t.countP p :=
  Multiset.countP_add _ _ _
example (p : ℤ → Prop) [DecidablePred p] :
    (a ::ₘ s).countP p = s.countP p + if p a then 1 else 0 := by
  rw [Multiset.countP_cons]
example (p : ℤ → Prop) [DecidablePred p] : (n • s).countP p = n * s.countP p := by
  rw [Multiset.countP_nsmul]
example : (Multiset.replicate n a).card = n := by simp

end CPPLMultiset
