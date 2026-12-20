import Mathlib
set_option autoImplicit false
namespace CPPLVector

variable {α β : Type} {n m : ℕ} (s : Vector α n) (t : Vector α m) (x : α)
variable (i j k : ℕ)

example : s.toArray.size = n := s.size_toArray
example : s.toList.length = n := by simp
example (a : Array α) (h : a.size = n) : (Vector.mk a h).toArray = a := rfl
example (a : Array α) (h : a.size = n) : (Vector.mk a h).toList = a.toList := rfl
example (u : Vector α n) : s = u ↔ ∀ i (h : i < n), s[i] = u[i] := Vector.ext_iff
example (e : n = m) (h : i < m) : (s.cast e)[i] = s[i] := Vector.getElem_cast h
example (a : Fin n) : s.get a = s[a.val] := Vector.get_eq_getElem s a
example (a : Fin n) : (s.push x).get a.castSucc = s.get a := Vector.get_push_castSucc s x a
example : (s.push x).get (Fin.last n) = x := Vector.get_push_last s x
example (a : Fin n) : s.reverse.get a = s.get a.rev := Vector.get_reverse s a
example (a : Fin n) : a.rev.val = n - 1 - a.val := by simp [Fin.rev]; omega
example (u : Vector α (n + 1)) (a : Fin n) : u.tail.get a = u.get a.succ := Vector.get_tail u a
example (a : Fin n) : a.succ.val = a.val + 1 ∧ a.castSucc.val = a.val := ⟨rfl, rfl⟩
example : (Fin.last n).val = n := rfl

example : (Vector.emptyWithCapacity (α := α) i).toList = [] := Vector.toList_emptyWithCapacity
example : (Array.emptyWithCapacity (α := α) i).toList = [] := rfl
example : (s.shrink i).toList = s.toList.take i := by
  rw [Vector.shrink_eq_take, Vector.toList_take]
example (a : Array α) : (a.shrink i).toList = a.toList.take i := Array.toList_shrink
example : (s.set! i x).toArray = s.toArray.setIfInBounds i x := by
  rw [Vector.toArray_set!, Array.set!_eq_setIfInBounds]
example (a : Array α) : (a.set! i x).toList = a.toList.set i x := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
example (a : Array α) (h : i < a.size) : a.swapAt i x h = (a[i], a.set i x h) :=
  Array.swapAt.eq_1 a i x h
example (a : Array α) : a.swapAt! i x =
    if h : i < a.size then (a[i], a.set i x h) else (x, a) := by
  rw [Array.swapAt!.eq_1]
  split
  · exact Array.swapAt.eq_1 _ _ _ _
  · rfl
example (h : i < n) :
    ((s.swapAt i x h).1, (s.swapAt i x h).2.toArray) = s.toArray.swapAt i x (by simpa) := by
  rw [Vector.swapAt.eq_1]
example : ((s.swapAt! i x).1, (s.swapAt! i x).2.toArray) = s.toArray.swapAt! i x := by
  rw [Vector.swapAt!.eq_1]
example (a : Array α) : (Array.leftpad i x a).toList =
    List.replicate (i - a.size) x ++ a.toList := by
  rw [Array.leftpad.eq_1, Array.toList_append, Array.toList_replicate]
example (a : Array α) : (Array.rightpad i x a).toList =
    a.toList ++ List.replicate (i - a.size) x := by
  rw [Array.rightpad.eq_1, Array.toList_append, Array.toList_replicate]
private theorem castList {a b : ℕ} (h : a = b) (v : Vector α a) :
    (Vector.cast h v).toList = v.toList := by
  subst b
  rfl
example : (Vector.leftpad i x s).toList = List.replicate (i - n) x ++ s.toList := by
  rw [Vector.leftpad.eq_1, castList, Vector.toList_append, Vector.toList_replicate]
example : (Vector.rightpad i x s).toList = s.toList ++ List.replicate (i - n) x := by
  rw [Vector.rightpad.eq_1, castList, Vector.toList_append, Vector.toList_replicate]
example : x ∈ s ↔ ∃ i, ∃ h : i < n, s[i] = x := Vector.mem_iff_getElem
example (h : i < n) : s.toArray[i]'(by simpa) = s[i] := by simp
example (h : i < n) : s.toList[i]'(by simpa) = s[i] := by simp
example (h : i < n) : s[i]? = some s[i] := Vector.getElem?_eq_getElem h
example (h : n ≤ i) : s[i]? = none := Vector.getElem?_eq_none h
example : s.back? = s[n-1]? := Vector.back?_eq_getElem?
example [NeZero n] : s.back = s[n-1]'(by have := Nat.pos_of_neZero n; omega) :=
  Vector.back_eq_getElem
example (y z : Option α) : y = z ↔
    (y.isSome = z.isSome ∧ ∀ hy hz, y.get hy = z.get hz) := by
  cases y <;> cases z <;> simp
example (h : i < n + m) : (s ++ t)[i] = if h' : i < n then s[i] else t[i-n] :=
  Vector.getElem_append h
example (h : i < n + 1) : (s.push x)[i] = if h' : i < n then s[i] else x := Vector.getElem_push h
example (h : i < n - 1) : s.pop[i] = s[i] := Vector.getElem_pop h
example (h : i < n - 1) : s.tail[i] = s[1+i] := by simp [Nat.add_comm]
example (h : i < min j n) : (s.take j)[i] = s[i] := Vector.getElem_take h
example (h : i < n - j) : (s.drop j)[i] = s[j+i] := Vector.getElem_drop h
example (h : i < min k n - j) : (s.extract j k)[i] = s[j+i] := Vector.getElem_extract h
example (h : i < n) : (Vector.replicate n x)[i] = x := Vector.getElem_replicate h
example (h : i < n) : s.reverse[i] = s[n-1-i] := Vector.getElem_reverse h
example (h : i < n) (g : j < n) : (s.set i x h)[j] = if i = j then x else s[j] :=
  Vector.getElem_set h g
example (g : j < n) : (s.setIfInBounds i x)[j] = if i = j then x else s[j] :=
  Vector.getElem_setIfInBounds g
example (h : i < n) (g : j < n) (w : k < n) :
    (s.swap i j h g)[k] = if k = i then s[j] else if k = j then s[i] else s[k] :=
  Vector.getElem_swap h g w
example (h : i ≤ n) (g : j < n+1) :
    (s.insertIdx i x h)[j] = if h₁ : j < i then s[j] else if _h₂ : j = i then x else s[j-1] :=
  Vector.getElem_insertIdx h g
example (h : i < n) (g : j < n-1) :
    (s.eraseIdx i h)[j] = if _h₁ : j < i then s[j] else s[j+1] :=
  Vector.getElem_eraseIdx h g
example (f : α → β) (h : i < n) : (s.map f)[i] = f s[i] := Vector.getElem_map f h
example (p : α → Bool) : s.any p = true ↔ ∃ i, ∃ h : i < n, p s[i] = true :=
  Vector.any_eq_true
example (p : α → Bool) : s.all p = true ↔ ∀ i (h : i < n), p s[i] = true :=
  Vector.all_eq_true
example [BEq α] [LawfulBEq α] : s.contains x = true ↔ x ∈ s := Vector.contains_iff_mem
example (h : i < n) : (Vector.range n)[i] = i := Vector.getElem_range h
example (h : i < n) : (Vector.range' j n k)[i] = j + k*i := Vector.getElem_range' h
example (p : α → Bool) : s.countP p = s.toList.countP p := by simp
example [BEq α] : s.count x = s.toList.count x := by simp

example (p : ℕ → Prop) : (∀ i, i < n+1 → p i) ↔ (∀ i, i < n → p i) ∧ p n := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨h, e⟩ i hi
    by_cases w : i = n
    · exact w.symm ▸ e
    · exact h i (by omega)
example (f : Fin n → α) (h : i < n) : (Vector.ofFn f)[i] = f ⟨i,h⟩ := by simp
example (f : Fin n → α) : ∃ v : Vector α n, ∀ i : Fin n, v.get i = f i := by
  exact ⟨Vector.ofFn f, fun i => by simp [Vector.get_eq_getElem]⟩
example (xs : List α) (p : α → Bool) (h : i < xs.length) :
    (xs.take (i+1)).countP p = (xs.take i).countP p + if p xs[i] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append]
  simp
example [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) (h : i < xs.length) :
    (xs.take (i+1)).count x = (xs.take i).count x + if xs[i] = x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, List.count_cons]
  simp
example [BEq α] [LawfulBEq α] (a b : α) : (a == b) = true ↔ a = b := beq_iff_eq
example (h : i < n) : (Array.range n)[i]'(by simpa) = i := by simp
example (h : i < n) : (Array.range' j n k)[i]'(by simpa) = j + k*i := by simp
example (h : i < n) : (List.range n)[i]'(by simpa) = i := by simp

example (a b : Vector ℤ n) : a.Perm b ↔ ∀ x, a.toList.count x = b.toList.count x := by
  rw [Vector.perm_iff_toList_perm, List.perm_iff_count]
example (a b : Array ℤ) : a.Perm b ↔ ∀ x, a.toList.count x = b.toList.count x := by
  rw [Array.perm_iff_toList_perm, List.perm_iff_count]
example (a : Array α) (h : 0 < a.size) : a.back h = a[a.size-1] := by
  rw [Array.back_eq_getElem]
example (a : Array α) (p : α → Bool) : a.any p = a.toList.any p := by simp
example (a : Array α) (p : α → Bool) : a.all p = a.toList.all p := by simp
example (xs : List α) (p : α → Bool) :
    xs.any p = true ↔ ∃ i, ∃ h : i < xs.length, p xs[i] = true := by
  simp [List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hp⟩
    exact ⟨k, hk, hp⟩
  · rintro ⟨k, hk, hp⟩
    exact ⟨xs[k], ⟨k, hk, rfl⟩, hp⟩
example (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ i (h : i < xs.length), p xs[i] = true := by
  simp [List.mem_iff_getElem]
  constructor
  · exact fun g k hk => g _ k hk rfl
  · rintro g _ k hk rfl
    exact g k hk
example (a : Array α) (h : i < a.size - j) :
    (a.drop j)[i]'(by simpa [Array.drop]) = a[j+i] := by simp [Array.drop]
example (a : Array α) (h : i < min j a.size) :
    (a.take j)[i]'(by simpa [Array.take] using h) = a[i] := by simp [Array.take]
example (a : Array α) (h : i < min k a.size - j) :
    (a.extract j k)[i]'(by simpa) = a[j+i] := by simp
example (d : ℕ) : optParam ℕ d = ℕ := rfl

-- The unchecked entry points are used only with an incoming bound.
example (h : i ≤ n) : s.insertIdx! i x = s.insertIdx i x h := by
  simp [Vector.insertIdx!, h]
example (h : i < n) : s.eraseIdx! i = s.eraseIdx i h := by
  simp [Vector.eraseIdx!, h]
example (h : i ≤ n) : (s.insertIdx i x h).toList = s.toList.insertIdx i x :=
  Vector.toList_insertIdx h
example (h : i < n) : (s.eraseIdx i h).toList = s.toList.eraseIdx i :=
  Vector.toList_eraseIdx h
example (h : i ≤ n) : (s.insertIdx! i x).toArray = s.toArray.insertIdx! i x :=
  Vector.toArray_insertIdx! h
example (h : i < n) : (s.eraseIdx! i).toArray = s.toArray.eraseIdx! i :=
  Vector.toArray_eraseIdx! h
example (a : Array α) : a.toVector.toArray = a := rfl
example : (s.swapIfInBounds i j).toArray =
    if hi : i < n then (if hj : j < n then (s.swap i j hi hj).toArray else s.toArray)
    else s.toArray := by
  rw [Vector.toArray_swapIfInBounds]
  unfold Array.swapIfInBounds
  have size := s.size_toArray
  split_ifs <;> first | rfl | omega

example (a : Array α) (p q : α → Bool) :
    (a.filter p).all q = a.all (fun z => !p z || q z) := Array.all_filter
example (a : Array α) (p q : α → Bool) :
    (a.filter p).any q = a.any (fun z => p z && q z) := Array.any_filter
example [BEq α] (a : Array α) (p : α → Bool) :
    (a.filter p).contains x = a.any (fun z => x == z && p z) := Array.contains_filter
example (a : Array α) (f : α → Option β) (p : β → Bool) :
    (a.filterMap f).all p = a.all (fun z => (f z).elim true p) := by
  rw [Array.all_filterMap]
  congr 1
  funext z
  cases f z <;> rfl
example (a : Array α) (f : α → Option β) (p : β → Bool) :
    (a.filterMap f).any p = a.any (fun z => (f z).elim false p) := by
  rw [Array.any_filterMap]
  congr 1
  funext z
  cases f z <;> rfl
example [BEq β] (a : Array α) (f : α → Option β) (y : β) :
    (a.filterMap f).contains y = a.any (fun z => (f z).any (y == ·)) := Array.contains_filterMap

end CPPLVector
