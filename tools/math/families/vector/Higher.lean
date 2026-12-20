import Mathlib
set_option autoImplicit false
namespace CPPLVectorHigher
variable {n : ℕ} (s t : Vector ℤ n) (i : ℕ) (p : ℤ → Bool)
variable (a b : ℤ) (f : ℤ → ℤ → ℤ)

-- A finite nested map uses the original second argument on either miss.
example {ι : Type} (rows : ι → Option (ℤ → Option ℤ)) (j : ι) :
    ((rows j).bind (· a)).getD a =
      match rows j with | some row => (row a).getD a | none => a := by
  cases h : rows j <;> rfl
example (h : i < n) (g : ℕ → ℤ → ℤ) :
    (s.mapIdx g)[i] = g i s[i] := Vector.getElem_mapIdx h
example (h : i < n) (g : (j : ℕ) → ℤ → j < n → ℤ) :
    (s.mapFinIdx g)[i] = g i s[i] h := Vector.getElem_mapFinIdx h
example (h : i < n) : (s.zipWith f t)[i] = f s[i] t[i] := Vector.getElem_zipWith h
example : s < t ↔ ∃ j, ∃ h : j < n, (∀ k (_ : k < j), s[k] = t[k]) ∧ s[j] < t[j] :=
  Vector.lt_iff_exists
example : s ≤ t ↔ ¬t < s := Vector.not_lt.symm
example : s.toList < t.toList ↔ s < t := Vector.lt_toList
example : s.toArray ≤ t.toArray ↔ s ≤ t := Vector.le_toArray
example (h : i < n) : (s.replace a b)[i] =
    if (s[i] == a) then if a ∈ s.take i then a else b else s[i] := Vector.getElem_replace h
example : s.find? p = s.toList.find? p := Vector.find?_toList.symm
example : s.findRev? p = s.reverse.find? p := Vector.findRev?_eq_find?_reverse
example (g : ℤ → Option ℤ) : s.findSome? g = s.toList.findSome? g := Vector.findSome?_toList.symm
example (g : ℤ → Option ℤ) : s.findSomeRev? g = s.reverse.findSome? g :=
  Vector.findSomeRev?_eq_findSome?_reverse
example : s.toList.findFinIdx? p = (s.findFinIdx? p).map (Fin.cast (by simp)) :=
  Vector.findFinIdx?_toList
example (j : Fin n) : s.finIdxOf? a = some j ↔ s.get j = a ∧ ∀ k < j, ¬s.get k = a :=
  Vector.finIdxOf?_eq_some_iff

variable (xs : List ℤ)
-- The length sentinel and the first match are exhaustive and unique.
example : xs.findIdx p = i ↔ i ≤ xs.length ∧
    (∀ h : i < xs.length, p xs[i] = true) ∧
    (∀ j, ∀ _ : j < i, ∀ hj : j < xs.length, p xs[j] = false) := by
  by_cases hi : i < xs.length
  · rw [List.findIdx_eq hi]
    simp [hi.le, hi]
    intro _
    exact ⟨fun h j hj _ => h j hj, fun h j hj => h j hj (by omega)⟩
  by_cases he : i = xs.length
  · subst i
    rw [List.findIdx_eq_length]
    constructor
    · exact fun h => ⟨le_rfl, fun hl => (Nat.lt_irrefl _ hl).elim,
        fun j _ hj => h xs[j] (List.getElem_mem hj)⟩
    · rintro ⟨_, _, h⟩ x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      exact h j hj hj
  · have := List.findIdx_le_length (xs := xs) (p := p)
    have h : ¬ i ≤ xs.length := by omega
    simp [h, show xs.findIdx p ≠ i by omega]

-- Both search operations stop at the first successful result.
example : xs.find? p = some a ↔ p a = true ∧
    ∃ j, ∃ h : j < xs.length, xs[j] = a ∧ ∀ k (_ : k < j), (!p xs[k]) = true :=
  List.find?_eq_some_iff_getElem
example (g : ℤ → Option ℤ) : xs.findSome? g = some a ↔
    ∃ l x r, xs = l ++ x :: r ∧ g x = some a ∧ ∀ y ∈ l, g y = none :=
  List.findSome?_eq_some_iff
example (g : ℤ → Option ℤ) : xs.findSome? g = none ↔ ∀ x ∈ xs, g x = none :=
  List.findSome?_eq_none_iff
example (j : Fin xs.length) : xs.findFinIdx? p = some j ↔
    p xs[j] = true ∧ ∀ k : Fin xs.length, k < j → ¬p xs[k] = true :=
  List.findFinIdx?_eq_some_iff
example (x y : Option ℤ) : x.or y = if x.isSome then x else y := by cases x <;> rfl

example (h : i < xs.length) :
    (xs.take (i+1)).foldl f a = f ((xs.take i).foldl f a) xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl
example : xs.foldr f a = xs.reverse.foldl (fun x y => f y x) a := by
  rw [← List.foldr_reverse, List.reverse_reverse]
example (g : ℤ → Option ℤ) :
    (xs.filterMap g).foldl f a = xs.foldl (fun z x => (g x).elim z (f z)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases h : g x <;> simp [h, ih]
example (g : ℤ → Option ℤ) :
    (xs.filterMap g).foldr f a = xs.foldr (fun x z => (g x).elim z (fun y => f y z)) a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : g x <;> simp [h, ih]
example (g h : ℕ → ℤ → ℤ) (hi : i < n) :
    ((s.mapIdx g).mapIdx h)[i] = h i (g i s[i]) := by simp
example (g h : (j : ℕ) → ℤ → j < n → ℤ) (hi : i < n) :
    ((s.mapFinIdx g).mapFinIdx h)[i] = h i (g i s[i] hi) hi := by simp
example {m : ℕ} (j : ℕ) (hj : j < m) : j + n < n + m := by omega
example (j : ℕ) : j + n - n = j := by omega
example : s.foldl f a = s.toList.foldl f a := by
  cases s
  rw [Vector.foldl_mk, ← Array.foldl_toList]
  rfl
example : s.foldr f a = s.toList.foldr f a := by
  cases s
  rw [Vector.foldr_mk, ← Array.foldr_toList]
  rfl

variable {m : ℕ} (u : Vector (Vector ℤ m) n) (g : ℤ → Vector ℤ m)
example : (u.toArray.map Vector.toArray).flatten = u.flatten.toArray := by
  rw [Vector.flatten.eq_1]
example : s.toArray.flatMap (fun x => (g x).toArray) = (s.flatMap g).toArray :=
  Vector.flatMap_toArray
example : (Vector.mk [s].toArray rfl).flatten.toArray = s.toArray := by
  simp [Vector.flatten.eq_1]
example (hi : i < n*m) (hr : i/m < n) (hc : i%m < m) :
    u.flatten[i] = u[i/m][i%m] := Vector.getElem_flatten hi
example (hi : i < n*m) (hr : i/m < n) (hc : i%m < m) :
    (s.flatMap g)[i] = (g s[i/m])[i%m] := Vector.getElem_flatMap hi
example (hi : i < n*m) : 0 < m ∧ i/m < n ∧ i%m < m := by
  have hm := Nat.pos_of_lt_mul_left hi
  exact ⟨hm, (Nat.div_lt_iff_lt_mul hm).mpr hi, Nat.mod_lt _ hm⟩
example : (if m = 0 then 0 else i/m) = i/m ∧ (if m = 0 then i else i%m) = i%m := by
  by_cases hm : m = 0 <;> simp [hm]
example (lookup : ℤ → Option (Vector ℤ m)) (hi : i < m) :
    ((lookup a).getD (Vector.replicate m a))[i] =
      match lookup a with | some v => v[i] | none => a := by
  cases h : lookup a <;> simp

variable (P : ℤ → Prop) (h : ∀ a ∈ s, P a) (ys : Vector {x // P x} n)
example (hi : i < n) : s.attach[i].val = s[i] := by rw [Vector.getElem_attach]
example (hi : i < n) : (s.attachWith P h)[i].val = s[i] := by rw [Vector.getElem_attachWith]
example (hi : i < n) : ys.unattach[i] = ys[i].val := Vector.getElem_unattach i hi
example (hi : i < n) : P ys.unattach[i] := by
  rw [Vector.getElem_unattach]
  exact ys[i].property
example (hi : i < n) (f : ℤ → ℤ) :
    (s.pmap (fun x (_ : P x) => f x) h)[i] = f s[i] := Vector.getElem_pmap _ h hi
example (v w : {x // P x}) : v = w ↔ v.val = w.val := Subtype.ext_iff
example (hi : i < n) : (s.zip t)[i] = (s[i], t[i]) := Vector.getElem_zip
example (hi : i < n) (k : ℕ) : (s.zipIdx k)[i] = (s[i], k+i) := Vector.getElem_zipIdx
example (ps : Vector (ℤ × ℤ) n) : ps.unzip.1.zip ps.unzip.2 = ps := Vector.zip_unzip _
example : (s.zip t).unzip = (s, t) := Vector.unzip_zip
example : (a,b) ∈ s.zip t ↔ ∃ j, ∃ h : j < n, s[j] = a ∧ t[j] = b := by
  simp only [Vector.mem_iff_getElem, Vector.getElem_zip, Prod.mk.injEq]

example (hi : i < n) : (s + t)[i] = s[i] + t[i] := Vector.getElem_add _ _ _ _
example (hi : i < n) : (@HMul.hMul _ _ _ (@instHMul _ Vector.instMul) s t)[i] =
    s[i] * t[i] := Vector.getElem_mul _ _ _ _
example (hi : i < n) : (-s)[i] = 0 - s[i] := by simp
example (hi : i < n) : (0 : Vector ℤ n)[i] = 0 := Vector.getElem_zero _ _
example (hi : i < n) : (a * s)[i] = a * s[i] := Vector.getElem_hmul _ _ _ _
example (hi : i < n) : (a • s)[i] = a * s[i] := by rw [Vector.getElem_smul, smul_eq_mul]
example : s.sum = s.toList.sum := by
  cases s
  rw [Vector.sum_mk, ← Array.sum_eq_sum_toList]
  rfl
example (hi : i < xs.length) :
    (xs.take (i+1)).sum = (xs.take i).sum + xs[i] := List.sum_take_succ _ _ _
example (r : ℤ → ℤ → Bool) : s.isEqv t r = true ↔ ∀ j (_ : j < n), r s[j] t[j] = true :=
  Vector.isEqv_iff_rel
example : s.findSome? (Option.guard p) = s.find? p := Vector.findSome?_guard
example : s.all p = decide (∀ j (_ : j < n), p s[j] = true) := Vector.all_eq
example : s.any p = decide (∃ j, ∃ h : j < n, p s[j] = true) := Vector.any_eq
example (a b : ℕ) : s.foldl (fun x _ => x + a) b = b + a*n := Vector.foldl_add_const
example (a b : ℕ) : s.foldr (fun _ x => x + a) b = b + a*n := Vector.foldr_add_const

section Comparison
variable {α : Type} [BEq α] (v : Vector α n) (w : Array α) (x y : α)

-- A BEq instance may be asymmetric, even on a two-element domain.
example : v.contains x = v.any (fun z => x == z) := Vector.contains_eq_any_beq
example : w.contains x = w.any (fun z => x == z) := Array.contains_eq_any_beq
example : v.count x = v.countP (fun z => z == x) := Vector.count_eq_countP
example : w.count x = w.countP (fun z => z == x) := Array.count_eq_countP
example (l : List α) : l.count x = l.countP (fun z => z == x) := List.count_eq_countP
example : v.finIdxOf? x = v.findFinIdx? (fun z => z == x) := rfl
example : w.finIdxOf? x = w.findFinIdx? (fun z => z == x) := rfl
example (j : Fin w.size) : w.finIdxOf? x = some j ↔
    (w[j] == x) = true ∧ ∀ k : Fin w.size, k < j → ¬(w[k] == x) = true :=
  Array.findFinIdx?_eq_some_iff (xs := w) (i := j) (p := fun z => z == x)
example : w.replace x y = match w.finIdxOf? x with
  | none => w
  | some j => w.set j y := rfl
example : (v.replace x y).toArray = v.toArray.replace x y := Vector.replace_toArray.symm
example (l : List α) (z : α) : (z :: l).replace x y =
    match x == z with | true => y :: l | false => z :: l.replace x y := List.replace_cons
example (rows : Vector (Vector α n) m) :
    rows.flatten.count x = (rows.map (Vector.count x)).sum := Vector.count_flatten
example (rows : Vector (Vector α n) m) (q : α → Bool) :
    rows.flatten.countP q = (rows.map (Vector.countP q)).sum := Vector.countP_flatten
example :
    letI : BEq Bool := ⟨fun u v => u && !v⟩
    (#v[false].contains true, #v[false].count true) = (true, 0) := by decide
end Comparison
end CPPLVectorHigher
