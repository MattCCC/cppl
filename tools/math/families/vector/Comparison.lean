import Mathlib
set_option autoImplicit false
namespace CPPLVectorComparison

variable {α β : Type} {n m : ℕ} (s t : Vector α n) (x y : α) (i : ℕ)
section
variable [BEq α] (lt : α → α → Bool)
example : (s == t) = decide (∀ j (_ : j < n), s[j] == t[j]) :=
  Vector.beq_eq_decide s t
example : (s.toList == t.toList) = (s == t) := Vector.toList_beq_toList
example : (s.toArray == t.toArray) = (s == t) := Vector.toArray_beq_toArray
example : s.toList.contains x = s.contains x := Vector.contains_toList
example : List.finIdxOf? x s.toList = (s.finIdxOf? x).map (Fin.cast (by simp)) :=
  Vector.finIdxOf?_toList
example : (x != y) = !(x == y) := rfl
example : s.lex t lt = true ↔ ∃ j, ∃ h : j < n,
    (∀ k (_ : k < j), s[k] == t[k]) ∧ lt s[j] t[j] := Vector.lex_eq_true_iff_exists lt
example : s.toList.lex t.toList lt = s.lex t lt := Vector.lex_toList
example : s.toArray.lex t.toArray lt = s.lex t lt := Vector.lex_toArray
example [PartialEquivBEq α] (h : x == y) : y == x := PartialEquivBEq.symm h
example [PartialEquivBEq α] (z : α) (h : x == y) (h' : y == z) : x == z :=
  PartialEquivBEq.trans h h'
example (hs : ∀ a b : α, a == b → b == a)
    (ht : ∀ a b c : α, a == b → b == c → a == c) : PartialEquivBEq α where
  symm := hs _ _
  trans := ht _ _ _
example (p : α → Prop) (u v : Subtype p) : (u == v) = (u.val == v.val) := rfl
end

example (r : ℤ → ℤ → Bool) (a : ℤ) : (decide (a = a) || r a a) = true := by simp
example (h : i < n) : (Vector.finRange n)[i].val = i := by simp
example (k : Fin n) : k.rev.val = n - 1 - k.val := by simp [Fin.rev]; omega
example (k : Fin n) : k.castSucc.val = k.val ∧ k.succ.val = k.val + 1 := ⟨rfl, rfl⟩
example : (Fin.last n).val = n := rfl
example : (0 : Fin (n + 1)).val = 0 := rfl
example : s[i]?.getD x = if h : i < n then s[i] else x := Vector.getD_getElem?
example (a : Array α) (h : a.size = n) : (Vector.mk a h).getD i x = a.getD i x :=
  Vector.getD_mk a h i x
example (o : Option α) (h : o.isSome) : o.get h = o.getD x := by cases o <;> simp_all
example (p : α → Bool) : Option.guard p x = (if p x then some x else none) := by
  simp [Option.guard]
example (p : α → Prop) (f : ∀ a, p a → β) (h : ∀ a ∈ s, p a) :
    (s.pmap f h)[i]? = s[i]?.pmap f (by simp_all [Vector.getElem?_eq_some_iff]) :=
  Vector.getElem?_pmap h i
example (p : α → Prop) (u : Subtype p) (f : ∀ a, p a → β) :
    (match u with | ⟨a, h⟩ => f a h) = f u.val u.property := rfl
example (f g : Vector α n → β) : f = g ↔ ∀ a, f a = g a := funext_iff
example (v w : Vector (Vector α n) m) : v = w ↔
    ∀ j (h : j < m), ∀ k (_ : k < n), v[j][k] = w[j][k] := by
  simp only [Vector.ext_iff]

-- Eliminate only the concrete Id wrappers. Nothing here identifies an
-- arbitrary monadic computation with its pure result.
example (f : β → α → Id β) (b : β) :
    (s.foldlM f b).run = s.foldl (fun u v => (f u v).run) b := Vector.idRun_foldlM
example (f : α → β → Id β) (b : β) :
    (s.foldrM f b).run = s.foldr (fun u v => (f u v).run) b := Vector.idRun_foldrM
example (f : Fin n → Id α) : (Vector.ofFnM f).run = Vector.ofFn (fun j => (f j).run) :=
  Vector.idRun_ofFnM
example : (pure x : Id α).run = x := rfl

end CPPLVectorComparison
