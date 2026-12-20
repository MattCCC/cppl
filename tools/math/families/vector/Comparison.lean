import Mathlib
set_option autoImplicit false
namespace CPPLVectorComparison

variable {α β : Type} {n m : ℕ} (s t : Vector α n) (x y : α) (i : ℕ)
section Ordering
private def code : Ordering → ℕ
  | .eq => 0
  | .lt => 1
  | .gt => 2
example (a : Ordering) : code a < 3 := by cases a <;> decide
example (a b : Ordering) : code a = code b ↔ a = b := by cases a <;> cases b <;> decide

variable (cmp : α → α → Ordering)
example : Std.ReflCmp cmp ↔ ∀ a, cmp a a = .eq :=
  ⟨fun _ _ => Std.ReflCmp.compare_self, fun h => ⟨h _⟩⟩
example [Ord α] : Std.ReflOrd α ↔ ∀ a : α, compare a a = .eq :=
  ⟨fun _ _ => Std.ReflCmp.compare_self, fun h => ⟨h _⟩⟩
example (table : α → Option (α → Option Ordering)) :
    code (((table x).bind (· y)).getD .eq) =
      match table x with
      | none => 0
      | some row => ((row y).map code).getD 0 := by
  cases hx : table x with
  | none => rfl
  | some row => cases hy : row y <;> simp [hy, code]
private theorem compareFirst (a b : List α) (h : a.length = b.length)
    (k : ℕ) (bound : k ≤ a.length)
    (before : ∀ j, ∀ hj : j < k, cmp (a[j]'(by omega)) (b[j]'(by omega)) = .eq)
    (hit : ∀ hk : k < a.length, cmp a[k] (b[k]'(by omega)) ≠ .eq) :
    List.compareLex cmp a b =
      if hk : k < a.length then cmp a[k] (b[k]'(by omega)) else .eq := by
  induction a generalizing b k with
  | nil =>
    cases b with
    | nil => rw [List.compareLex_nil_nil, dif_neg (by simp)]
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.compareLex.eq_4]
      cases k with
      | zero =>
        have hn : cmp x y ≠ .eq := hit (by simp)
        cases he : cmp x y <;> simp_all
      | succ k =>
        have hxy : cmp x y = .eq := before 0 (Nat.zero_lt_succ k)
        rw [hxy]
        simp only [List.length_cons, Nat.succ.injEq] at h bound
        have rest := ih b h k (by omega)
          (fun j hj => before (j+1) (Nat.succ_lt_succ hj))
          (fun hk => hit (Nat.succ_lt_succ hk))
        simpa using rest

example : Vector.compareLex cmp s t = List.compareLex cmp s.toList t.toList :=
  Vector.compareLex_eq_compareLex_toList
example : Vector.compareLex cmp s t = Array.compareLex cmp s.toArray t.toArray :=
  Vector.compareLex_eq_compareLex_toArray
example [Ord α] : compare s t = List.compareLex compare s.toList t.toList := by
  rw [Vector.compare_eq_compare_toList, List.compare_eq_compareLex]
example [Ord α] : compare s t = compare s.toArray t.toArray :=
  Vector.compare_eq_compare_toArray
example [Std.ReflCmp cmp] : Vector.compareLex cmp s s = .eq := Std.ReflCmp.compare_self
example [Ord α] [Std.ReflOrd α] : compare s s = .eq := Std.ReflCmp.compare_self
end Ordering
example (p : α → Prop) [DecidablePred p] :
    decide (∀ a ∈ s, p a) = s.all (fun a => decide (p a)) := Vector.decide_forall_mem
example (p : α → Prop) [DecidablePred p] :
    decide (∃ a ∈ s, p a) = s.any (fun a => decide (p a)) := Vector.decide_exists_mem

private theorem prefixFrom [BEq α] (a b : Array α) (h : a.size ≤ b.size) (k : ℕ) :
    a.isPrefixOfAux b h k = true ↔
      ∀ j, k ≤ j → ∀ hj : j < a.size, (a[j] == b[j]'(lt_of_lt_of_le hj h)) = true := by
  rw [Array.isPrefixOfAux.eq_1]
  split
  · rename_i hk
    dsimp
    split
    · rename_i he
      rw [prefixFrom a b h (k+1)]
      constructor
      · intro rest j lo hj
        by_cases e : k = j
        · subst j
          exact he
        · exact rest j (by omega) hj
      · exact fun all j lo => all j (by omega)
    · rename_i he
      exact iff_of_false (by decide) (fun all => he (all k le_rfl hk))
  · exact iff_of_true rfl (fun j lo hj => by omega)
termination_by a.size - k

example [BEq α] (u : Vector α m) :
    s.isPrefixOf u = true ↔ ∃ h : n ≤ m, ∀ j, ∀ hj : j < n,
      (s[j] == u[j]'(lt_of_lt_of_le hj h)) = true := by
  rw [Vector.isPrefixOf.eq_1, Array.isPrefixOf.eq_1]
  split
  · rename_i h
    rw [prefixFrom]
    have h' : n ≤ m := by simpa using h
    constructor
    · exact fun all => ⟨h', fun j hj => all j (Nat.zero_le j) (by simpa)⟩
    · rintro ⟨_, all⟩ j _ hj
      exact all j (by simpa using hj)
  · rename_i h
    simp at h
    exact iff_of_false (by decide) (by rintro ⟨hle, _⟩; omega)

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
