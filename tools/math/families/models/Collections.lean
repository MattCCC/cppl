import Mathlib

/- SCHEMA-010,011,023,042,044,050..056. Source characterisations only.
   No theorem or assumption is imported into the target checker. -/
set_option autoImplicit false
namespace CPPLCollections
universe u
variable {A : Type u}

section Vectors
variable {n m : Nat} (v : Vector A n)

theorem length : v.toList.length = n ∧ v.toArray.size = n :=
  ⟨Vector.length_toList, v.size_toArray⟩

theorem sized (s : List A) (h : s.length = n) : ∃ w : Vector A n, w.toList = s := by
  refine ⟨⟨s.toArray, by simp [h]⟩, ?_⟩
  simp

theorem get (i : Fin n) : v.get i = v.toList[i.val]'(by simp) := by
  rw [Vector.get_eq_getElem, Vector.getElem_toList]

theorem index (i : Nat) (h : i < n) :
    v[i] = v.toList[i]'(by simpa using h) := (Vector.getElem_toList _).symm

theorem bound (i : Nat) : i < v.toList.length ↔ i < n := by simp
theorem finBound (i : Fin n) : i.val < v.toList.length := by simp

theorem finiteRead (i : Fin n) : v.get i = v[i.val]'(Fin.val_lt_of_le i (Nat.le_refl n)) :=
  Vector.get_eq_getElem v i

theorem mappedGet {B : Type*} (f : A → B) (i : Fin n) : (v.map f).get i = f (v.get i) :=
  Vector.get_map v f i

theorem mappedIndex {B : Type*} (f : A → B) (i : Nat) (h : i < n) :
    (v.map f)[i] = f (v[i]'h) := Vector.getElem_map f h

theorem cast (h : n = m) : (Vector.cast h v).toList = v.toList := by
  subst m
  rfl

theorem vectorEq (w : Vector A n) : v = w ↔ v.toList = w.toList := Vector.toList_inj.symm
theorem arrayEq (w : Vector A n) : v = w ↔ v.toArray = w.toArray := by
  cases v
  cases w
  simp

theorem positionMember (x : A) :
    x ∈ v ↔ ∃ i : Nat, i < v.toList.length ∧
      (if h : i < v.toList.length then v.toList[i] else x) = x := by
  rw [← Vector.mem_toList_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, by rw [dif_pos hi, hx]⟩
  · rintro ⟨i, hi, hx⟩
    rw [dif_pos hi] at hx
    exact ⟨i, hi, hx⟩

theorem arrayMember (x : A) : x ∈ v.toArray ↔ x ∈ v := Vector.mem_toArray_iff x v
theorem listMember (x : A) : x ∈ v.toList ↔ x ∈ v := Vector.mem_toList_iff

def guardedTest (p : A → Bool) (i : Nat) : Bool :=
  if h : i < v.toList.length then p (v.toList[i]'h) else false

theorem anyPosition (p : A → Bool) :
    v.any p = true ↔ ∃ i, i < v.toList.length ∧ guardedTest v p i = true := by
  rw [Vector.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    have h' := (bound v i).mpr hi
    refine ⟨i, h', ?_⟩
    simpa only [guardedTest, dif_pos h', ← index v i hi] using h
  · rintro ⟨i, hi, h⟩
    have h' := (bound v i).mp hi
    refine ⟨i, h', ?_⟩
    simpa only [guardedTest, dif_pos hi, ← index v i h'] using h

theorem allPositions (p : A → Bool) :
    v.all p = true ↔ ∀ i, i < v.toList.length → guardedTest v p i = true := by
  rw [Vector.all_eq_true]
  constructor
  · intro h i hi
    have h' := (bound v i).mp hi
    simpa only [guardedTest, dif_pos hi, ← index v i h'] using h i h'
  · intro h i hi
    have h' := (bound v i).mpr hi
    simpa only [guardedTest, dif_pos h', ← index v i hi] using h i h'

theorem containsPosition [BEq A] (x : A) :
    v.contains x = true ↔ ∃ i, i < v.toList.length ∧ guardedTest v (fun y => x == y) i = true := by
  rw [← anyPosition, Vector.any_eq_true', Vector.contains_iff_exists_mem_beq]

theorem testFalse (b : Bool) : b = false ↔ ¬ b = true := Bool.eq_false_iff

theorem beqFields (f : A → A → Bool) : (BEq.mk f).beq = f := rfl
theorem beqSource (d : BEq A) : BEq.mk d.beq = d := rfl

theorem beqReflexive [BEq A] : ReflBEq A ↔ ∀ a : A, (a == a) = true :=
  ⟨fun h _ => h.rfl, fun h => ⟨fun {a} => h a⟩⟩

theorem beqLawful [BEq A] :
    LawfulBEq A ↔ ∀ a b : A, ((a == b) = true ↔ a = b) := by
  constructor
  · intro h a b
    exact beq_iff_eq
  · intro h
    letI : ReflBEq A := ⟨fun {a} => (h a a).mpr rfl⟩
    exact ⟨fun {a b} => (h a b).mp⟩

theorem mappedMember {B : Type*} (f : A → B) (y : B) :
    y ∈ v.map f ↔ ∃ i : Nat, i < v.toList.length ∧
      (if h : i < v.toList.length then f v.toList[i] else y) = y := by
  rw [Vector.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, he⟩ := (positionMember v x).mp hx
    rw [dif_pos hi] at he
    exact ⟨i, hi, by rw [dif_pos hi, he]⟩
  · rintro ⟨i, hi, he⟩
    rw [dif_pos hi] at he
    exact ⟨v.toList[i], Vector.mem_toList_iff.mp (List.getElem_mem hi), he⟩
end Vectors

section Bags
variable [DecidableEq A] (s t : Multiset A) (a b : A) (n : Nat)

-- A finite map has a finite domain. Reading a missing key does not
-- evaluate the lookup. Present zeroes are observationally absent.
theorem encode (x : A) :
    (if x ∈ s.toFinset then s.count x else 0) = s.count x := by
  by_cases h : x ∈ s <;> simp [h]

theorem decode (keys : Finset A) (values : A → Nat) :
    ∃ bag : Multiset A, ∀ x, bag.count x = if x ∈ keys then values x else 0 := by
  induction keys using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k keys hk ih =>
    obtain ⟨bag, hb⟩ := ih
    refine ⟨Multiset.replicate (values k) k + bag, ?_⟩
    intro x
    rw [Multiset.count_add, Multiset.count_replicate, hb]
    by_cases h : k = x
    · subst x
      simp [hk]
    · simp [h, Ne.symm h]

theorem independent (xs ys : List A) (h : xs.Perm ys) (x : A) :
    (xs : Multiset A).count x = (ys : Multiset A).count x := by
  simp only [Multiset.coe_count, h.count_eq]

theorem equal : s = t ↔ ∀ x, s.count x = t.count x := Multiset.ext
theorem included : s ≤ t ↔ ∀ x, s.count x ≤ t.count x := Multiset.le_iff_count
omit [DecidableEq A] in
theorem strict : s < t ↔ s ≤ t ∧ ¬ t ≤ s := lt_iff_le_not_ge
theorem member : a ∈ s ↔ 0 < s.count a := Multiset.count_pos.symm
theorem subset : s ⊆ t ↔ ∀ x, 0 < s.count x → 0 < t.count x := by
  simp only [Multiset.subset_iff, Multiset.count_pos]
theorem disjoint : Disjoint s t ↔ ∀ x, 0 < s.count x → ¬ 0 < t.count x := by
  simp only [Multiset.disjoint_left, Multiset.count_pos]
theorem distinct : s.Nodup ↔ ∀ x, s.count x ≤ 1 := Multiset.nodup_iff_count_le_one
theorem zero : (0 : Multiset A).count a = 0 := by simp
theorem empty : (∅ : Multiset A).count a = 0 := by simp
theorem erase : (s.erase b).count a = s.count a - (if a = b then 1 else 0) := by
  by_cases h : a = b
  · subst b
    simp [Multiset.count_erase_self]
  · simp [h, Multiset.count_erase_of_ne h]
theorem single : ({b} : Multiset A).count a = if a = b then 1 else 0 :=
  Multiset.count_singleton _ _
theorem cons : (b ::ₘ s).count a = s.count a + if a = b then 1 else 0 :=
  Multiset.count_cons _ _ _
theorem replicate : (Multiset.replicate n b).count a = if b = a then n else 0 :=
  Multiset.count_replicate _ _ _
theorem add : (s + t).count a = s.count a + t.count a := Multiset.count_add _ _ _
theorem sub : (s - t).count a = s.count a - t.count a := Multiset.count_sub _ _ _
theorem union : (s ∪ t).count a = max (s.count a) (t.count a) := Multiset.count_union _ _ _
theorem inter : (s ∩ t).count a = min (s.count a) (t.count a) := Multiset.count_inter _ _ _
theorem dedup : s.dedup.count a = if 0 < s.count a then 1 else 0 := by
  simp only [Multiset.count_dedup, Multiset.count_pos]
theorem scale : (n • s).count a = n * s.count a := Multiset.count_nsmul _ _ _

-- Generalize the concrete bridges in ../multiset/Bridges.lean. These
-- operations are asymmetric even though their support can be symmetric.
theorem insertDistinct : (s.ndinsert b).count a = if a = b ∧ s.count a = 0 then 1 else s.count a := by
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
theorem intersectDistinct : (s.ndinter t).count a = if a ∈ t then s.count a else 0 := by
  rw [Multiset.ndinter.eq_1, Multiset.count_filter]
theorem unionDistinct : (s.ndunion t).count a = if a ∈ t then t.count a else if a ∈ s then 1 else 0 := by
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

theorem imageMember {B : Type*} (f : A → B) (y : B) :
    y ∈ s.map f ↔ ∃ x, 0 < s.count x ∧ f x = y := by
  simp only [Multiset.mem_map, Multiset.count_pos]
theorem filterCount (p : A → Prop) [DecidablePred p] :
    (s.filter p).count a = if decide (p a) = true then s.count a else 0 := by
  simp [Multiset.count_filter]
end Bags

section Thresholds
-- SCHEMA-028. The comparison-only interpretation does not require
-- deciding equality on A, even to observe a single occurrence.
variable (x y : A) (m n k : Nat)

theorem reaches (hk : 0 < k) :
    Multiset.replicate k x ≤ Multiset.replicate n y ↔ x = y ∧ k ≤ n := by
  constructor
  · intro h
    have hx : x ∈ Multiset.replicate k x := Multiset.mem_replicate.mpr ⟨hk.ne', rfl⟩
    have e := Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hx)
    exact ⟨e, by simpa only [Multiset.card_replicate] using Multiset.card_le_card h⟩
  · rintro ⟨rfl, h⟩
    exact Multiset.replicate_mono _ h

theorem reachesOne (s : Multiset A) : Multiset.replicate 1 x ≤ s ↔ x ∈ s := by
  rw [Multiset.replicate_one, Multiset.singleton_le]

theorem reachesZero : Multiset.replicate k x ≤ (0 : Multiset A) ↔ k = 0 := by
  simpa only [Multiset.replicate_zero, Nat.le_zero] using
    (Multiset.replicate_le_replicate x (k := k) (n := 0))

theorem thresholdOrder :
    Multiset.replicate m x ≤ Multiset.replicate n y ↔
      ∀ a : A, ∀ j : Nat, 0 < j → (a = x ∧ j ≤ m) → (a = y ∧ j ≤ n) := by
  constructor
  · intro h a j hj ha
    exact (reaches a y n j hj).mp (((reaches a x m j hj).mpr ha).trans h)
  · intro h
    cases Nat.eq_zero_or_pos m with
    | inl hm =>
      rw [hm, Multiset.replicate_zero]
      exact Multiset.zero_le _
    | inr hm => exact (reaches x y n m hm).mpr (h x m hm ⟨rfl, le_rfl⟩)

theorem thresholdEquality :
    Multiset.replicate m x = Multiset.replicate n y ↔
      ∀ a : A, ∀ j : Nat, 0 < j → ((a = x ∧ j ≤ m) ↔ (a = y ∧ j ≤ n)) := by
  rw [le_antisymm_iff, thresholdOrder, thresholdOrder]
  exact ⟨fun h a j hj => ⟨h.1 a j hj, h.2 a j hj⟩,
    fun h => ⟨fun a j hj => (h a j hj).mp, fun a j hj => (h a j hj).mpr⟩⟩

theorem thresholdDecision [DecidableEq A] (hk : 0 < k) :
    k ≤ (Multiset.replicate n y).count x ↔ x = y ∧ k ≤ n := by
  rw [Multiset.count_replicate]
  by_cases e : y = x
  · simp [e]
  · simp [e, Ne.symm e, hk.ne']
end Thresholds

section Decisions
variable (p : A → Prop)

def bits (d : DecidablePred p) (x : A) : Bool := @decide (p x) (d x)
theorem bitsValid (d : DecidablePred p) (x : A) : bits p d x = true ↔ p x := by
  letI : DecidablePred p := d
  exact decide_eq_true_iff

def decisions (b : A → Bool) (h : ∀ x, b x = true ↔ p x) : DecidablePred p :=
  fun x => if e : b x = true then isTrue ((h x).mp e) else isFalse (fun g => e ((h x).mpr g))

theorem bitsBack (b : A → Bool) (h : ∀ x, b x = true ↔ p x) :
    bits p (decisions p b h) = b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  exact (bitsValid p _ x).trans (h x).symm

theorem decisionsBack (d : DecidablePred p) : decisions p (bits p d) (bitsValid p d) = d := by
  funext x
  exact Subsingleton.elim _ _

-- A binary decision retains the two arguments in source order. In
-- particular we never construct a decision for an arbitrary type.
def eqBits (d : DecidableEq A) (x y : A) : Bool := @decide (x = y) (d x y)

theorem eqBitsValid (d : DecidableEq A) (x y : A) : eqBits d x y = true ↔ x = y :=
  bitsValid (fun z => x = z) (d x) y

def eqDecisions (b : A → A → Bool) (h : ∀ x y, b x y = true ↔ x = y) : DecidableEq A :=
  fun x => decisions (fun y => x = y) (b x) (h x)

theorem eqBitsBack (b : A → A → Bool) (h : ∀ x y, b x y = true ↔ x = y) :
    eqBits (eqDecisions b h) = b := by
  funext x
  exact bitsBack (fun y => x = y) (b x) (h x)

theorem eqDecisionsBack (d : DecidableEq A) : eqDecisions (eqBits d) (eqBitsValid d) = d := by
  funext x
  exact decisionsBack (fun y => x = y) (d x)

theorem decisionChoice (q : Prop) (d : Decidable q) (yes no : A) :
    @ite A q d yes no = if @decide q d = true then yes else no := by
  cases d <;> simp_all

theorem decisionValid (q : Prop) (d : Decidable q) : @decide q d = true ↔ q :=
  @decide_eq_true_iff q d

def recover (q : Prop) (b : Bool) (h : b = true ↔ q) : Decidable q :=
  if e : b = true then isTrue (h.mp e) else isFalse (fun g => e (h.mpr g))

theorem decisionBitBack (q : Prop) (b : Bool) (h : b = true ↔ q) :
    @decide q (recover q b h) = b :=
  Bool.eq_iff_iff.mpr ((decisionValid q _).trans h.symm)

theorem decisionSourceBack (q : Prop) (d : Decidable q) :
    recover q (@decide q d) (decisionValid q d) = d := Subsingleton.elim _ _
end Decisions

section Dictionaries
-- Preserve all data fields, including the user-provided power operation.
structure Fields (T : Type u) where
  mul : T → T → T
  one : T
  npow : Nat → T → T

structure Valid (d : Fields A) : Prop where
  assoc : ∀ a b c, d.mul (d.mul a b) c = d.mul a (d.mul b c)
  left : ∀ a, d.mul d.one a = a
  right : ∀ a, d.mul a d.one = a
  zero : ∀ a, d.npow 0 a = d.one
  succ : ∀ n a, d.npow (n+1) a = d.mul (d.npow n a) a
  comm : ∀ a b, d.mul a b = d.mul b a

def fields (m : CommMonoid A) : Fields A := ⟨m.mul, m.one, m.npow⟩
theorem valid (m : CommMonoid A) : Valid (fields m) :=
  ⟨m.mul_assoc, m.one_mul, m.mul_one, m.npow_zero, m.npow_succ, m.mul_comm⟩

def rebuild (d : Fields A) (h : Valid d) : CommMonoid A where
  mul := d.mul
  one := d.one
  npow := d.npow
  mul_assoc := h.assoc
  one_mul := h.left
  mul_one := h.right
  npow_zero := h.zero
  npow_succ := h.succ
  mul_comm := h.comm

theorem fieldsBack (d : Fields A) (h : Valid d) : fields (rebuild d h) = d := rfl
theorem sourceBack (m : CommMonoid A) : rebuild (fields m) (valid m) = m := rfl
theorem unit [m : CommMonoid A] : (1 : A) = (fields m).one := rfl
theorem mul [m : CommMonoid A] (a b : A) : a * b = (fields m).mul a b := rfl
theorem pow [m : CommMonoid A] (a : A) (n : Nat) : a ^ n = (fields m).npow n a := rfl

-- Natural scalar multiplication takes its scalar first in both languages.
-- Reconstruct the original additive class with its own nsmul field.
structure AddFields (T : Type u) where
  add : T → T → T
  zero : T
  nsmul : Nat → T → T

structure AddValid (d : AddFields A) : Prop where
  assoc : ∀ a b c, d.add (d.add a b) c = d.add a (d.add b c)
  left : ∀ a, d.add d.zero a = a
  right : ∀ a, d.add a d.zero = a
  zero : ∀ a, d.nsmul 0 a = d.zero
  succ : ∀ n a, d.nsmul (n+1) a = d.add (d.nsmul n a) a
  comm : ∀ a b, d.add a b = d.add b a

def addFields (m : AddCommMonoid A) : AddFields A := ⟨m.add, m.zero, m.nsmul⟩
theorem addValid (m : AddCommMonoid A) : AddValid (addFields m) :=
  ⟨m.add_assoc, m.zero_add, m.add_zero, m.nsmul_zero, m.nsmul_succ, m.add_comm⟩

def rebuildAdd (d : AddFields A) (h : AddValid d) : AddCommMonoid A where
  add := d.add
  zero := d.zero
  nsmul := d.nsmul
  add_assoc := h.assoc
  zero_add := h.left
  add_zero := h.right
  nsmul_zero := h.zero
  nsmul_succ := h.succ
  add_comm := h.comm

theorem addFieldsBack (d : AddFields A) (h : AddValid d) : addFields (rebuildAdd d h) = d := rfl
theorem addSourceBack (m : AddCommMonoid A) : rebuildAdd (addFields m) (addValid m) = m := rfl
theorem addUnit [m : AddCommMonoid A] : (0 : A) = (addFields m).zero := rfl
theorem addOp [m : AddCommMonoid A] (a b : A) : a + b = (addFields m).add a b := rfl
theorem addScale [m : AddCommMonoid A] (n : Nat) (a : A) : n • a = (addFields m).nsmul n a := rfl
end Dictionaries

theorem strictSet (s t : Set A) :
    s ⊂ t ↔ (∀ x, s x → t x) ∧ ¬ (∀ x, t x → s x) := by
  rw [Set.ssubset_def]
  exact and_congr (by exact ⟨fun h _ h' => h h', fun h _ => h _⟩)
    (not_congr ⟨fun h _ h' => h h', fun h _ => h _⟩)

section PredicateSets
variable {B C : Type*} (s t : Set A) (f g : A → B) (r : Set B)

theorem separated : Disjoint s t ↔ ∀ x, s x → ¬ t x := by
  rw [Set.disjoint_left]
  exact ⟨fun h _ hx => h hx, fun h {_} => h _⟩

theorem atMostOne : s.Subsingleton ↔ ∀ x, s x → ∀ y, s y → x = y := by
  exact ⟨fun h _ hx _ hy => h hx hy, fun h {_} hx {_} hy => h _ hx _ hy⟩

theorem twoDifferent : s.Nontrivial ↔ ∃ x, s x ∧ ∃ y, s y ∧ x ≠ y := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, hx, y, hy, h⟩

theorem onDomain : Set.MapsTo f s r ↔ ∀ x, s x → r (f x) :=
  ⟨fun h _ hx => h hx, fun h {_} => h _⟩

theorem sameOn : Set.EqOn f g s ↔ ∀ x, s x → f x = g x :=
  ⟨fun h _ hx => h hx, fun h {_} => h _⟩

theorem injectiveOn : Set.InjOn f s ↔ ∀ x, s x → ∀ y, s y → f x = f y → x = y :=
  ⟨fun h _ hx _ hy => h hx hy, fun h {_} hx {_} hy => h _ hx _ hy⟩

theorem surjectiveOn : Set.SurjOn f s r ↔ ∀ y, r y → ∃ x, s x ∧ f x = y :=
  ⟨fun h _ hy => h hy, fun h {_} => h _⟩

theorem bijectiveOn : Set.BijOn f s r ↔ Set.MapsTo f s r ∧ Set.InjOn f s ∧ Set.SurjOn f s r :=
  Iff.rfl

theorem identityCall (x : A) : id x = x := rfl
theorem composeCall (k : B → C) (x : A) : (k ∘ f) x = k (f x) := rfl
end PredicateSets

section Functions
variable {B : Type*} (f : A → B) (g : B → A) (s : Set A) (r : Set B)

theorem someValue : Nonempty A ↔ ∃ _ : A, True :=
  ⟨fun ⟨x⟩ => ⟨x, trivial⟩, fun ⟨x, _⟩ => ⟨x⟩⟩
theorem noValue : IsEmpty A ↔ ∀ _ : A, False :=
  ⟨fun h => h.false, fun h => ⟨h⟩⟩
theorem atMostOneValue : Subsingleton A ↔ ∀ x y : A, x = y :=
  ⟨fun h => h.allEq, fun h => ⟨h⟩⟩
theorem twoValues : Nontrivial A ↔ ∃ x y : A, x ≠ y :=
  ⟨fun h => h.exists_pair_ne, fun h => ⟨h⟩⟩
theorem finiteEqual {n : Nat} (x y : Fin n) : x = y ↔ x.val = y.val := Fin.ext_iff
theorem oneToOne : Function.Injective f ↔ ∀ x y, f x = f y → x = y :=
  ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
theorem onto : Function.Surjective f ↔ ∀ y, ∃ x, f x = y := Iff.rfl
theorem bijection : Function.Bijective f ↔ Function.Injective f ∧ Function.Surjective f := Iff.rfl
theorem leftInv : Function.LeftInverse g f ↔ ∀ x, g (f x) = x := Iff.rfl
theorem rightInv : Function.RightInverse g f ↔ ∀ y, f (g y) = y := Iff.rfl
theorem leftOn : Set.LeftInvOn g f s ↔ ∀ x, s x → g (f x) = x :=
  ⟨fun h _ hx => h hx, fun h {_} => h _⟩
theorem rightOn : Set.RightInvOn g f r ↔ ∀ y, r y → f (g y) = y :=
  ⟨fun h _ hy => h hy, fun h {_} => h _⟩
theorem bothOn : Set.InvOn g f s r ↔ Set.LeftInvOn g f s ∧ Set.RightInvOn g f r := Iff.rfl
theorem twice (h : A → A) : Function.Involutive h ↔ ∀ x, h (h x) = x := Iff.rfl
theorem fixed (h : A → A) (x : A) : Function.IsFixedPt h x ↔ h x = x := Iff.rfl
theorem semiconjugate (h : A → A) (k : B → B) :
    Function.Semiconj f h k ↔ ∀ x, f (h x) = k (f x) := Iff.rfl
theorem commute (h k : A → A) : Function.Commute h k ↔ ∀ x, h (k x) = k (h x) := Iff.rfl
end Functions

section Orders
-- Constructors below take exactly the premises emitted for each level
-- of the order hierarchy. No decidability or total order is implicit.
def makePre (le lt : A → A → Prop) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (strict : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a) : Preorder A :=
  @Preorder.mk A ⟨le⟩ ⟨lt⟩ refl trans strict

theorem preBack (d : Preorder A) :
    makePre d.le d.lt d.le_refl d.le_trans d.lt_iff_le_not_ge = d := rfl

theorem preFields (le lt : A → A → Prop) (refl trans strict) :
    (makePre le lt refl trans strict).le = le ∧ (makePre le lt refl trans strict).lt = lt :=
  ⟨rfl, rfl⟩

def makePartial (d : Preorder A) (anti : ∀ a b, d.le a b → d.le b a → a = b) : PartialOrder A :=
  @PartialOrder.mk A d anti

theorem partialBack (d : PartialOrder A) : makePartial d.toPreorder d.le_antisymm = d := rfl

def makeSup (d : PartialOrder A) (join : A → A → A)
    (left : ∀ a b, d.le a (join a b)) (right : ∀ a b, d.le b (join a b))
    (least : ∀ a b c, d.le a c → d.le b c → d.le (join a b) c) : SemilatticeSup A :=
  @SemilatticeSup.mk A d join left right least

def makeInf (d : PartialOrder A) (meet : A → A → A)
    (left : ∀ a b, d.le (meet a b) a) (right : ∀ a b, d.le (meet a b) b)
    (greatest : ∀ a b c, d.le a b → d.le a c → d.le a (meet b c)) : SemilatticeInf A :=
  @SemilatticeInf.mk A d meet left right greatest

def makeLattice (d : SemilatticeSup A) (meet : A → A → A)
    (left : ∀ a b, d.le (meet a b) a) (right : ∀ a b, d.le (meet a b) b)
    (greatest : ∀ a b c, d.le a b → d.le a c → d.le a (meet b c)) : Lattice A :=
  @Lattice.mk A d meet left right greatest

theorem supBack (d : SemilatticeSup A) :
    makeSup d.toPartialOrder d.sup d.le_sup_left d.le_sup_right d.sup_le = d := rfl
theorem infBack (d : SemilatticeInf A) :
    makeInf d.toPartialOrder d.inf d.inf_le_left d.inf_le_right d.le_inf = d := rfl
theorem latticeBack (d : Lattice A) :
    makeLattice d.toSemilatticeSup d.inf d.inf_le_left d.inf_le_right d.le_inf = d := rfl
theorem latticeShared (d : Lattice A) :
    d.toSemilatticeSup.toPartialOrder = d.toSemilatticeInf.toPartialOrder := rfl
def makeDistrib (d : Lattice A)
    (law : ∀ x y z, d.le (d.inf (d.sup x y) (d.sup x z)) (d.sup x (d.inf y z))) :
    DistribLattice A := @DistribLattice.mk A d law
theorem distribBack (d : DistribLattice A) : makeDistrib d.toLattice d.le_sup_inf = d := rfl
theorem joinField (d : SemilatticeSup A) : (@SemilatticeSup.toMax A d).max = d.sup := rfl
theorem meetField (d : SemilatticeInf A) : (@SemilatticeInf.toMin A d).min = d.inf := rfl
theorem reversedLE [d : LE A] (x y : A) : x ≥ y ↔ d.le y x := Iff.rfl
theorem reversedLT [d : LT A] (x y : A) : x > y ↔ d.lt y x := Iff.rfl
theorem primitiveLE (d : LE A) : LE.mk d.le = d := rfl
theorem primitiveLT (d : LT A) : LT.mk d.lt = d := rfl
theorem primitiveMin (d : Min A) : Min.mk d.min = d := rfl
theorem primitiveMax (d : Max A) : Max.mk d.max = d := rfl
end Orders

section Bounds
variable [LE A] (s : Set A) (p : A → Prop) (x : A)
theorem upper : x ∈ upperBounds s ↔ ∀ y, s y → y ≤ x :=
  ⟨fun h _ hy => h hy, fun h {_} => h _⟩
theorem lower : x ∈ lowerBounds s ↔ ∀ y, s y → x ≤ y :=
  ⟨fun h _ hy => h hy, fun h {_} => h _⟩
theorem boundedAbove : BddAbove s ↔ ∃ z, z ∈ upperBounds s := Iff.rfl
theorem boundedBelow : BddBelow s ↔ ∃ z, z ∈ lowerBounds s := Iff.rfl
theorem greatest : IsGreatest s x ↔ s x ∧ x ∈ upperBounds s := Iff.rfl
theorem least : IsLeast s x ↔ s x ∧ x ∈ lowerBounds s := Iff.rfl
theorem lub : IsLUB s x ↔ IsLeast (upperBounds s) x := Iff.rfl
theorem glb : IsGLB s x ↔ IsGreatest (lowerBounds s) x := Iff.rfl
theorem upperClosed : IsUpperSet s ↔ ∀ a b, a ≤ b → s a → s b :=
  ⟨fun h _ _ e ha => h e ha, fun h {_ _} => h _ _⟩
theorem lowerClosed : IsLowerSet s ↔ ∀ a b, b ≤ a → s a → s b :=
  ⟨fun h _ _ e ha => h e ha, fun h {_ _} => h _ _⟩
theorem maximalAt : Maximal p x ↔ p x ∧ ∀ y, p y → x ≤ y → y ≤ x :=
  ⟨fun h => ⟨h.1, fun _ hy => h.2 hy⟩, fun h => ⟨h.1, fun {_} => h.2 _⟩⟩
theorem minimalAt : Minimal p x ↔ p x ∧ ∀ y, p y → y ≤ x → x ≤ y :=
  ⟨fun h => ⟨h.1, fun _ hy => h.2 hy⟩, fun h => ⟨h.1, fun {_} => h.2 _⟩⟩
end Bounds

theorem cover [LT A] (x y : A) : CovBy x y ↔ x < y ∧ ∀ z, x < z → ¬ z < y :=
  ⟨fun h => ⟨h.1, fun _ e => h.2 e⟩, fun h => ⟨h.1, fun {_} => h.2 _⟩⟩

section Intervals
variable [Preorder A] (x y z : A)
theorem weakCover : WCovBy x y ↔ x ≤ y ∧ ∀ z, x < z → ¬ z < y :=
  ⟨fun h => ⟨h.1, fun _ e => h.2 e⟩, fun h => ⟨h.1, fun {_} => h.2 _⟩⟩
theorem cc : z ∈ Set.Icc x y ↔ x ≤ z ∧ z ≤ y := Iff.rfl
theorem co : z ∈ Set.Ico x y ↔ x ≤ z ∧ z < y := Iff.rfl
theorem oc : z ∈ Set.Ioc x y ↔ x < z ∧ z ≤ y := Iff.rfl
theorem oo : z ∈ Set.Ioo x y ↔ x < z ∧ z < y := Iff.rfl
theorem ci : z ∈ Set.Ici x ↔ x ≤ z := Iff.rfl
theorem oi : z ∈ Set.Ioi x ↔ x < z := Iff.rfl
theorem ic : z ∈ Set.Iic y ↔ z ≤ y := Iff.rfl
theorem io : z ∈ Set.Iio y ↔ z < y := Iff.rfl
variable {B : Type*} [Preorder B] (f : A → B) (s : Set A)
theorem monotone : Monotone f ↔ ∀ a b, a ≤ b → f a ≤ f b :=
  ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
theorem antitone : Antitone f ↔ ∀ a b, a ≤ b → f b ≤ f a :=
  ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
theorem strictMono : StrictMono f ↔ ∀ a b, a < b → f a < f b :=
  ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
theorem strictAnti : StrictAnti f ↔ ∀ a b, a < b → f b < f a :=
  ⟨fun h _ _ e => h e, fun h {_ _} => h _ _⟩
theorem monotoneOn : MonotoneOn f s ↔ ∀ a, s a → ∀ b, s b → a ≤ b → f a ≤ f b :=
  ⟨fun h _ ha _ hb => h ha hb, fun h {_} ha {_} => h _ ha _⟩
theorem antitoneOn : AntitoneOn f s ↔ ∀ a, s a → ∀ b, s b → a ≤ b → f b ≤ f a :=
  ⟨fun h _ ha _ hb => h ha hb, fun h {_} ha {_} => h _ ha _⟩
theorem strictMonoOn : StrictMonoOn f s ↔ ∀ a, s a → ∀ b, s b → a < b → f a < f b :=
  ⟨fun h _ ha _ hb => h ha hb, fun h {_} ha {_} => h _ ha _⟩
theorem strictAntiOn : StrictAntiOn f s ↔ ∀ a, s a → ∀ b, s b → a < b → f b < f a :=
  ⟨fun h _ ha _ hb => h ha hb, fun h {_} ha {_} => h _ ha _⟩
end Intervals

section Relations
variable (r : A → A → Prop) (s : Set A) (a b : A)
theorem relationArgs : Function.curry (Function.uncurry r) = r := rfl
theorem relationPair (p : A × A → Prop) : Function.uncurry (Function.curry p) = p := rfl
theorem swapped : Function.swap r a b ↔ r b a := Iff.rfl
theorem onFunction {B : Type*} (q : B → B → Prop) (f : A → B) :
    Function.onFun q f a b ↔ q (f a) (f b) := Iff.rfl
theorem isReflexive : IsRefl A r ↔ ∀ x, r x x := ⟨fun ⟨h⟩ => h, IsRefl.mk⟩
theorem isIrreflexive : IsIrrefl A r ↔ ∀ x, ¬ r x x := ⟨fun ⟨h⟩ => h, IsIrrefl.mk⟩
theorem isSymmetric : IsSymm A r ↔ ∀ x y, r x y → r y x := ⟨fun ⟨h⟩ => h, IsSymm.mk⟩
theorem isAsymmetric : IsAsymm A r ↔ ∀ x y, r x y → ¬ r y x := ⟨fun ⟨h⟩ => h, IsAsymm.mk⟩
theorem isAntisymmetric : IsAntisymm A r ↔ ∀ x y, r x y → r y x → x = y := ⟨fun ⟨h⟩ => h, IsAntisymm.mk⟩
theorem isTransitive : IsTrans A r ↔ ∀ x y z, r x y → r y z → r x z := ⟨fun ⟨h⟩ => h, IsTrans.mk⟩
theorem totalRel : IsTotal A r ↔ ∀ x y, r x y ∨ r y x := ⟨fun ⟨h⟩ => h, IsTotal.mk⟩
theorem trichotomyRel : IsTrichotomous A r ↔ ∀ x y, r x y ∨ x = y ∨ r y x :=
  ⟨fun ⟨h⟩ => h, IsTrichotomous.mk⟩
theorem stdRefl : Std.Refl r ↔ IsRefl A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem stdIrrefl : Std.Irrefl r ↔ IsIrrefl A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem stdSymm : Std.Symm r ↔ IsSymm A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem stdAsymm : Std.Asymm r ↔ IsAsymm A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem stdAntisymm : Std.Antisymm r ↔ IsAntisymm A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem stdTotal : Std.Total r ↔ IsTotal A r := ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩
theorem preRel : IsPreorder A r ↔ IsRefl A r ∧ IsTrans A r :=
  ⟨fun h => ⟨@IsPreorder.toIsRefl A r h, @IsPreorder.toIsTrans A r h⟩,
   fun h => @IsPreorder.mk A r h.1 h.2⟩
theorem partialRel : IsPartialOrder A r ↔ IsPreorder A r ∧ IsAntisymm A r :=
  ⟨fun h => ⟨@IsPartialOrder.toIsPreorder A r h, @IsPartialOrder.toIsAntisymm A r h⟩,
   fun h => @IsPartialOrder.mk A r h.1 h.2⟩
theorem linearRel : IsLinearOrder A r ↔ IsPartialOrder A r ∧ IsTotal A r :=
  ⟨fun h => ⟨@IsLinearOrder.toIsPartialOrder A r h, @IsLinearOrder.toIsTotal A r h⟩,
   fun h => @IsLinearOrder.mk A r h.1 h.2⟩
theorem equivRel : IsEquiv A r ↔ IsPreorder A r ∧ IsSymm A r :=
  ⟨fun h => ⟨@IsEquiv.toIsPreorder A r h, @IsEquiv.toIsSymm A r h⟩,
   fun h => @IsEquiv.mk A r h.1 h.2⟩
theorem strictRel : IsStrictOrder A r ↔ IsIrrefl A r ∧ IsTrans A r :=
  ⟨fun h => ⟨@IsStrictOrder.toIsIrrefl A r h, @IsStrictOrder.toIsTrans A r h⟩,
   fun h => @IsStrictOrder.mk A r h.1 h.2⟩
theorem strictTotalRel : IsStrictTotalOrder A r ↔ IsTrichotomous A r ∧ IsStrictOrder A r :=
  ⟨fun h => ⟨@IsStrictTotalOrder.toIsTrichotomous A r h, @IsStrictTotalOrder.toIsStrictOrder A r h⟩,
   fun h => @IsStrictTotalOrder.mk A r h.1 h.2⟩
theorem mutualRel : AntisymmRel r a b ↔ r a b ∧ r b a := Iff.rfl
theorem comparable : CompRel r a b ↔ r a b ∨ r b a := Iff.rfl
theorem incomparable : IncompRel r a b ↔ ¬ r a b ∧ ¬ r b a := Iff.rfl
theorem relationRefl : Reflexive r ↔ ∀ x, r x x := Iff.rfl
theorem relationIrrefl : Irreflexive r ↔ ∀ x, ¬ r x x := Iff.rfl
theorem relationSymm : Symmetric r ↔ ∀ x y, r x y → r y x :=
  ⟨fun h _ _ hxy => h hxy, fun h {_ _} => h _ _⟩
theorem relationTrans : Transitive r ↔ ∀ x y z, r x y → r y z → r x z :=
  ⟨fun h _ _ _ hxy hyz => h hxy hyz, fun h {_ _ _} => h _ _ _⟩
theorem relationEquiv : Equivalence r ↔ Reflexive r ∧ Symmetric r ∧ Transitive r :=
  ⟨fun h => ⟨h.refl, fun {_ _} => h.symm, fun {_ _ _} => h.trans⟩,
   fun h => ⟨h.1, fun p => h.2.1 p, fun p q => h.2.2 p q⟩⟩
theorem allPairs : Pairwise r ↔ ∀ x y, x ≠ y → r x y :=
  ⟨fun h _ _ hxy => h hxy, fun h {_ _} => h _ _⟩
theorem pairsOn : s.Pairwise r ↔ ∀ x, s x → ∀ y, s y → x ≠ y → r x y :=
  ⟨fun h _ hx _ hy => h hx hy, fun h {_} hx {_} hy => h _ hx _ hy⟩
theorem chainOn : IsChain r s ↔ s.Pairwise (fun x y => r x y ∨ r y x) := Iff.rfl
theorem antichainOn : IsAntichain r s ↔ s.Pairwise (fun x y => ¬ r x y) := Iff.rfl
theorem directedSet : DirectedOn r s ↔ ∀ x, s x → ∀ y, s y → ∃ z, s z ∧ r x z ∧ r y z :=
  ⟨fun h _ hx _ hy => h _ hx _ hy, fun h _ hx _ hy => h _ hx _ hy⟩
theorem connectedOrder [Preorder A] : s.OrdConnected ↔
    ∀ x, s x → ∀ y, s y → ∀ z, x ≤ z → z ≤ y → s z :=
  ⟨fun h _ hx _ hy _ hz hw => h.out hx hy ⟨hz, hw⟩,
   fun h => ⟨fun {_} hx {_} hy _ hz => h _ hx _ hy _ hz.1 hz.2⟩⟩
end Relations

section Finiteness
variable (s : Set A)
theorem listedAt (xs : List A) (x : A) :
    x ∈ xs ↔ ∃ i : Nat, i < xs.length ∧ (if h : i < xs.length then xs[i] else x) = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, by rw [dif_pos hi, hx]⟩
  · rintro ⟨i, hi, hx⟩
    rw [dif_pos hi] at hx
    exact ⟨i, hi, hx⟩
theorem finiteSet : s.Finite ↔ ∃ xs : List A, ∀ x, s x ↔ x ∈ xs := by
  constructor
  · intro h
    refine ⟨h.toFinset.toList, fun x => ?_⟩
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    exact Iff.rfl
  · rintro ⟨xs, h⟩
    exact xs.finite_toSet.subset (fun {x} hx => (h x).mp hx)
theorem infiniteSet : s.Infinite ↔ ¬ s.Finite := Iff.rfl
theorem finiteCarrier : Finite A ↔ ∃ xs : List A, ∀ x, x ∈ xs := by
  rw [← Set.finite_univ_iff, finiteSet]
  exact ⟨fun ⟨xs, h⟩ => ⟨xs, fun x => (h x).mp trivial⟩,
         fun ⟨xs, h⟩ => ⟨xs, fun x => ⟨fun _ => h x, fun _ => trivial⟩⟩⟩
theorem infiniteCarrier : Infinite A ↔ ¬ Finite A := not_finite_iff_infinite.symm
end Finiteness

section Lists
variable (xs ys : List A) (x y : A) (i : Nat) (r : A → A → Prop)
theorem listRead : xs[i]? = some x ↔ i < xs.length ∧ (if h : i < xs.length then xs[i] else x) = x := by
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, by rw [dif_pos h, hx]⟩
  · rintro ⟨h, hx⟩
    rw [dif_pos h] at hx
    exact ⟨h, hx⟩
theorem listEq : xs = ys ↔ ∀ j : Nat, ∀ a : A, xs[j]? = some a ↔ ys[j]? = some a := by
  constructor
  · rintro rfl _ _
    exact Iff.rfl
  · intro h
    apply List.ext_getElem?
    intro j
    specialize h j
    cases hx : xs[j]? with
    | none =>
      cases hy : ys[j]? with
      | none => rfl
      | some a => exact (hx.symm.trans ((h a).mpr hy))
    | some a => exact ((h a).mp hx).symm
theorem listOccurrence : x ∈ xs ↔ ∃ j : Nat, xs[j]? = some x := List.mem_iff_getElem?
theorem listNil : (([] : List A)[i]? = some x) ↔ False := by simp
theorem listCons : (y :: xs)[i]? = some x ↔
    (i = 0 ∧ x = y) ∨ (0 < i ∧ xs[i - 1]? = some x) := by
  cases i <;> simp [eq_comm]
theorem listAppend : (xs ++ ys)[i]? = some x ↔
    xs[i]? = some x ∨ (xs.length ≤ i ∧ ys[i - xs.length]? = some x) := by
  rw [List.getElem?_append]
  split
  · next h => simp [Nat.not_le_of_lt h]
  · next h =>
      have h' := Nat.le_of_not_gt h
      simp [h']
theorem listReverse : xs.reverse[i]? = some x ↔ i < xs.length ∧ xs[xs.length - 1 - i]? = some x := by
  by_cases h : i < xs.length
  · rw [List.getElem?_reverse h, and_iff_right h]
  · simp [h]
theorem listMap {B : Type*} (f : A → B) (b : B) : (xs.map f)[i]? = some b ↔
    ∃ a : A, xs[i]? = some a ∧ f a = b := by
  rw [List.getElem?_map]
  cases xs[i]? <;> simp
theorem listLengths {B : Type*} (f : A → B) :
    ([] : List A).length = 0 ∧ (x :: xs).length = xs.length + 1 ∧
    (xs ++ ys).length = xs.length + ys.length ∧ xs.reverse.length = xs.length ∧
    (xs.map f).length = xs.length := by simp
theorem listSubset : xs ⊆ ys ↔ ∀ a, a ∈ xs → a ∈ ys :=
  ⟨fun h _ ha => h ha, fun h {_} => h _⟩
theorem listDisjoint : xs.Disjoint ys ↔ ∀ a, a ∈ xs → a ∉ ys :=
  ⟨fun h _ ha => h ha, fun h {_} => h _⟩
theorem listPairs : xs.Pairwise r ↔ ∀ j k : Nat, ∀ a b : A,
    j < k → xs[j]? = some a → xs[k]? = some b → r a b := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h j k a b hjk ha hb
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact h j k hj hk hjk
  · exact fun h j k hj hk hjk => h j k _ _ hjk (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hk)
theorem listChain : xs.IsChain r ↔ ∀ j : Nat, ∀ a b : A,
    xs[j]? = some a → xs[j + 1]? = some b → r a b := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h j a b ha hb
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact h j hk
  · intro h j hj
    have hi : j < xs.length := Nat.lt_trans (Nat.lt_succ_self j) hj
    exact h j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
theorem listUnique : xs.Nodup ↔ xs.Pairwise (fun a b => a ≠ b) := List.nodup_iff_pairwise_ne
end Lists

open Lean in
run_cmd do
  let bridges := [``length, ``sized, ``get, ``index, ``bound, ``finBound, ``cast, ``vectorEq, ``encode, ``decode,
    ``arrayEq, ``independent, ``equal, ``included, ``strict, ``member, ``subset, ``disjoint,
    ``distinct, ``zero, ``empty, ``erase, ``single, ``cons,
    ``replicate, ``add, ``sub, ``union, ``inter, ``dedup, ``scale, ``valid, ``fieldsBack,
    ``sourceBack, ``unit, ``mul, ``pow, ``insertDistinct, ``intersectDistinct, ``unionDistinct, ``imageMember,
    ``positionMember, ``arrayMember, ``listMember, ``mappedMember,
    ``addValid, ``addFieldsBack, ``addSourceBack, ``addUnit, ``addOp, ``addScale,
    ``filterCount, ``bitsValid, ``bitsBack, ``decisionsBack, ``finiteRead, ``mappedGet, ``mappedIndex,
    ``eqBitsValid, ``eqBitsBack, ``eqDecisionsBack, ``decisionChoice,
    ``reaches, ``reachesOne, ``reachesZero, ``thresholdOrder, ``thresholdEquality, ``thresholdDecision,
    ``anyPosition, ``allPositions, ``containsPosition, ``testFalse, ``beqFields, ``beqSource, ``beqReflexive, ``beqLawful,
    ``strictSet, ``decisionValid, ``decisionBitBack, ``decisionSourceBack,
    ``separated, ``atMostOne, ``twoDifferent, ``onDomain, ``sameOn, ``injectiveOn, ``surjectiveOn,
    ``bijectiveOn, ``identityCall, ``composeCall,
    ``someValue, ``noValue, ``atMostOneValue, ``twoValues, ``finiteEqual, ``oneToOne, ``onto, ``bijection,
    ``leftInv, ``rightInv, ``leftOn, ``rightOn, ``bothOn, ``twice, ``fixed, ``semiconjugate, ``commute,
    ``preBack, ``preFields, ``partialBack, ``supBack, ``infBack, ``latticeBack, ``latticeShared, ``joinField,
    ``meetField, ``reversedLE, ``reversedLT, ``primitiveLE, ``primitiveLT, ``primitiveMin, ``primitiveMax,
    ``upper, ``lower, ``boundedAbove, ``boundedBelow, ``greatest, ``least, ``lub, ``glb, ``upperClosed,
    ``lowerClosed, ``maximalAt, ``minimalAt, ``cover, ``weakCover, ``cc, ``co, ``oc, ``oo, ``ci, ``oi, ``ic, ``io,
    ``monotone, ``antitone, ``strictMono, ``strictAnti, ``monotoneOn, ``antitoneOn, ``strictMonoOn, ``strictAntiOn,
    ``distribBack, ``relationArgs, ``relationPair, ``mutualRel, ``comparable, ``incomparable,
    ``relationRefl, ``relationIrrefl, ``relationSymm, ``relationTrans, ``relationEquiv, ``allPairs, ``pairsOn,
    ``chainOn, ``antichainOn, ``directedSet, ``connectedOrder,
    ``swapped, ``onFunction, ``isReflexive, ``isIrreflexive, ``isSymmetric, ``isAsymmetric, ``isAntisymmetric,
    ``isTransitive, ``totalRel, ``trichotomyRel, ``stdRefl, ``stdIrrefl, ``stdSymm, ``stdAsymm, ``stdAntisymm, ``stdTotal,
    ``preRel, ``partialRel, ``linearRel, ``equivRel, ``strictRel, ``strictTotalRel,
    ``listedAt, ``finiteSet, ``infiniteSet, ``finiteCarrier, ``infiniteCarrier,
    ``listRead, ``listEq, ``listOccurrence, ``listNil, ``listCons, ``listAppend, ``listReverse, ``listMap,
    ``listLengths, ``listSubset, ``listDisjoint, ``listPairs, ``listChain, ``listUnique]
  for name in bridges do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected bridge {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected upstream axiom {ax} in {name}"
    let deps := (axs.toList.map Name.toString).mergeSort
    IO.println s!"{name}\t{if deps.isEmpty then "-" else String.intercalate "," deps}"

end CPPLCollections
