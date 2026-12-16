(* Checked index operations for the amended kernel/src/substitution.cpp.
   None represents the SubstitutionOverflow exit, not an accepted term.
   All successful operations agree with the unbounded core operations,
   including under quantifiers. Object representation and C++ execution
   correspondence remain distinct obligations. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia.
From CppL Require Import Syntax Typing.
Import ListNotations.
Local Open Scope nat_scope.

(* m is the exclusive upper bound (2^32 in the implementation). *)
Definition checked_index_add (m i n : nat) : option nat :=
  if i + n <? m then Some (i+n) else None.

Lemma checked_index_add_exact : forall m i n r,
  checked_index_add m i n = Some r -> r = i+n /\ r < m.
Proof.
  intros m i n r E. unfold checked_index_add in E.
  destruct (i+n <? m) eqn:B; [|discriminate].
  apply Nat.ltb_lt in B. inversion E; subst. auto.
Qed.

(* The native guard is amount > UINT32_MAX - index, not an overflowing
   addition; for representable operands it is precisely the same guard. *)
Lemma index_guard_equivalent : forall m i n,
  i < m -> (n <= m-1-i <-> i+n < m).
Proof. intros; lia. Qed.

Definition lift1 {A B : Type} (f : A -> B) (x : option A) : option B :=
  match x with Some a => Some (f a) | None => None end.
Definition lift2 {A B C : Type} (f : A -> B -> C) (x : option A) (y : option B) : option C :=
  match x,y with Some a,Some b => Some (f a b) | _,_ => None end.

Fixpoint collect {A : Type} (xs : list (option A)) : option (list A) :=
  match xs with [] => Some [] | x::rest => lift2 (@cons A) x (collect rest) end.

Lemma collect_map_refines : forall (A B : Type) (f : A -> option B) (g : A -> B) xs ys,
  Forall (fun x => forall y, f x = Some y -> y = g x) xs ->
  collect (map f xs) = Some ys -> ys = map g xs.
Proof.
  intros A B f g xs ys H. revert ys.
  induction H as [|x xs Hx Hxs IH]; intros ys E.
  - cbn [map collect] in E. inversion E. reflexivity.
  - cbn [map collect lift2] in E.
    destruct (f x) as [v|]; [|discriminate].
    destruct (collect (map f xs)) as [vs|]; [|discriminate].
    injection E as <-. cbn [map]. f_equal.
    + exact (Hx v eq_refl).
    + exact (IH vs eq_refl).
Qed.

(* All term formers use one traversal; a failed child cannot be discarded.
   Proj and Elem are the well-formed fixed-arity representations from Syntax. *)
Fixpoint checked_tsubst (f : nat -> option term) (t : term) : option term :=
  match t with
  | Var i => f i
  | Lit w s v => Some (Lit w s v)
  | Call d ts => lift1 (Call d) (collect (map (checked_tsubst f) ts))
  | Prim o w s ts => lift1 (Prim o w s) (collect (map (checked_tsubst f) ts))
  | Proj D i u => lift1 (Proj D i) (checked_tsubst f u)
  | Elem D u x => lift2 (Elem D) (checked_tsubst f u) (checked_tsubst f x)
  | FLit F b => Some (FLit F b)
  | FPrim o T ts => lift1 (FPrim o T) (collect (map (checked_tsubst f) ts))
  end.

Theorem checked_tsubst_refines : forall f g t r,
  (forall i u, f i = Some u -> u = g i) ->
  checked_tsubst f t = Some r -> r = tsubst g t.
Proof.
  intros f g t. induction t as [i|w s v|d ts H|o w s ts H|D i t IHt|D t u IHt IHu|Fl bl|fo Tf tsf H]
    using term_ind'; intros r A E; cbn [checked_tsubst tsubst] in *.
  - eapply A; exact E.
  - inversion E. reflexivity.
  - destruct (collect (map (checked_tsubst f) ts)) as [us|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply collect_map_refines; [|exact C].
    eapply Forall_impl; [|exact H]. intros x Hx y Hy. eapply Hx; eauto.
  - destruct (collect (map (checked_tsubst f) ts)) as [us|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply collect_map_refines; [|exact C].
    eapply Forall_impl; [|exact H]. intros x Hx y Hy. eapply Hx; eauto.
  - destruct (checked_tsubst f t) as [v|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply IHt; eauto.
  - destruct (checked_tsubst f t) as [v|] eqn:C; cbn [lift2] in E; [|discriminate].
    destruct (checked_tsubst f u) as [z|] eqn:U; cbn [lift2] in E; [|discriminate].
    injection E as <-. f_equal; eauto.
  - inversion E. reflexivity.
  - destruct (collect (map (checked_tsubst f) tsf)) as [us|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply collect_map_refines; [|exact C].
    eapply Forall_impl; [|exact H]. intros x Hx y Hy. eapply Hx; eauto.
Qed.

Definition checked_shift_sg m n c i : option term :=
  if i <? c then Some (Var i) else lift1 Var (checked_index_add m i n).
Definition checked_shift m n c t : option term :=
  if n =? 0 then Some t else checked_tsubst (checked_shift_sg m n c) t.

Theorem checked_shift_refines : forall m n c t r,
  checked_shift m n c t = Some r -> r = shift n c t.
Proof.
  intros m n c t r E. unfold checked_shift in E.
  destruct (n =? 0) eqn:N.
  - apply Nat.eqb_eq in N. subst n. injection E as <-. symmetry. apply shift_zero.
  - rewrite shift_as_tsubst. eapply checked_tsubst_refines; [|exact E].
    intros i u F. unfold checked_shift_sg, shift_sg in *.
    destruct (i <? c); [inversion F; reflexivity|].
    destruct (checked_index_add m i n) as [j|] eqn:J; cbn [lift1] in F; [|discriminate].
    apply checked_index_add_exact in J as [-> _]. inversion F. reflexivity.
Qed.

Definition checked_inst_sg m a k i : option term :=
  if i =? k then checked_shift m k 0 a
  else if k <? i then Some (Var (i-1)) else Some (Var i).
Definition checked_inst m a k t := checked_tsubst (checked_inst_sg m a k) t.

Theorem checked_inst_refines : forall m a k t r,
  checked_inst m a k t = Some r -> r = inst a k t.
Proof.
  intros m a k t r E. unfold checked_inst in E. rewrite inst_as_tsubst.
  eapply checked_tsubst_refines; [|exact E].
  intros i u F. unfold checked_inst_sg, inst_sg in *.
  destruct (i =? k); [eapply checked_shift_refines; exact F|].
  destruct (k <? i); inversion F; reflexivity.
Qed.

(* A shift goes into the parts of a term, whatever the amount. *)
Lemma collect_some : forall A (xs : list A), collect (map Some xs) = Some xs.
Proof. induction xs as [|x xs IH]; cbn [map collect]; [|rewrite IH]; reflexivity. Qed.
Ltac shift_parts := intros; unfold checked_shift; destruct (_ =? 0); [rewrite ?collect_some |]; reflexivity.
Lemma checked_shift_none : forall m c t, checked_shift m 0 c t = Some t.
Proof. reflexivity. Qed.
Lemma checked_shift_lit : forall m n c w s v, checked_shift m n c (Lit w s v) = Some (Lit w s v).
Proof. shift_parts. Qed.
Lemma checked_shift_flit : forall m n c F b, checked_shift m n c (FLit F b) = Some (FLit F b).
Proof. shift_parts. Qed.
Lemma checked_shift_var : forall m n c i, n <> 0 ->
  checked_shift m n c (Var i) = if i <? c then Some (Var i) else lift1 Var (checked_index_add m i n).
Proof. intros m n c i H. unfold checked_shift. rewrite (proj2 (Nat.eqb_neq _ _) H). reflexivity. Qed.
Lemma checked_shift_call : forall m n c d ts,
  checked_shift m n c (Call d ts) = lift1 (Call d) (collect (map (checked_shift m n c) ts)).
Proof. shift_parts. Qed.
Lemma checked_shift_prim : forall m n c o w s ts,
  checked_shift m n c (Prim o w s ts) = lift1 (Prim o w s) (collect (map (checked_shift m n c) ts)).
Proof. shift_parts. Qed.
Lemma checked_shift_fprim : forall m n c o T ts,
  checked_shift m n c (FPrim o T ts) = lift1 (FPrim o T) (collect (map (checked_shift m n c) ts)).
Proof. shift_parts. Qed.
Lemma checked_shift_proj : forall m n c D i u, checked_shift m n c (Proj D i u) = lift1 (Proj D i) (checked_shift m n c u).
Proof. shift_parts. Qed.
Lemma checked_shift_elem : forall m n c D u x,
  checked_shift m n c (Elem D u x) = lift2 (Elem D) (checked_shift m n c u) (checked_shift m n c x).
Proof. shift_parts. Qed.

(* The same for an instantiation. *)
Lemma checked_inst_lit : forall m a k w s v, checked_inst m a k (Lit w s v) = Some (Lit w s v).
Proof. reflexivity. Qed.
Lemma checked_inst_flit : forall m a k F b, checked_inst m a k (FLit F b) = Some (FLit F b).
Proof. reflexivity. Qed.
Lemma checked_inst_var : forall m a k i, checked_inst m a k (Var i) =
  if i =? k then checked_shift m k 0 a else if k <? i then Some (Var (i-1)) else Some (Var i).
Proof. reflexivity. Qed.
Lemma checked_inst_call : forall m a k d ts,
  checked_inst m a k (Call d ts) = lift1 (Call d) (collect (map (checked_inst m a k) ts)).
Proof. reflexivity. Qed.
Lemma checked_inst_prim : forall m a k o w s ts,
  checked_inst m a k (Prim o w s ts) = lift1 (Prim o w s) (collect (map (checked_inst m a k) ts)).
Proof. reflexivity. Qed.
Lemma checked_inst_fprim : forall m a k o T ts,
  checked_inst m a k (FPrim o T ts) = lift1 (FPrim o T) (collect (map (checked_inst m a k) ts)).
Proof. reflexivity. Qed.
Lemma checked_inst_proj : forall m a k D i u, checked_inst m a k (Proj D i u) = lift1 (Proj D i) (checked_inst m a k u).
Proof. reflexivity. Qed.
Lemma checked_inst_elem : forall m a k D u x,
  checked_inst m a k (Elem D u x) = lift2 (Elem D) (checked_inst m a k u) (checked_inst m a k x).
Proof. reflexivity. Qed.

(* Both proposition traversals increase the binder cutoff/depth with the
   same checked successor. This is separate from changing the term indices. *)
Fixpoint checked_pwalk m (f : nat -> term -> option term) k (P : prop) : option prop :=
  match P with
  | PEq T x y => lift2 (PEq T) (f k x) (f k y)
  | PAll T Q => match checked_index_add m k 1 with
                | Some j => lift1 (PAll T) (checked_pwalk m f j Q)
                | None => None end
  | PEx T Q => match checked_index_add m k 1 with
               | Some j => lift1 (PEx T) (checked_pwalk m f j Q)
               | None => None end
  | PImp A B => lift2 PImp (checked_pwalk m f k A) (checked_pwalk m f k B)
  | PAnd A B => lift2 PAnd (checked_pwalk m f k A) (checked_pwalk m f k B)
  | POr A B => lift2 POr (checked_pwalk m f k A) (checked_pwalk m f k B)
  | PFalse => Some PFalse
  end.

Fixpoint pwalk (f : nat -> term -> term) k (P : prop) : prop :=
  match P with
  | PEq T x y => PEq T (f k x) (f k y)
  | PAll T Q => PAll T (pwalk f (S k) Q)
  | PEx T Q => PEx T (pwalk f (S k) Q)
  | PImp A B => PImp (pwalk f k A) (pwalk f k B)
  | PAnd A B => PAnd (pwalk f k A) (pwalk f k B)
  | POr A B => POr (pwalk f k A) (pwalk f k B)
  | PFalse => PFalse
  end.

Theorem checked_pwalk_refines : forall m f g P k r,
  (forall j t u, f j t = Some u -> u = g j t) ->
  checked_pwalk m f k P = Some r -> r = pwalk g k P.
Proof.
  intros m f g P. induction P as [T x y|T Q IH|T Q IH|A IHA B IHB|A IHA B IHB|A IHA B IHB|];
    intros k r H E; cbn [checked_pwalk pwalk] in *.
  - destruct (f k x) as [u|] eqn:U; cbn [lift2] in E; [|discriminate].
    destruct (f k y) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    injection E as <-. f_equal; eauto.
  - destruct (checked_index_add m k 1) as [j|] eqn:J; [|discriminate].
    apply checked_index_add_exact in J as [J _].
    replace j with (S k) in E by lia.
    destruct (checked_pwalk m f (S k) Q) as [u|] eqn:U; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply IH; eauto.
  - destruct (checked_index_add m k 1) as [j|] eqn:J; [|discriminate].
    apply checked_index_add_exact in J as [J _].
    replace j with (S k) in E by lia.
    destruct (checked_pwalk m f (S k) Q) as [u|] eqn:U; cbn [lift1] in E; [|discriminate].
    injection E as <-. f_equal. eapply IH; eauto.
  - destruct (checked_pwalk m f k A) as [u|] eqn:U; cbn [lift2] in E; [|discriminate].
    destruct (checked_pwalk m f k B) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    injection E as <-. f_equal; eauto.
  - destruct (checked_pwalk m f k A) as [u|] eqn:U; cbn [lift2] in E; [|discriminate].
    destruct (checked_pwalk m f k B) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    injection E as <-. f_equal; eauto.
  - destruct (checked_pwalk m f k A) as [u|] eqn:U; cbn [lift2] in E; [|discriminate].
    destruct (checked_pwalk m f k B) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    injection E as <-. f_equal; eauto.
  - inversion E. reflexivity.
Qed.

Lemma pwalk_shift : forall n P k,
  pwalk (shift n) k P = pshift n k P.
Proof. intros n P. induction P; intros k; cbn [pwalk pshift]; f_equal; auto. Qed.
Lemma pwalk_inst : forall a P k,
  pwalk (inst a) k P = pinst a k P.
Proof. intros a P. induction P; intros k; cbn [pwalk pinst]; f_equal; auto. Qed.

Definition checked_pshift m n c P :=
  if n =? 0 then Some P else checked_pwalk m (checked_shift m n) c P.
Definition checked_pinst m a k P := checked_pwalk m (checked_inst m a) k P.

Theorem checked_pshift_refines : forall m n c P R,
  checked_pshift m n c P = Some R -> R = pshift n c P.
Proof.
  intros m n c P R E. unfold checked_pshift in E.
  destruct (n =? 0) eqn:N.
  - apply Nat.eqb_eq in N. subst n. injection E as <-. symmetry. apply pshift_zero.
  - rewrite <- pwalk_shift. eapply checked_pwalk_refines; [|exact E].
    intros. eapply checked_shift_refines; eauto.
Qed.

Theorem checked_pinst_refines : forall m a k P R,
  checked_pinst m a k P = Some R -> R = pinst a k P.
Proof.
  intros m a k P R E. unfold checked_pinst in E. rewrite <- pwalk_inst.
  eapply checked_pwalk_refines; [|exact E].
  intros. eapply checked_inst_refines; eauto.
Qed.

Lemma checked_pshift_walk : forall m n c P, n <> 0 -> checked_pshift m n c P = checked_pwalk m (checked_shift m n) c P.
Proof. intros m n c P H. unfold checked_pshift. rewrite (proj2 (Nat.eqb_neq _ _) H). reflexivity. Qed.

(* Small exclusive bounds avoid evaluating unary 2^32 inside Coq. *)
Example checked_shift_overflow_refused : checked_shift 4 1 0 (Var 3) = None.
Proof. reflexivity. Qed.
Example checked_shift_quantifier_overflow_refused :
  checked_pshift 4 1 3 (PAll u1 PFalse) = None.
Proof. reflexivity. Qed.
Example checked_inst_capture_overflow_refused :
  checked_inst 4 (Var 3) 1 (Var 1) = None.
Proof. reflexivity. Qed.
Example checked_pinst_nested :
  checked_pinst 16 (Var 2) 0 (PEx u1 (PEq u1 (Var 1) (Var 0))) =
  Some (PEx u1 (PEq u1 (Var 3) (Var 0))).
Proof. reflexivity. Qed.
