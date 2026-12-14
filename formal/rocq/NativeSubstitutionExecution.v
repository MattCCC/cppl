(* Normal-return semantics of the four substitution overloads. A successful
   walk requires all visited children to return; overflow has no normal-return
   derivation. Allocator behavior and actual C++ object lifetimes are not
   justified by this relation. *)
From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import Syntax Typing CheckedSubstitution.
Import ListNotations.
Local Open Scope nat_scope.

(* C++ tests amount > UINT32_MAX - index BEFORE adding. The two operand
   bounds state the representation invariant, not an extra C++ branch. *)
Definition native_sub_add (m i n : nat) : option nat :=
  if (i <? m) && (n <? m) && (n <=? m-1-i) then Some (i+n) else None.
Theorem native_sub_add_checked : forall m i n r,
  native_sub_add m i n = Some r -> checked_index_add m i n = Some r.
Proof.
  intros m i n r E. unfold native_sub_add in E.
  destruct ((i <? m) && (n <? m) && (n <=? m-1-i)) eqn:B; [|discriminate].
  injection E as <-. apply andb_true_iff in B as [B H].
  apply andb_true_iff in B as [I N]. apply Nat.ltb_lt in I,N. apply Nat.leb_le in H.
  unfold checked_index_add. rewrite (proj2 (Nat.ltb_lt (i+n) m) ltac:(lia)). reflexivity.
Qed.
Theorem native_sub_add_exact_on_words : forall m i n,
  i < m -> n < m -> native_sub_add m i n = checked_index_add m i n.
Proof.
  intros m i n I N. unfold native_sub_add, checked_index_add.
  rewrite (proj2 (Nat.ltb_lt _ _) I), (proj2 (Nat.ltb_lt _ _) N). cbn [andb].
  destruct (n <=? m-1-i) eqn:B; destruct (i+n <? m) eqn:C; try reflexivity;
    [apply Nat.leb_le in B; apply Nat.ltb_ge in C|apply Nat.leb_gt in B; apply Nat.ltb_lt in C]; lia.
Qed.
Definition native_shift_index m n c i :=
  if i <? c then Some (Var i) else option_map Var (native_sub_add m i n).
Lemma native_shift_index_checked : forall m n c i r,
  native_shift_index m n c i = Some r -> checked_shift_sg m n c i = Some r.
Proof.
  intros m n c i r E. unfold native_shift_index, checked_shift_sg in *.
  destruct (i <? c); [exact E|].
  destruct (native_sub_add m i n) as [j|] eqn:A; cbn [option_map] in E; [|discriminate].
  apply native_sub_add_checked in A. now rewrite A.
Qed.

(* Fresh vector construction (reserve, then push_back) and transformation of
   a copied vector both have this normal-return relation. The head operation
   succeeds before the remaining elements; no failed operation can be omitted.
   Projection and element use their represented fixed-arity child vectors. *)
Inductive native_twalk (step : nat -> term -> Prop) : term -> term -> Prop :=
| NTVar : forall i u, step i u -> native_twalk step (Var i) u
| NTLit : forall w s v, native_twalk step (Lit w s v) (Lit w s v)
| NTCall : forall d xs ys, native_trows step xs ys -> native_twalk step (Call d xs) (Call d ys)
| NTPrim : forall o w s xs ys, native_trows step xs ys -> native_twalk step (Prim o w s xs) (Prim o w s ys)
| NTProj : forall D i x y, native_twalk step x y -> native_twalk step (Proj D i x) (Proj D i y)
| NTElem : forall D x y u v, native_twalk step x u -> native_twalk step y v ->
    native_twalk step (Elem D x y) (Elem D u v)
| NTFLit : forall F b, native_twalk step (FLit F b) (FLit F b)
| NTFPrim : forall o T xs ys, native_trows step xs ys -> native_twalk step (FPrim o T xs) (FPrim o T ys)
with native_trows (step : nat -> term -> Prop) : list term -> list term -> Prop :=
| NTRNil : native_trows step [] []
| NTRCons : forall x y xs ys, native_twalk step x y -> native_trows step xs ys ->
    native_trows step (x::xs) (y::ys).
Scheme native_twalk_ind' := Induction for native_twalk Sort Prop
with native_trows_ind' := Induction for native_trows Sort Prop.
Combined Scheme native_twalk_rows_ind from native_twalk_ind', native_trows_ind'.

Theorem native_walk_checked_pair : forall (step : nat -> term -> Prop) (f : nat -> option term),
  (forall i r, step i r -> f i = Some r) ->
  (forall t u, native_twalk step t u -> checked_tsubst f t = Some u) /\
  (forall ts us, native_trows step ts us -> collect (map (checked_tsubst f) ts) = Some us).
Proof.
  intros step f H. apply native_twalk_rows_ind;
    intros; cbn [checked_tsubst collect map lift1 lift2];
    try solve [eauto | reflexivity];
    repeat match goal with E : _ = Some _ |- _ => rewrite E end; reflexivity.
Qed.
Lemma native_walk_checked : forall (step : nat -> term -> Prop) (f : nat -> option term) t u,
  (forall i r, step i r -> f i = Some r) -> native_twalk step t u -> checked_tsubst f t = Some u.
Proof. intros step f t u H E. exact (proj1 (native_walk_checked_pair step f H) _ _ E). Qed.
Lemma native_rows_length : forall step xs ys, native_trows step xs ys -> length xs = length ys.
Proof. intros step xs ys E. induction E; simpl; congruence. Qed.
Lemma native_rows_prefix : forall step xs ys xs' ys',
  native_trows step xs ys -> native_trows step xs' ys' -> native_trows step (xs++xs') (ys++ys').
Proof. intros step xs ys xs' ys' E F. induction E; simpl; [exact F|constructor; auto]. Qed.

Inductive native_term_shift (m n c : nat) : term -> term -> Prop :=
| NSZero : forall t, n = 0 -> native_term_shift m n c t t
| NSWalk : forall t u, n <> 0 ->
    native_twalk (fun i r => native_shift_index m n c i = Some r) t u -> native_term_shift m n c t u.
Theorem native_term_shift_checked : forall m n c t u,
  native_term_shift m n c t u -> checked_shift m n c t = Some u.
Proof.
  intros m n c t u R. destruct R as [t Z|t u N W].
  - subst n. reflexivity.
  - unfold checked_shift. rewrite (proj2 (Nat.eqb_neq _ _) N).
    eapply native_walk_checked; [|exact W]. intros i r E. now apply native_shift_index_checked.
Qed.
Definition native_inst_index m a k i r : Prop :=
  if i =? k then native_term_shift m k 0 a r
  else if k <? i then r = Var (i-1) else r = Var i.
Definition native_term_inst m a k := native_twalk (native_inst_index m a k).
Lemma native_inst_index_checked : forall m a k i r,
  native_inst_index m a k i r -> checked_inst_sg m a k i = Some r.
Proof.
  intros m a k i r R. unfold native_inst_index, checked_inst_sg in *.
  destruct (i =? k); [now apply native_term_shift_checked|].
  destruct (k <? i); now subst r.
Qed.
Theorem native_term_inst_checked : forall m a k t u,
  native_term_inst m a k t u -> checked_inst m a k t = Some u.
Proof. intros m a k t u E. unfold native_term_inst, checked_inst in *. eapply native_walk_checked; [|exact E]. intros; now apply native_inst_index_checked. Qed.

(* Every recursive binder increase is a checked word addition. The two
   proposition operands are pure value transformations. C++ does not fix
   their evaluation order; successful construction requires both returns. *)
Inductive native_pwalk (m : nat) (leaf : nat -> term -> term -> Prop) : nat -> prop -> prop -> Prop :=
| NPEq : forall k T x y u v, leaf k x u -> leaf k y v -> native_pwalk m leaf k (PEq T x y) (PEq T u v)
| NPAll : forall k j T P Q, native_sub_add m k 1 = Some j -> native_pwalk m leaf j P Q ->
    native_pwalk m leaf k (PAll T P) (PAll T Q)
| NPEx : forall k j T P Q, native_sub_add m k 1 = Some j -> native_pwalk m leaf j P Q ->
    native_pwalk m leaf k (PEx T P) (PEx T Q)
| NPImp : forall k A B P Q, native_pwalk m leaf k A P -> native_pwalk m leaf k B Q ->
    native_pwalk m leaf k (PImp A B) (PImp P Q)
| NPAnd : forall k A B P Q, native_pwalk m leaf k A P -> native_pwalk m leaf k B Q ->
    native_pwalk m leaf k (PAnd A B) (PAnd P Q)
| NPOr : forall k A B P Q, native_pwalk m leaf k A P -> native_pwalk m leaf k B Q ->
    native_pwalk m leaf k (POr A B) (POr P Q)
| NPFalse : forall k, native_pwalk m leaf k PFalse PFalse.
Theorem native_pwalk_checked : forall m (leaf : nat -> term -> term -> Prop) (f : nat -> term -> option term),
  (forall k t u, leaf k t u -> f k t = Some u) ->
  forall k P Q, native_pwalk m leaf k P Q -> checked_pwalk m f k P = Some Q.
Proof.
  intros m leaf f H k P Q E. induction E as [k T x y u v L R|k j T P Q A E IH|k j T P Q A E IH|k A B P Q E1 IH1 E2 IH2|k A B P Q E1 IH1 E2 IH2|k A B P Q E1 IH1 E2 IH2|k]; cbn [checked_pwalk].
  - now rewrite (H _ _ _ L), (H _ _ _ R).
  - rewrite (native_sub_add_checked _ _ _ _ A), IH. reflexivity.
  - rewrite (native_sub_add_checked _ _ _ _ A), IH. reflexivity.
  - now rewrite IH1, IH2.
  - now rewrite IH1, IH2.
  - now rewrite IH1, IH2.
  - reflexivity.
Qed.
Inductive native_prop_shift (m n c : nat) : prop -> prop -> Prop :=
| NPSZero : forall P, n=0 -> native_prop_shift m n c P P
| NPSWalk : forall P Q, n<>0 -> native_pwalk m (native_term_shift m n) c P Q -> native_prop_shift m n c P Q.
Theorem native_prop_shift_checked : forall m n c P Q,
  native_prop_shift m n c P Q -> checked_pshift m n c P = Some Q.
Proof.
  intros m n c P Q E. destruct E as [P Z|P Q N W].
  - subst n. reflexivity.
  - unfold checked_pshift. rewrite (proj2 (Nat.eqb_neq _ _) N).
    eapply native_pwalk_checked; [|exact W]. intros; now apply native_term_shift_checked.
Qed.
Definition native_prop_inst m a k := native_pwalk m (native_term_inst m a) k.
Theorem native_prop_inst_checked : forall m a k P Q,
  native_prop_inst m a k P Q -> checked_pinst m a k P = Some Q.
Proof. intros m a k P Q E. unfold native_prop_inst, checked_pinst in *. eapply native_pwalk_checked; [|exact E]. intros; now apply native_term_inst_checked. Qed.

Theorem native_term_shift_refines : forall m n c t u,
  native_term_shift m n c t u -> u = shift n c t.
Proof. intros; apply native_term_shift_checked in H; now apply checked_shift_refines in H. Qed.
Theorem native_term_inst_refines : forall m a k t u,
  native_term_inst m a k t u -> u = inst a k t.
Proof. intros; apply native_term_inst_checked in H; now apply checked_inst_refines in H. Qed.
Theorem native_prop_shift_refines : forall m n c P Q,
  native_prop_shift m n c P Q -> Q = pshift n c P.
Proof. intros; apply native_prop_shift_checked in H; now apply checked_pshift_refines in H. Qed.
Theorem native_prop_inst_refines : forall m a k P Q,
  native_prop_inst m a k P Q -> Q = pinst a k P.
Proof. intros; apply native_prop_inst_checked in H; now apply checked_pinst_refines in H. Qed.

(* Completeness of the success relation for the checked value-level walk.
   This is independent of whether the C++ implementation realizes the walk. *)
Lemma native_rows_complete : forall (step : nat -> term -> Prop) f xs,
  Forall (fun t => forall u, checked_tsubst f t = Some u -> native_twalk step t u) xs ->
  forall ys, collect (map (checked_tsubst f) xs) = Some ys -> native_trows step xs ys.
Proof.
  intros step f xs H. induction H as [|x xs X Xs IH]; intros ys E; cbn [map collect] in E.
  - injection E as <-. constructor.
  - destruct (checked_tsubst f x) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    destruct (collect (map (checked_tsubst f) xs)) as [us|] eqn:C; cbn [lift2] in E; [|discriminate].
    injection E as <-. constructor; [now apply X|now apply IH].
Qed.
Theorem native_walk_complete : forall (step : nat -> term -> Prop) f,
  (forall i u, f i = Some u -> step i u) ->
  forall t u, checked_tsubst f t = Some u -> native_twalk step t u.
Proof.
  intros step f H. apply (term_ind' (fun t =>
    forall u, checked_tsubst f t = Some u -> native_twalk step t u)).
  - intros i u E. constructor. now apply H.
  - intros w s z u E. cbn [checked_tsubst] in E. injection E as <-. constructor.
  - intros d xs IH u E. cbn [checked_tsubst] in E.
    destruct (collect (map (checked_tsubst f) xs)) as [ys|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. constructor. eapply native_rows_complete; eauto.
  - intros o w s xs IH u E. cbn [checked_tsubst] in E.
    destruct (collect (map (checked_tsubst f) xs)) as [ys|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. constructor. eapply native_rows_complete; eauto.
  - intros D i t IH u E. cbn [checked_tsubst] in E.
    destruct (checked_tsubst f t) as [v|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. constructor. now apply IH.
  - intros D t x IHt IHx u E. cbn [checked_tsubst] in E.
    destruct (checked_tsubst f t) as [v|] eqn:C; cbn [lift2] in E; [|discriminate].
    destruct (checked_tsubst f x) as [z|] eqn:F; cbn [lift2] in E; [|discriminate].
    injection E as <-. constructor; [now apply IHt|now apply IHx].
  - intros F b u E. cbn [checked_tsubst] in E. injection E as <-. constructor.
  - intros o T xs IH u E. cbn [checked_tsubst] in E.
    destruct (collect (map (checked_tsubst f) xs)) as [ys|] eqn:C; cbn [lift1] in E; [|discriminate].
    injection E as <-. constructor. eapply native_rows_complete; eauto.
Qed.
