(* Value and lifetime contracts for the standard-library operations used by
   the C++ kernel. They are the operational interface for source proofs, not
   a verification of libstdc++ or libc++. Payloads denote their abstract
   values; vector's strong exception guarantee is used only for the kernel's
   value types with a nonthrowing move or a valid copying fallback.

   Container identities, allocation choices and stamps below are mathematical
   names for live storage, not addresses visible to the proof language. *)
From Stdlib Require Import List Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution.
Import ListNotations.
Local Open Scope nat_scope.

Record vector_state (A : Type) := {
  vector_identity : nat;
  vector_epoch : nat;
  vector_capacity : nat;
  vector_next_stamp : nat;
  vector_entries : list (nat * A)
}.
Arguments vector_identity {A} _.
Arguments vector_epoch {A} _.
Arguments vector_capacity {A} _.
Arguments vector_next_stamp {A} _.
Arguments vector_entries {A} _.
Definition vector_values {A} (v : vector_state A) := map snd (vector_entries v).
Definition vector_size {A} (v : vector_state A) := length (vector_entries v).
Definition vector_wf {A} (v : vector_state A) : Prop :=
  vector_size v <= vector_capacity v /\
  NoDup (map fst (vector_entries v)) /\
  Forall (fun e => fst e < vector_next_stamp v) (vector_entries v).
Definition vector_empty {A} identity : vector_state A :=
  {| vector_identity := identity; vector_epoch := 0; vector_capacity := 0;
     vector_next_stamp := 0; vector_entries := [] |}.
Lemma vector_empty_wf : forall A identity, @vector_wf A (vector_empty identity).
Proof. intros. split; [apply Nat.le_refl|]. split; constructor. Qed.

Definition set_vector_buffer {A} (v : vector_state A) epoch capacity : vector_state A :=
  {| vector_identity := vector_identity v; vector_epoch := epoch; vector_capacity := capacity;
     vector_next_stamp := vector_next_stamp v; vector_entries := vector_entries v |}.
Definition vector_reserve {A} requested chosen (failure : option exception_kind)
    : computation (vector_state A) unit := fun v =>
  if requested <=? vector_capacity v then Returned v tt else
  match failure with
  | Some e => Raised v e
  | None => if requested <=? chosen then
      Returned (set_vector_buffer v (S (vector_epoch v)) chosen) tt else Undefined
  end.
Definition vector_append {A} (v : vector_state A) (x : A) epoch capacity : vector_state A :=
  {| vector_identity := vector_identity v; vector_epoch := epoch; vector_capacity := capacity;
     vector_next_stamp := S (vector_next_stamp v);
     vector_entries := vector_entries v ++ [(vector_next_stamp v,x)] |}.
Definition vector_push {A} (x : A) chosen (failure : option exception_kind)
    : computation (vector_state A) unit := fun v =>
  match failure with
  | Some e => Raised v e
  | None =>
      if vector_size v <? vector_capacity v then
        Returned (vector_append v x (vector_epoch v) (vector_capacity v)) tt
      else if S (vector_size v) <=? chosen then
        Returned (vector_append v x (S (vector_epoch v)) chosen) tt else Undefined
  end.
Definition vector_with_entries {A} (v : vector_state A) entries : vector_state A :=
  {| vector_identity := vector_identity v; vector_epoch := vector_epoch v;
     vector_capacity := vector_capacity v; vector_next_stamp := vector_next_stamp v;
     vector_entries := entries |}.
Definition vector_pop {A} : computation (vector_state A) unit := fun v =>
  match vector_entries v with
  | [] => Undefined
  | _::_ => Returned (vector_with_entries v (removelast (vector_entries v))) tt
  end.
Definition vector_clear {A} : computation (vector_state A) unit :=
  fun v => Returned (vector_with_entries v []) tt.
Definition vector_subscript {A} i : computation (vector_state A) A := fun v =>
  match nth_error (vector_entries v) i with
  | Some (_,x) => Returned v x | None => Undefined
  end.

Lemma reserve_preserves_value : forall A (v w : vector_state A) requested chosen f,
  vector_reserve requested chosen f v = Returned w tt -> vector_values w = vector_values v.
Proof.
  intros A v w requested chosen f E. unfold vector_reserve in E.
  destruct (requested <=? vector_capacity v); [inversion E; reflexivity|].
  destruct f; [discriminate|]. destruct (requested <=? chosen); inversion E; reflexivity.
Qed.
Lemma reserve_preserves_wf : forall A (v w : vector_state A) requested chosen f,
  vector_wf v -> vector_reserve requested chosen f v = Returned w tt -> vector_wf w.
Proof.
  intros A v w requested chosen f [C [D L]] E. unfold vector_reserve in E.
  destruct (requested <=? vector_capacity v) eqn:B.
  - inversion E; subst w. repeat split; assumption.
  - apply Nat.leb_gt in B. destruct f; [discriminate|].
    destruct (requested <=? chosen) eqn:K; [|discriminate]. apply Nat.leb_le in K.
    inversion E; subst w. unfold vector_wf, vector_size in *. simpl. repeat split; try assumption; lia.
Qed.
(* Explicit list lemmas avoid depending on a library-specific NoDup_app API. *)
Lemma nodup_concat : forall A (xs ys : list A),
  NoDup xs -> NoDup ys -> (forall x, In x xs -> ~ In x ys) -> NoDup (xs ++ ys).
Proof.
  intros A xs ys X. induction X as [|x xs N X IH]; intros Y D; simpl.
  - exact Y.
  - constructor.
    + intro E. apply in_app_iff in E as [E|E]; [contradiction|].
      apply (D x); [left; reflexivity|exact E].
    + apply IH; [exact Y|]. intros a I. apply D. right. exact I.
Qed.
Lemma nodup_prefix : forall A (xs ys : list A), NoDup (xs ++ ys) -> NoDup xs.
Proof.
  intros A xs. induction xs as [|x xs IH]; intros ys H; [constructor|].
  simpl in H. inversion H as [|a l N D]; subst. constructor.
  - intro E. apply N. apply in_app_iff. left. exact E.
  - eapply IH. exact D.
Qed.
Lemma vector_append_wf : forall A (v : vector_state A) x epoch capacity,
  vector_wf v -> S (vector_size v) <= capacity ->
  vector_wf (vector_append v x epoch capacity).
Proof.
  intros A v x epoch capacity [C [D L]] B. unfold vector_wf, vector_size in *. simpl.
  rewrite length_app, map_app. simpl. split; [lia|]. split.
  - apply nodup_concat.
    + exact D.
    + constructor; [simpl; tauto|constructor].
    + intros a InA InB. simpl in InB. destruct InB as [E|E]; [subst a|contradiction].
      apply in_map_iff in InA as [[n y] [Eq InY]]. simpl in Eq. subst n.
      rewrite Forall_forall in L. specialize (L _ InY). simpl in L. lia.
  - apply Forall_app. split.
    + eapply Forall_impl; [|exact L]. simpl. intros [i y] H. simpl in *. lia.
    + constructor; [simpl; lia|constructor].
Qed.
Theorem vector_push_wf : forall A (v w : vector_state A) x capacity f,
  vector_wf v -> vector_push x capacity f v = Returned w tt -> vector_wf w.
Proof.
  intros A v w x capacity f W E. unfold vector_push in E. destruct f; [discriminate|].
  destruct (vector_size v <? vector_capacity v) eqn:B.
  - apply Nat.ltb_lt in B. inversion E; subst w. apply vector_append_wf; [exact W|lia].
  - destruct (S (vector_size v) <=? capacity) eqn:K; [|discriminate].
    apply Nat.leb_le in K. inversion E; subst w. now apply vector_append_wf.
Qed.
Theorem vector_push_values : forall A (v w : vector_state A) x capacity f,
  vector_push x capacity f v = Returned w tt -> vector_values w = vector_values v ++ [x].
Proof.
  intros A v w x capacity f E. unfold vector_push in E. destruct f; [discriminate|].
  destruct (vector_size v <? vector_capacity v); [|destruct (S (vector_size v) <=? capacity)];
    try discriminate; inversion E; subst w; unfold vector_values; simpl; now rewrite map_app.
Qed.
Theorem vector_push_exception_unchanged : forall A (v w : vector_state A) x capacity f e,
  vector_push x capacity f v = Raised w e -> v = w.
Proof.
  intros A v w x capacity f e E. unfold vector_push in E. destruct f.
  - inversion E; reflexivity.
  - destruct (vector_size v <? vector_capacity v); [|destruct (S (vector_size v) <=? capacity)]; discriminate.
Qed.
Lemma removelast_map : forall A B (f : A -> B) l, map f (removelast l) = removelast (map f l).
Proof.
  intros A B f l. induction l as [|x l IH]; [reflexivity|].
  destruct l as [|y l]; [reflexivity|]. simpl. f_equal. exact IH.
Qed.
Lemma removelast_prefix : forall A (l : list A), exists tail, l = removelast l ++ tail.
Proof.
  intros A l. induction l as [|x l [tail IH]].
  - exists []. reflexivity.
  - destruct l as [|y l].
    + exists [x]. reflexivity.
    + exists tail. change (x :: y :: l = x :: (removelast (y::l) ++ tail)). now rewrite <- IH.
Qed.
Theorem vector_pop_values : forall A (v w : vector_state A),
  vector_pop v = Returned w tt -> vector_values w = removelast (vector_values v).
Proof.
  intros A v w E. unfold vector_pop in E.
  assert (w = vector_with_entries v (removelast (vector_entries v))) as Q.
  { destruct (vector_entries v); [discriminate|]. inversion E; reflexivity. }
  subst w. unfold vector_values. simpl. apply removelast_map.
Qed.
Theorem vector_pop_wf : forall A (v w : vector_state A),
  vector_wf v -> vector_pop v = Returned w tt -> vector_wf w.
Proof.
  intros A v w [C [D L]] E. unfold vector_pop in E.
  assert (w = vector_with_entries v (removelast (vector_entries v))) as Q.
  { destruct (vector_entries v); [discriminate|]. inversion E; reflexivity. }
  subst w. unfold vector_wf, vector_size in *. cbn [vector_with_entries vector_entries vector_capacity vector_next_stamp].
  destruct (removelast_prefix (nat * A) (vector_entries v)) as [tail Prefix].
  assert (Len : length (vector_entries v) = length (removelast (vector_entries v)) + length tail).
  { rewrite Prefix at 1. apply length_app. }
  split; [lia|]. split.
  - rewrite Prefix in D. rewrite map_app in D. eapply nodup_prefix; exact D.
  - rewrite Prefix in L. apply Forall_app in L as [L _]. exact L.
Qed.
Theorem vector_clear_wf : forall A (v w : vector_state A),
  vector_clear v = Returned w tt -> vector_wf w /\ vector_values w = [].
Proof. intros A v w E. unfold vector_clear in E. inversion E; subst w. unfold vector_wf, vector_values, vector_size. simpl. repeat split; try constructor; lia. Qed.
Theorem vector_subscript_values : forall A (v w : vector_state A) i x,
  vector_subscript i v = Returned w x -> v = w /\ nth_error (vector_values v) i = Some x.
Proof.
  intros A v w i x E. unfold vector_subscript in E.
  destruct (nth_error (vector_entries v) i) as [[id y]|] eqn:N; [|discriminate].
  inversion E; subst w x. split; [reflexivity|]. unfold vector_values.
  rewrite nth_error_map, N. reflexivity.
Qed.

(* Borrow a reference or iterator's element. Reallocation invalidates all
   such references. Popping/clearing invalidates the destroyed element even
   when a later push places another value at the same index. *)
Record vector_reference := {
  reference_vector : nat; reference_epoch : nat;
  reference_index : nat; reference_stamp : nat
}.
Definition vector_borrow {A} (v : vector_state A) i : option vector_reference :=
  match nth_error (vector_entries v) i with
  | Some (stamp,_) => Some {| reference_vector := vector_identity v;
      reference_epoch := vector_epoch v; reference_index := i; reference_stamp := stamp |}
  | None => None end.
Definition vector_read_reference {A} (r : vector_reference) : computation (vector_state A) A := fun v =>
  if (reference_vector r =? vector_identity v) && (reference_epoch r =? vector_epoch v) then
    match nth_error (vector_entries v) (reference_index r) with
    | Some (stamp,x) => if stamp =? reference_stamp r then Returned v x else Undefined
    | None => Undefined end
  else Undefined.
Theorem borrowed_vector_reference_reads : forall A (v : vector_state A) i r stamp x,
  vector_borrow v i = Some r -> nth_error (vector_entries v) i = Some (stamp,x) ->
  vector_read_reference r v = Returned v x.
Proof.
  intros A v i r stamp x B N. unfold vector_borrow in B. rewrite N in B. inversion B; subst r.
  unfold vector_read_reference. simpl. rewrite !Nat.eqb_refl. simpl. rewrite N, Nat.eqb_refl. reflexivity.
Qed.
Theorem vector_reference_reallocation_invalid : forall A (v w : vector_state A) i r,
  vector_borrow v i = Some r -> vector_epoch v <> vector_epoch w -> vector_read_reference r w = Undefined.
Proof.
  intros A v w i r B E. unfold vector_borrow in B.
  destruct (nth_error (vector_entries v) i) as [[id x]|]; [|discriminate]. inversion B; subst r.
  unfold vector_read_reference. simpl. apply Nat.eqb_neq in E. now rewrite E, andb_false_r.
Qed.
Theorem vector_reference_append_without_reallocation : forall A (v : vector_state A) i r stamp x y,
  vector_borrow v i = Some r -> nth_error (vector_entries v) i = Some (stamp,x) ->
  let w := vector_append v y (vector_epoch v) (vector_capacity v) in
  vector_read_reference r w = Returned w x.
Proof.
  intros A v i r stamp x y B N w. unfold vector_borrow in B. rewrite N in B. inversion B; subst r.
  unfold vector_read_reference, w. simpl. rewrite !Nat.eqb_refl. simpl.
  rewrite nth_error_app1.
  - rewrite N, Nat.eqb_refl. reflexivity.
  - apply nth_error_Some. rewrite N. discriminate.
Qed.
Theorem vector_reference_clear_invalid : forall A (v w : vector_state A) r,
  vector_clear v = Returned w tt -> vector_read_reference r w = Undefined.
Proof.
  intros A v w r E. unfold vector_clear in E. inversion E; subst w. unfold vector_read_reference. simpl.
  destruct ((reference_vector r =? vector_identity v) && (reference_epoch r =? vector_epoch v));
    [destruct (reference_index r)|]; reflexivity.
Qed.

(* The std::variant state explicitly includes valueless_by_exception.
   Payload constructors must carry the correct tag. A pointer returned by
   get_if is nullable; get/visit may throw, not fabricate a payload. *)
Section Variant.
Variable V : Type.
Variable tag : V -> nat.
Definition variant_get_if k (v : option V) : option V :=
  match v with Some x => if tag x =? k then Some x else None | None => None end.
Definition variant_get k (v : option V) : outcome unit V :=
  match variant_get_if k v with Some x => Returned tt x | None => Raised tt BadVariantAccess end.
Definition variant_visit {R} (f : V -> outcome unit R) (v : option V) : outcome unit R :=
  match v with Some x => f x | None => Raised tt BadVariantAccess end.
Theorem variant_get_if_exact : forall k v x,
  variant_get_if k v = Some x <-> v = Some x /\ tag x = k.
Proof.
  intros k [y|] x; simpl.
  - destruct (tag y =? k) eqn:E.
    + apply Nat.eqb_eq in E. split; intros H.
      * inversion H; subst. auto.
      * tauto.
    + apply Nat.eqb_neq in E. split; intros H; [discriminate|]. destruct H as [H K]. inversion H; subst. contradiction.
  - split; intros H; [discriminate|destruct H as [H _]; discriminate].
Qed.
Theorem variant_get_returns_active : forall k v x,
  variant_get k v = Returned tt x -> v = Some x /\ tag x = k.
Proof.
  intros k v x E. unfold variant_get in E. destruct (variant_get_if k v) as [y|] eqn:G; [|discriminate].
  inversion E; subst y. now apply variant_get_if_exact in G.
Qed.
Theorem variant_valueless_visit_throws : forall R (f : V -> outcome unit R),
  variant_visit f None = Raised tt BadVariantAccess.
Proof. reflexivity. Qed.
End Variant.

(* expected's operator* and error() require the correct active alternative.
   The checked control flow must prove these preconditions before use. *)
Definition expected_value {V E} (x : V + E) : outcome unit V :=
  match x with inl v => Returned tt v | inr _ => Undefined end.
Definition expected_error {V E} (x : V + E) : outcome unit E :=
  match x with inl _ => Undefined | inr e => Returned tt e end.
Definition expected_has_value {V E} (x : V + E) : bool :=
  match x with inl _ => true | inr _ => false end.
Theorem expected_value_exact : forall V E (x : V + E) v,
  expected_value x = Returned tt v <-> x = inl v.
Proof. intros V E [x|x] v; simpl; split; intros H; congruence. Qed.
Theorem expected_error_exact : forall V E (x : V + E) e,
  expected_error x = Returned tt e <-> x = inr e.
Proof. intros V E [x|x] e; simpl; split; intros H; congruence. Qed.
Theorem expected_guard_safe : forall V E (x : V + E),
  expected_has_value x = true -> exists v, expected_value x = Returned tt v.
Proof. intros V E [v|e] H; simpl in *; [eauto|discriminate]. Qed.
Theorem unexpected_guard_safe : forall V E (x : V + E),
  expected_has_value x = false -> exists e, expected_error x = Returned tt e.
Proof. intros V E [v|e] H; simpl in *; [discriminate|eauto]. Qed.

(* std::map / std::set. A sorted sequence of unique keys models their
   ordered iteration; individual nodes have stable stamps. The actual
   Term/monomial comparator must instantiate these order properties (open
   source obligation). std::set is the unit-payload specialization. *)
Section OrderedMap.
Variable K : Type.
Variable cmp : K -> K -> comparison.
Hypothesis cmp_eq : forall a b, cmp a b = Eq <-> a = b.
Hypothesis cmp_gt_reverse : forall a b, cmp a b = Gt -> cmp b a = Lt.
Hypothesis cmp_lt_trans : forall a b c, cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
Definition key_lt a b := cmp a b = Lt.
Definition key_ordered {V} (m : list (K * V)) := StronglySorted key_lt (map fst m).

Fixpoint ordered_find {V} (key : K) (m : list (K * V)) : option V :=
  match m with
  | [] => None
  | (k,v)::rest => match cmp key k with Eq => Some v | _ => ordered_find key rest end
  end.
Fixpoint ordered_put {V} (key : K) (value : V) (m : list (K * V)) : list (K * V) :=
  match m with
  | [] => [(key,value)]
  | (k,v)::rest => match cmp key k with
      | Eq => (key,value)::rest
      | Lt => (key,value)::m
      | Gt => (k,v)::ordered_put key value rest
      end
  end.
Fixpoint ordered_erase {V} (key : K) (m : list (K * V)) : list (K * V) :=
  match m with
  | [] => []
  | (k,v)::rest => match cmp key k with
      | Eq => ordered_erase key rest
      | _ => (k,v)::ordered_erase key rest
      end
  end.
Lemma compare_self : forall k, cmp k k = Eq.
Proof. intro k. apply cmp_eq. reflexivity. Qed.
Theorem ordered_find_put_same : forall V (m : list (K * V)) k v,
  ordered_find k (ordered_put k v m) = Some v.
Proof.
  intros V m. induction m as [|[key old] rest IH]; intros k v; simpl.
  - now rewrite compare_self.
  - destruct (cmp k key) eqn:C; simpl; try rewrite compare_self; auto.
    rewrite C. apply IH.
Qed.
Theorem ordered_find_put_other : forall V (m : list (K * V)) k q v,
  q <> k -> ordered_find q (ordered_put k v m) = ordered_find q m.
Proof.
  intros V m. induction m as [|[key old] rest IH]; intros k q v N; simpl.
  all: assert (cmp q k <> Eq) as D by (intro E; apply cmp_eq in E; contradiction).
  - destruct (cmp q k); [contradiction|reflexivity|reflexivity].
  - destruct (cmp k key) eqn:C; simpl.
    + apply cmp_eq in C. subst key. destruct (cmp q k); [contradiction|reflexivity|reflexivity].
    + destruct (cmp q k); [contradiction|reflexivity|reflexivity].
    + destruct (cmp q key); [reflexivity|apply IH; exact N|apply IH; exact N].
Qed.
Lemma ordered_put_forall : forall V (m : list (K * V)) k v (P : K -> Prop),
  Forall P (map fst m) -> P k -> Forall P (map fst (ordered_put k v m)).
Proof.
  intros V m. induction m as [|[key old] rest IH]; intros k v P F H; simpl in *.
  - constructor; [exact H|constructor].
  - inversion F as [|a l Hkey Hrest]; subst.
    destruct (cmp k key); simpl.
    + constructor; assumption.
    + constructor; assumption.
    + constructor; [exact Hkey|]. apply IH; assumption.
Qed.
Theorem ordered_put_sorted : forall V (m : list (K * V)) k v,
  key_ordered m -> key_ordered (ordered_put k v m).
Proof.
  intros V m. induction m as [|[key old] rest IH]; intros k v H; unfold key_ordered in *; simpl in *.
  - constructor; constructor.
  - inversion H as [|a l Sorted All]; subst.
    destruct (cmp k key) eqn:C; simpl.
    + apply cmp_eq in C. subst key. constructor; assumption.
    + constructor; [exact H|]. constructor; [exact C|].
      eapply Forall_impl; [|exact All]. intros x X. unfold key_lt in *. eapply cmp_lt_trans; eauto.
    + constructor.
      * apply IH. exact Sorted.
      * apply ordered_put_forall; [exact All|]. unfold key_lt. now apply cmp_gt_reverse.
Qed.
Theorem ordered_find_erase_same : forall V (m : list (K * V)) k,
  ordered_find k (ordered_erase k m) = None.
Proof.
  intros V m. induction m as [|[key v] rest IH]; intros k; simpl; [reflexivity|].
  destruct (cmp k key) eqn:C; simpl; [apply IH|rewrite C; apply IH|rewrite C; apply IH].
Qed.
Theorem ordered_find_erase_other : forall V (m : list (K * V)) k q,
  q <> k -> ordered_find q (ordered_erase k m) = ordered_find q m.
Proof.
  intros V m. induction m as [|[key v] rest IH]; intros k q N; simpl; [reflexivity|].
  destruct (cmp k key) eqn:C; simpl.
  - apply cmp_eq in C. subst key. destruct (cmp q k) eqn:D.
    + apply cmp_eq in D. contradiction.
    + apply IH. exact N.
    + apply IH. exact N.
  - destruct (cmp q key); [reflexivity|apply IH; exact N|apply IH; exact N].
  - destruct (cmp q key); [reflexivity|apply IH; exact N|apply IH; exact N].
Qed.
Lemma ordered_erase_forall : forall V (m : list (K * V)) k (P : K -> Prop),
  Forall P (map fst m) -> Forall P (map fst (ordered_erase k m)).
Proof.
  intros V m. induction m as [|[key v] rest IH]; intros k P H; simpl in *; [constructor|].
  inversion H as [|a l Head Tail]; subst. destruct (cmp k key); simpl; try constructor; auto.
Qed.
Theorem ordered_erase_sorted : forall V (m : list (K * V)) k,
  key_ordered m -> key_ordered (ordered_erase k m).
Proof.
  intros V m. induction m as [|[key v] rest IH]; intros k H; unfold key_ordered in *; simpl in *; [constructor|].
  inversion H as [|a l Sorted All]; subst. destruct (cmp k key); simpl.
  - now apply IH.
  - constructor; [now apply IH|now apply ordered_erase_forall].
  - constructor; [now apply IH|now apply ordered_erase_forall].
Qed.

Record map_state (V : Type) := {
  map_identity : nat; map_next_stamp : nat; map_nodes : list (K * (nat * V))
}.
Arguments map_identity {V} _.
Arguments map_next_stamp {V} _.
Arguments map_nodes {V} _.
Definition map_empty {V} i : map_state V :=
  {| map_identity := i; map_next_stamp := 0; map_nodes := [] |}.
Definition map_value {V} (m : map_state V) k : option V :=
  option_map snd (ordered_find k (map_nodes m)).
Definition map_wf {V} (m : map_state V) := key_ordered (map_nodes m) /\
  Forall (fun e => fst (snd e) < map_next_stamp m) (map_nodes m).
Definition map_write {V} (m : map_state V) k (v : V) : map_state V :=
  match ordered_find k (map_nodes m) with
  | Some (stamp,_) => {| map_identity := map_identity m; map_next_stamp := map_next_stamp m;
                       map_nodes := ordered_put k (stamp,v) (map_nodes m) |}
  | None => {| map_identity := map_identity m; map_next_stamp := S (map_next_stamp m);
              map_nodes := ordered_put k (map_next_stamp m,v) (map_nodes m) |}
  end.
Definition map_try_emplace {V} k (v : V) (failure : option exception_kind)
    : computation (map_state V) bool := fun m =>
  match ordered_find k (map_nodes m) with
  | Some _ => Returned m false
  | None => match failure with Some e => Raised m e | None => Returned (map_write m k v) true end
  end.
Definition map_remove {V} (m : map_state V) k : map_state V :=
  {| map_identity := map_identity m; map_next_stamp := map_next_stamp m;
     map_nodes := ordered_erase k (map_nodes m) |}.

Theorem map_write_value : forall V (m : map_state V) k v,
  map_value (map_write m k v) k = Some v.
Proof.
  intros. unfold map_value, map_write. destruct (ordered_find k (map_nodes m)) as [[stamp old]|];
    simpl; now rewrite ordered_find_put_same.
Qed.
Theorem map_write_other_value : forall V (m : map_state V) k q v,
  q <> k -> map_value (map_write m k v) q = map_value m q.
Proof.
  intros. unfold map_value, map_write. destruct (ordered_find k (map_nodes m)) as [[stamp old]|];
    simpl; now rewrite ordered_find_put_other.
Qed.
Theorem map_remove_value : forall V (m : map_state V) k, map_value (map_remove m k) k = None.
Proof. intros. unfold map_value, map_remove. simpl. now rewrite ordered_find_erase_same. Qed.
Theorem map_remove_other_value : forall V (m : map_state V) k q,
  q <> k -> map_value (map_remove m k) q = map_value m q.
Proof. intros. unfold map_value, map_remove. simpl. now rewrite ordered_find_erase_other. Qed.
Theorem map_try_emplace_existing : forall V (m : map_state V) k v old f,
  map_value m k = Some old -> map_try_emplace k v f m = Returned m false.
Proof.
  intros V m k v old f H. unfold map_try_emplace, map_value in *.
  destruct (ordered_find k (map_nodes m)); [reflexivity|discriminate].
Qed.
Theorem map_try_emplace_exception_unchanged : forall V (m n : map_state V) k v f e,
  map_try_emplace k v f m = Raised n e -> n = m.
Proof.
  intros V m n k v f e E. unfold map_try_emplace in E.
  destruct (ordered_find k (map_nodes m)); [discriminate|]. destruct f; inversion E; reflexivity.
Qed.
Theorem map_write_ordered : forall V (m : map_state V) k v,
  key_ordered (map_nodes m) -> key_ordered (map_nodes (map_write m k v)).
Proof. intros. unfold map_write. destruct (ordered_find k (map_nodes m)) as [[stamp old]|]; simpl; now apply ordered_put_sorted. Qed.
Theorem map_remove_ordered : forall V (m : map_state V) k,
  key_ordered (map_nodes m) -> key_ordered (map_nodes (map_remove m k)).
Proof. intros. simpl. now apply ordered_erase_sorted. Qed.

Record map_reference := { map_ref_owner : nat; map_ref_key : K; map_ref_stamp : nat }.
Definition map_borrow {V} (m : map_state V) k : option map_reference :=
  match ordered_find k (map_nodes m) with
  | Some (stamp,_) => Some {| map_ref_owner := map_identity m; map_ref_key := k; map_ref_stamp := stamp |}
  | None => None end.
Definition map_read_reference {V} (r : map_reference) : computation (map_state V) V := fun m =>
  if map_ref_owner r =? map_identity m then
    match ordered_find (map_ref_key r) (map_nodes m) with
    | Some (stamp,v) => if stamp =? map_ref_stamp r then Returned m v else Undefined
    | None => Undefined end
  else Undefined.
Theorem map_borrow_reads : forall V (m : map_state V) k r v,
  map_borrow m k = Some r -> map_value m k = Some v -> map_read_reference r m = Returned m v.
Proof.
  intros V m k r v B E. unfold map_borrow, map_value in *.
  destruct (ordered_find k (map_nodes m)) as [[stamp old]|] eqn:F; [|discriminate].
  inversion B; subst r. simpl in E. inversion E; subst old.
  unfold map_read_reference. simpl. rewrite Nat.eqb_refl, F, Nat.eqb_refl. reflexivity.
Qed.
Theorem map_erase_invalidates_reference : forall V (m : map_state V) k r,
  map_borrow m k = Some r -> map_read_reference r (map_remove m k) = Undefined.
Proof.
  intros V m k r B. unfold map_borrow in B.
  destruct (ordered_find k (map_nodes m)) as [[stamp old]|]; [|discriminate]. inversion B; subst r.
  unfold map_read_reference, map_remove. simpl. rewrite Nat.eqb_refl, ordered_find_erase_same. reflexivity.
Qed.
Theorem map_insert_keeps_other_reference : forall V (m : map_state V) k q r x y,
  q <> k -> map_borrow m q = Some r -> map_value m q = Some x ->
  map_read_reference r (map_write m k y) = Returned (map_write m k y) x.
Proof.
  intros V m k q r x y N B E. unfold map_borrow, map_value in *.
  destruct (ordered_find q (map_nodes m)) as [[stamp old]|] eqn:F; [|discriminate].
  inversion B; subst r. simpl in E. inversion E; subst old.
  unfold map_read_reference, map_write. destruct (ordered_find k (map_nodes m)) as [[id old]|]; simpl;
    rewrite Nat.eqb_refl, ordered_find_put_other by exact N;
    rewrite F, Nat.eqb_refl; reflexivity.
Qed.

(* Preserve stamps across writes, and never recycle the stamp of an erased
   key. These obligations connect reference validity to the actual node
   lifetime, not merely to the continued presence of the same key. *)
Lemma ordered_find_entry : forall V (m : list (K * V)) k v,
  ordered_find k m = Some v -> In (k,v) m.
Proof.
  intros V m. induction m as [|[key old] m IH]; intros k v E; simpl in E; [discriminate|].
  destruct (cmp k key) eqn:C.
  - apply cmp_eq in C. subst key. inversion E; subst old. left; reflexivity.
  - right. now apply IH.
  - right. now apply IH.
Qed.
Lemma ordered_put_entries : forall V (m : list (K * V)) k v (P : K * V -> Prop),
  Forall P m -> P (k,v) -> Forall P (ordered_put k v m).
Proof.
  intros V m. induction m as [|[key old] m IH]; intros k v P F A; simpl.
  - constructor; [exact A|constructor].
  - inversion F as [|head rest H T]; subst.
    destruct (cmp k key); constructor; auto.
Qed.
Lemma ordered_erase_entries : forall V (m : list (K * V)) k (P : K * V -> Prop),
  Forall P m -> Forall P (ordered_erase k m).
Proof.
  intros V m. induction m as [|[key v] m IH]; intros k P F; simpl; [constructor|].
  inversion F as [|head rest H T]; subst.
  destruct (cmp k key); [now apply IH|constructor; auto|constructor; auto].
Qed.
Theorem map_empty_wf : forall V i, @map_wf V (map_empty i).
Proof. intros. split; constructor. Qed.
Lemma map_lookup_stamp_below : forall V (m : map_state V) k stamp v,
  map_wf m -> ordered_find k (map_nodes m) = Some (stamp,v) -> stamp < map_next_stamp m.
Proof.
  intros V m k stamp v [_ W] E. apply ordered_find_entry in E.
  rewrite Forall_forall in W. exact (W _ E).
Qed.
Theorem map_write_wf : forall V (m : map_state V) k v,
  map_wf m -> map_wf (map_write m k v).
Proof.
  intros V m k v W. split; [apply map_write_ordered; exact (proj1 W)|].
  unfold map_write. destruct (ordered_find k (map_nodes m)) as [[stamp old]|] eqn:E; simpl.
  - apply ordered_put_entries; [exact (proj2 W)|].
    simpl. eapply map_lookup_stamp_below; eauto.
  - apply ordered_put_entries.
    + eapply Forall_impl; [|exact (proj2 W)]. intros [key [stamp value]] H. simpl in *. lia.
    + simpl. lia.
Qed.
Theorem map_remove_wf : forall V (m : map_state V) k,
  map_wf m -> map_wf (map_remove m k).
Proof.
  intros V m k [O S]. split; [now apply map_remove_ordered|].
  unfold map_remove. simpl. now apply ordered_erase_entries.
Qed.
Theorem map_try_emplace_return_wf : forall V (m n : map_state V) k v f inserted,
  map_wf m -> map_try_emplace k v f m = Returned n inserted -> map_wf n.
Proof.
  intros V m n k v f inserted W E. unfold map_try_emplace in E.
  destruct (ordered_find k (map_nodes m)); [inversion E; subst; exact W|].
  destruct f; [discriminate|]. inversion E; subst. now apply map_write_wf.
Qed.
Theorem map_write_keeps_own_reference : forall V (m : map_state V) k r v,
  map_borrow m k = Some r ->
  map_read_reference r (map_write m k v) = Returned (map_write m k v) v.
Proof.
  intros V m k r v B. unfold map_borrow in B.
  destruct (ordered_find k (map_nodes m)) as [[stamp old]|] eqn:E; [|discriminate].
  inversion B; subst r. unfold map_read_reference, map_write. rewrite E. simpl.
  rewrite Nat.eqb_refl, ordered_find_put_same, Nat.eqb_refl. reflexivity.
Qed.
Theorem map_remove_keeps_other_reference : forall V (m : map_state V) k q r x,
  q <> k -> map_borrow m q = Some r -> map_value m q = Some x ->
  map_read_reference r (map_remove m k) = Returned (map_remove m k) x.
Proof.
  intros V m k q r x N B E. unfold map_borrow, map_value in *.
  destruct (ordered_find q (map_nodes m)) as [[stamp old]|] eqn:F; [|discriminate].
  inversion B; subst r. simpl in E. inversion E; subst old.
  unfold map_read_reference, map_remove. simpl.
  rewrite Nat.eqb_refl, ordered_find_erase_other by exact N.
  now rewrite F, Nat.eqb_refl.
Qed.
Theorem map_reinsert_invalidates_old_reference : forall V (m : map_state V) k r v,
  map_wf m -> map_borrow m k = Some r ->
  map_read_reference r (map_write (map_remove m k) k v) = Undefined.
Proof.
  intros V m k r v W B. unfold map_borrow in B.
  destruct (ordered_find k (map_nodes m)) as [[stamp old]|] eqn:E; [|discriminate].
  inversion B; subst r. pose proof (map_lookup_stamp_below _ _ _ _ _ W E) as L.
  unfold map_read_reference, map_write, map_remove. simpl.
  rewrite ordered_find_erase_same. simpl. rewrite Nat.eqb_refl, ordered_find_put_same.
  assert (H : (map_next_stamp m =? stamp) = false) by (apply Nat.eqb_neq; lia).
  now rewrite H.
Qed.
End OrderedMap.
