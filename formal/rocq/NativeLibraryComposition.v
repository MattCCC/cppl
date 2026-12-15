(* Compositions of the container operations already used by native source
   contracts. These are models of admitted operations on nonthrowing values,
   not a claim about arbitrary allocators, element constructors or a vendor
   standard library implementation. *)
From Stdlib Require Import List Bool Arith Lia NArith RelationClasses.
From CppL Require Import NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.
Module NativeLibraryComposition.
Record push_request (A : Type) := PushRequest {
  pushed_value : A;
  chosen_capacity : nat;
  allocation_failure : option exception_kind
}.
Arguments pushed_value {A} _.
Arguments chosen_capacity {A} _.
Arguments allocation_failure {A} _.
Definition push_one {A} (p : push_request A) := vector_push (pushed_value p) (chosen_capacity p) (allocation_failure p).
Fixpoint push_many {A} (ps : list (push_request A)) (v : vector_state A) : outcome (vector_state A) unit :=
  match ps with
  | [] => Returned v tt
  | p::rest => match push_one p v with
    | Returned w _ => push_many rest w
    | Raised w e => Raised w e | Undefined => Undefined | Terminated => Terminated end end.
Theorem push_many_values : forall A (ps : list (push_request A)) v w,
  push_many ps v = Returned w tt -> vector_values w = vector_values v ++ map pushed_value ps.
Proof.
  intros A ps. induction ps as [|p ps IH]; intros v w E; cbn [push_many] in E.
  - inversion E; subst. now rewrite app_nil_r.
  - destruct (push_one p v) as [u []|u e| |] eqn:P; try discriminate.
    apply IH in E. unfold push_one in P. apply vector_push_values in P.
    simpl. rewrite E,P,<-app_assoc. reflexivity.
Qed.
Theorem push_many_wf : forall A (ps : list (push_request A)) v w,
  vector_wf v -> push_many ps v = Returned w tt -> vector_wf w.
Proof.
  intros A ps. induction ps as [|p ps IH]; intros v w V E; cbn [push_many] in E.
  - inversion E; subst; auto.
  - destruct (push_one p v) as [u []|u e| |] eqn:P; try discriminate.
    eapply IH; [|exact E]. unfold push_one in P. eapply vector_push_wf; eauto.
Qed.
Theorem push_many_failure_prefix : forall A (ps : list (push_request A)) v w e,
  push_many ps v = Raised w e -> exists prefix failed suffix,
  ps = prefix ++ failed::suffix /\ vector_values w = vector_values v ++ map pushed_value prefix /\
  allocation_failure failed = Some e.
Proof.
  intros A ps. induction ps as [|p ps IH]; intros v w e E; cbn [push_many] in E; try discriminate.
  destruct (push_one p v) as [u []|u ex| |] eqn:P; try discriminate.
  - destruct (IH u w e E) as [pre [f [s [D [V F]]]]].
    unfold push_one in P. apply vector_push_values in P.
    exists (p::pre),f,s. simpl. rewrite D,V,P,<-app_assoc. auto.
  - inversion E; subst u ex. unfold push_one in P. pose proof P as Q.
    apply vector_push_exception_unchanged in P. subst w. exists [],p,ps.
    simpl. rewrite app_nil_r. repeat split; auto.
    unfold vector_push in Q. destruct (allocation_failure p); [congruence|].
    destruct (vector_size v <? vector_capacity v); [|destruct (S (vector_size v) <=? chosen_capacity p)]; discriminate.
Qed.
Theorem push_many_failure_wf : forall A (ps : list (push_request A)) v w e,
  vector_wf v -> push_many ps v = Raised w e -> vector_wf w.
Proof.
  intros A ps. induction ps as [|p ps IH]; intros v w e V E; cbn [push_many] in E; try discriminate.
  destruct (push_one p v) as [u []|u ex| |] eqn:P; try discriminate.
  - eapply IH; [|exact E]. unfold push_one in P. eapply vector_push_wf; eauto.
  - inversion E; subst. unfold push_one in P. apply vector_push_exception_unchanged in P. congruence.
Qed.
(* A transaction is an explicit abstraction for preparing a new value and
   publishing it on success. It must not be used for arbitrary C++ loops:
   the preceding push_many contract records their partial effects. *)
Definition value_transaction {S A} (operation : S -> outcome S A) s : outcome S A :=
  match operation s with
  | Raised _ e => Raised s e
  | other => other end.
Theorem transaction_exception_unchanged : forall S A (op : S -> outcome S A) s t e,
  value_transaction op s = Raised t e -> t = s.
Proof. intros. unfold value_transaction in H. destruct (op s); congruence. Qed.
Theorem transaction_success_exact : forall S A (op : S -> outcome S A) s t a,
  value_transaction op s = Returned t a <-> op s = Returned t a.
Proof. intros. unfold value_transaction. destruct (op s); split; congruence. Qed.
Theorem transaction_cannot_hide_undefined : forall S A (op : S -> outcome S A) s,
  value_transaction op s = Undefined <-> op s = Undefined.
Proof. intros. unfold value_transaction. destruct (op s); split; congruence. Qed.
Theorem transaction_cannot_hide_termination : forall S A (op : S -> outcome S A) s,
  value_transaction op s = Terminated <-> op s = Terminated.
Proof. intros. unfold value_transaction. destruct (op s); split; congruence. Qed.
Definition prepare_append {A} (ps : list (push_request A)) (v : vector_state A) :=
  value_transaction (push_many ps) v.
Theorem prepare_append_values : forall A (ps : list (push_request A)) v w,
  prepare_append ps v = Returned w tt -> vector_values w = vector_values v ++ map pushed_value ps.
Proof. intros. unfold prepare_append in *. rewrite transaction_success_exact in H. eapply push_many_values; eauto. Qed.
Theorem prepare_append_wf : forall A (ps : list (push_request A)) v w,
  vector_wf v -> prepare_append ps v = Returned w tt -> vector_wf w.
Proof. intros. unfold prepare_append in *. rewrite transaction_success_exact in H0. eapply push_many_wf; eauto. Qed.
Definition vector_content {A} (v : vector_state A) := vector_values v.
Definition content_equal {A} (a b : vector_state A) := vector_content a = vector_content b.
Theorem content_equal_equivalence : forall A, Equivalence (@content_equal A).
Proof. intros A. constructor; unfold Reflexive,Symmetric,Transitive,content_equal; congruence. Qed.
Definition stamp_entry {A} (n : nat) (a : A) := (n,a).
Fixpoint stamp_values {A} (n : nat) (xs : list A) : list (nat*A) :=
  match xs with [] => [] | x::rest => stamp_entry n x :: stamp_values (S n) rest end.
Lemma stamped_length : forall A n (xs : list A), length (stamp_values n xs) = length xs.
Proof. intros A n xs. revert n. induction xs; intros; simpl; auto; f_equal; auto. Qed.
Lemma stamped_values : forall A n (xs : list A), map snd (stamp_values n xs) = xs.
Proof. intros A n xs. revert n. induction xs; intros; simpl; auto; f_equal; auto. Qed.
Lemma stamped_ids : forall A n (xs : list A), map fst (stamp_values n xs) = seq n (length xs).
Proof. intros A n xs. revert n. induction xs; intros; simpl; auto; f_equal; auto. Qed.
Lemma stamped_bounded : forall A n (xs : list A),
  Forall (fun p => fst p < n + length xs) (stamp_values n xs).
Proof.
  intros A n xs. revert n. induction xs as [|x xs IH]; intros n; simpl; constructor.
  - simpl. lia.
  - specialize (IH (S n)). eapply Forall_impl; [|exact IH]. simpl. intros p P. lia.
Qed.
(* A newly allocated buffer has a fresh epoch. Stamp allocation advances
   even when the new payload happens to equal the old payload. *)
Definition publish_buffer {A} (v : vector_state A) (xs : list A) capacity : vector_state A :=
  {| vector_identity := vector_identity v; vector_epoch := S (vector_epoch v);
     vector_capacity := capacity; vector_next_stamp := vector_next_stamp v + length xs;
     vector_entries := stamp_values (vector_next_stamp v) xs |}.
Theorem published_buffer_values : forall A (v : vector_state A) xs capacity,
  vector_values (publish_buffer v xs capacity) = xs.
Proof. intros. apply stamped_values. Qed.
Theorem published_buffer_wf : forall A (v : vector_state A) xs capacity,
  length xs <= capacity -> vector_wf (publish_buffer v xs capacity).
Proof.
  intros. unfold vector_wf,vector_size,publish_buffer. simpl.
  rewrite stamped_length,stamped_ids. repeat split; auto using seq_NoDup,stamped_bounded.
Qed.
Definition replace_buffer {A} (xs : list A) capacity failure (v : vector_state A) :=
  if length xs <=? capacity then
    match failure with Some e => Raised v e | None => Returned (publish_buffer v xs capacity) tt end
  else Undefined.
Theorem replacement_values : forall A (v w : vector_state A) xs capacity failure,
  replace_buffer xs capacity failure v = Returned w tt -> vector_values w = xs /\ vector_wf w.
Proof.
  intros. unfold replace_buffer in H. destruct (length xs <=? capacity) eqn:C; [|discriminate].
  destruct failure; [discriminate|]. inversion H; subst. split; [apply published_buffer_values|].
  apply published_buffer_wf. now apply Nat.leb_le.
Qed.
Theorem replacement_invalidates : forall A (v w : vector_state A) xs capacity failure i r,
  vector_borrow v i = Some r -> replace_buffer xs capacity failure v = Returned w tt ->
  vector_read_reference r w = Undefined.
Proof.
  intros. unfold replace_buffer in H0. destruct (length xs <=? capacity),failure; try discriminate.
  inversion H0; subst. eapply vector_reference_reallocation_invalid; [exact H|simpl; lia].
Qed.
Theorem replacement_exception : forall A (v w : vector_state A) xs capacity failure e,
  replace_buffer xs capacity failure v = Raised w e -> w = v.
Proof. intros. unfold replace_buffer in H. destruct (length xs <=? capacity),failure; congruence. Qed.
(* Restricted string model: code units are bytes and embedded zero bytes
   remain part of the value. C-string termination is an explicit observation. *)
Definition byte := N.
Definition byte_ok (b : byte) := (b < 256)%N.
Definition byte_valid (b : byte) := (b <? 256)%N.
Definition string_state := vector_state byte.
Definition string_values (v : string_state) := vector_values v.
Definition string_wf v := vector_wf v /\ Forall byte_ok (string_values v).
Definition string_length (v : string_state) := vector_size v.
Definition string_empty id : string_state := vector_empty id.
Lemma string_empty_wf : forall id, string_wf (string_empty id).
Proof. intros. split; [apply vector_empty_wf|constructor]. Qed.
Lemma string_length_exact : forall v, string_length v = length (string_values v).
Proof. intros. unfold string_length,string_values,vector_size,vector_values. now rewrite length_map. Qed.
Definition bytes_valid xs := forallb byte_valid xs.
Lemma bytes_valid_sound : forall xs, bytes_valid xs = true -> Forall byte_ok xs.
Proof. intros. apply Forall_forall. intros x I. apply N.ltb_lt. unfold bytes_valid in H. now apply forallb_forall with (x:=x) in H. Qed.
Definition string_assign xs capacity failure (v : string_state) :=
  if bytes_valid xs then replace_buffer xs capacity failure v else Undefined.
Definition string_append xs capacity failure (v : string_state) :=
  string_assign (string_values v ++ xs) capacity failure v.
Definition string_substr v start count :=
  if start <=? string_length v then Some (firstn count (skipn start (string_values v))) else None.
Definition string_at (v : string_state) i := vector_subscript i v.
Theorem string_assign_exact : forall v w xs capacity f,
  string_assign xs capacity f v = Returned w tt -> string_values w = xs /\ string_wf w.
Proof.
  intros. unfold string_assign in H. destruct (bytes_valid xs) eqn:B; [|discriminate].
  apply replacement_values in H as [V W]. split; [exact V|]. split; [exact W|].
  unfold string_values in *. rewrite V. now apply bytes_valid_sound.
Qed.
Theorem string_append_exact : forall v w xs capacity f,
  string_append xs capacity f v = Returned w tt -> string_values w = string_values v ++ xs /\ string_wf w.
Proof. intros. eapply string_assign_exact; eauto. Qed.
Theorem string_append_exception : forall v w xs capacity f e,
  string_append xs capacity f v = Raised w e -> w = v.
Proof.
  intros. unfold string_append,string_assign in H. destruct (bytes_valid (string_values v ++ xs)); [|discriminate].
  eapply replacement_exception; eauto.
Qed.
Theorem string_at_exact : forall v w i x,
  string_at v i = Returned w x -> v = w /\ nth_error (string_values v) i = Some x /\ i < string_length v.
Proof.
  intros. apply vector_subscript_values in H as [-> E]. repeat split; auto.
  rewrite string_length_exact. apply nth_error_Some. unfold string_values. rewrite E. discriminate.
Qed.
Theorem string_substr_exact : forall v start count xs,
  string_substr v start count = Some xs -> start <= string_length v /\
  xs = firstn count (skipn start (string_values v)) /\ length xs = Nat.min count (string_length v - start).
Proof.
  intros. unfold string_substr in H. destruct (start <=? string_length v) eqn:B; [|discriminate].
  inversion H; subst. apply Nat.leb_le in B. repeat split; auto.
  rewrite length_firstn,length_skipn,string_length_exact. reflexivity.
Qed.
Definition terminated_bytes v := string_values v ++ [0%N].
Theorem terminator_at_end : forall v, nth_error (terminated_bytes v) (string_length v) = Some 0%N.
Proof. intros. unfold terminated_bytes. rewrite string_length_exact,nth_error_app2 by lia. now rewrite Nat.sub_diag. Qed.
Theorem terminator_not_in_length : forall v, length (terminated_bytes v) = S (string_length v).
Proof. intros. unfold terminated_bytes. rewrite length_app,string_length_exact. simpl. lia. Qed.
Fixpoint before_zero (xs : list byte) := match xs with
  | [] => [] | x::rest => if N.eqb x 0%N then [] else x::before_zero rest end.
Definition c_string_observation v := before_zero (terminated_bytes v).
Lemma before_zero_prefix : forall xs, exists tail, xs = before_zero xs ++ tail.
Proof.
  induction xs as [|x xs [t E]]; simpl; [exists [];auto|].
  destruct (N.eqb x 0%N); [exists (x::xs);auto|exists t; simpl; congruence].
Qed.
Lemma before_zero_no_zero : forall xs, ~ In 0%N (before_zero xs).
Proof.
  induction xs as [|x xs IH]; simpl; [tauto|]. destruct (N.eqb x 0%N) eqn:B; simpl; [tauto|].
  apply N.eqb_neq in B. intuition congruence.
Qed.
Lemma before_zero_nonzero : forall xs, ~ In 0%N xs -> before_zero (xs ++ [0%N]) = xs.
Proof.
  induction xs as [|x xs IH]; intro H; simpl; [reflexivity|].
  destruct (N.eqb x 0%N) eqn:B; [apply N.eqb_eq in B; subst; exfalso; apply H; left; reflexivity|].
  f_equal. apply IH. intro I. apply H. right. exact I.
Qed.
Theorem c_string_without_embedded_zero : forall v, ~ In 0%N (string_values v) -> c_string_observation v = string_values v.
Proof. intros. apply before_zero_nonzero; assumption. Qed.
End NativeLibraryComposition.
