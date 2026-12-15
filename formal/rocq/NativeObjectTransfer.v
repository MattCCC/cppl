(* Layout-preserving operations on the owning Box fragment. Moving an owner
   is not moving the pointee, and copying a payload is not a general C++ copy
   constructor. Nontrivial payload copies need their own operational model. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeMemoryOperations NativeStatementSimulation.
Import ListNotations.

Module ObjectTransfer.
Section Transfer.
Context {A : Type}.
Local Abbreviation heap := (laid_memory A).

Definition reowner (s : heap) src dst p : heap :=
  {| laid_heap := transfer (laid_heap s) src dst p;
     laid_layout := laid_layout s; laid_limit := laid_limit s |}.

Lemma reowner_wf : forall s src dst p,
  laid_wf s -> src <> dst -> slots (laid_heap s) src = Some p ->
  slots (laid_heap s) dst = None -> laid_wf (reowner s src dst p).
Proof.
  intros s src dst p [W Rest] N S D. split.
  - cbn [reowner laid_heap]. now apply transfer_preserves_wf.
  - exact Rest.
Qed.
Lemma reowner_read : forall s src dst p ptr access,
  laid_read ptr access (reowner s src dst p) =
  NativeStatementSimulation.project_outcome (fun _ => reowner s src dst p)
    (laid_read ptr access s).
Proof.
  intros. unfold laid_read. cbn [reowner laid_heap laid_layout transfer cells].
  destruct (laid_layout s (pointer_token ptr)) as [l|];
  destruct (cells (laid_heap s) (pointer_token ptr)) as [v|]; try reflexivity.
  destruct (complete_accessb l ptr access); reflexivity.
Qed.

Definition move_construct src dst : computation heap unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some p, None => if Nat.eqb src dst then Undefined
                   else Returned (reowner s src dst p) tt
  | _, _ => Undefined end.
Definition move_assign src dst : computation heap unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some p, Some _ => if Nat.eqb src dst then Returned s tt
                     else Returned (reowner (laid_drop s dst) src dst p) tt
  | _, _ => Undefined end.

Definition project {B} (o : outcome heap B) : outcome (memory A) B :=
  NativeStatementSimulation.project_outcome laid_heap o.

Theorem move_construct_projection : forall src dst s,
  project (move_construct src dst s) = box_move src dst (laid_heap s).
Proof.
  intros. unfold move_construct, box_move, project.
  destruct (slots (laid_heap s) src); destruct (slots (laid_heap s) dst);
    try reflexivity. destruct (Nat.eqb src dst); reflexivity.
Qed.
Theorem move_assign_projection : forall src dst s,
  project (move_assign src dst s) = box_move_assign src dst (laid_heap s).
Proof.
  intros. unfold move_assign, box_move_assign, project.
  destruct (slots (laid_heap s) src); destruct (slots (laid_heap s) dst);
    try reflexivity. destruct (Nat.eqb src dst); reflexivity.
Qed.
Lemma move_construct_exact : forall src dst s t,
  move_construct src dst s = Returned t tt -> exists p,
    slots (laid_heap s) src = Some p /\ slots (laid_heap s) dst = None /\
    src <> dst /\ t = reowner s src dst p.
Proof.
  intros src dst s t E. unfold move_construct in E.
  destruct (slots (laid_heap s) src) as [p|] eqn:S;
    destruct (slots (laid_heap s) dst) eqn:D; try discriminate.
  destruct (Nat.eqb src dst) eqn:N; [discriminate|].
  apply Nat.eqb_neq in N. inversion E; subst t. exists p. auto.
Qed.
Theorem move_construct_wf : forall src dst s t,
  laid_wf s -> move_construct src dst s = Returned t tt -> laid_wf t.
Proof.
  intros src dst s t W E. apply move_construct_exact in E as [p [S [D [N ->]]]].
  now apply reowner_wf.
Qed.
Theorem move_construct_values : forall src dst s t,
  move_construct src dst s = Returned t tt ->
  read_owned (laid_heap t) dst = read_owned (laid_heap s) src /\
  slots (laid_heap t) src = Some None /\ laid_layout t = laid_layout s /\
  cells (laid_heap t) = cells (laid_heap s) /\
  next_address (laid_heap t) = next_address (laid_heap s).
Proof.
  intros src dst s t E. apply move_construct_exact in E as [p [S [_ [N ->]]]].
  split; [now apply transfer_reads|]. split; [now apply transfer_src|].
  repeat split; reflexivity.
Qed.
Theorem move_construct_keeps_pointer : forall src dst s t ptr access v,
  move_construct src dst s = Returned t tt -> laid_read ptr access s = Returned s v ->
  laid_read ptr access t = Returned t v.
Proof.
  intros src dst s t ptr access v E R.
  apply move_construct_exact in E as [p [_ [_ [_ ->]]]].
  rewrite reowner_read, R. reflexivity.
Qed.
Theorem move_assign_self : forall s i p,
  slots (laid_heap s) i = Some p -> move_assign i i s = Returned s tt.
Proof. intros. unfold move_assign. now rewrite H, Nat.eqb_refl. Qed.
Lemma move_assign_distinct_exact : forall src dst s t,
  src <> dst -> move_assign src dst s = Returned t tt -> exists p q,
  slots (laid_heap s) src = Some p /\ slots (laid_heap s) dst = Some q /\
  t = reowner (laid_drop s dst) src dst p.
Proof.
  intros src dst s t N E. unfold move_assign in E.
  destruct (slots (laid_heap s) src) as [p|] eqn:S;
    destruct (slots (laid_heap s) dst) as [q|] eqn:D; try discriminate.
  apply Nat.eqb_neq in N. rewrite N in E. inversion E; subst t. eauto.
Qed.
Theorem move_assign_wf : forall src dst s t,
  laid_wf s -> move_assign src dst s = Returned t tt -> laid_wf t.
Proof.
  intros src dst s t W E. destruct (Nat.eq_dec src dst) as [Same|N].
  - subst dst. unfold move_assign in E. destruct (slots (laid_heap s) src);
      try discriminate. rewrite Nat.eqb_refl in E. inversion E; subst; exact W.
  - apply (move_assign_distinct_exact _ _ _ _ N) in E as [p [q [S [D ->]]]].
    apply reowner_wf; [now apply laid_drop_wf|exact N|change (slots (drop (laid_heap s) dst) src = Some p); now rewrite drop_slot_other|apply drop_slot_same].
Qed.
Theorem move_assign_values : forall src dst s t,
  laid_wf s -> src <> dst -> move_assign src dst s = Returned t tt ->
  read_owned (laid_heap t) dst = read_owned (laid_heap s) src /\
  read_owned (laid_heap t) src = None.
Proof.
  intros src dst s t W N E. pose proof (move_assign_projection src dst s) as P.
  rewrite E in P. cbn [project NativeStatementSimulation.project_outcome] in P.
  symmetry in P. eapply box_move_assign_value; [exact (proj1 W)|exact N|exact P].
Qed.
Theorem move_assign_invalidates_old_destination : forall src dst s t ptr access,
  src <> dst -> owns (laid_heap s) dst (pointer_token ptr) ->
  move_assign src dst s = Returned t tt -> laid_read ptr access t = Undefined.
Proof.
  intros src dst s t ptr access N O E.
  apply (move_assign_distinct_exact _ _ _ _ N) in E as [p [q [_ [_ ->]]]].
  rewrite reowner_read. rewrite (laid_read_after_destroy_undefined _ _ _ _ _ O). reflexivity.
Qed.

(* Copying a plain value allocates a distinct pointee. Failure leaves the
   source and all previous owners intact. This is the Box payload fragment;
   a recursively owning payload uses NativeRecursiveValue.deep_copy instead. *)
Definition copy_construct src dst layout failure : computation heap unit := fun s =>
  match read_owned (laid_heap s) src with
  | Some v => laid_make dst v layout failure s
  | None => Undefined end.
Lemma copy_construct_exact : forall src dst l f s t,
  copy_construct src dst l f s = Returned t tt -> exists v,
    read_owned (laid_heap s) src = Some v /\ slots (laid_heap s) dst = None /\
    f = None /\ layout_fresh s l = true /\ t = laid_allocate s dst v l.
Proof.
  intros src dst l f s t E. unfold copy_construct, laid_make in E.
  destruct (read_owned (laid_heap s) src) as [v|] eqn:R; [|discriminate].
  destruct (slots (laid_heap s) dst) eqn:D; [discriminate|].
  destruct f; [discriminate|]. destruct (layout_fresh s l) eqn:L; [|discriminate].
  inversion E; subst t. exists v. repeat split; auto.
Qed.
Theorem copy_construct_wf : forall src dst l f s t,
  laid_wf s -> copy_construct src dst l f s = Returned t tt -> laid_wf t.
Proof.
  intros src dst l f s t W E. apply copy_construct_exact in E as [v [_ [D [_ [L ->]]]]].
  now apply laid_allocate_wf.
Qed.
Theorem copy_construct_values : forall src dst l f s t,
  laid_wf s -> copy_construct src dst l f s = Returned t tt ->
  read_owned (laid_heap t) dst = read_owned (laid_heap s) src /\
  read_owned (laid_heap t) src = read_owned (laid_heap s) src.
Proof.
  intros src dst l f s t W E. apply copy_construct_exact in E as [v [R [D [_ [_ ->]]]]].
  assert (N : src <> dst).
  { intro Eq. subst src. unfold read_owned in R. rewrite D in R. discriminate. }
  cbn [laid_allocate laid_heap]. split.
  - rewrite allocate_reads. symmetry. exact R.
  - apply allocate_preserves_other_value; [exact (proj1 W)|exact N].
Qed.
Theorem copy_construct_fresh_owner : forall src dst l f s t a,
  laid_wf s -> owns (laid_heap s) src a ->
  copy_construct src dst l f s = Returned t tt ->
  exists b, a <> b /\ owns (laid_heap t) src a /\ owns (laid_heap t) dst b.
Proof.
  intros src dst l f s t a W O E.
  apply copy_construct_exact in E as [v [R [D [_ [_ ->]]]]].
  assert (N : src <> dst).
  { intro Eq. subst src. unfold owns in O. congruence. }
  exists (next_address (laid_heap s)). split.
  - pose proof (owner_below_next A (laid_heap s) src a (proj1 W) O). lia.
  - cbn [laid_allocate laid_heap]. split.
    + apply (proj2 (allocate_owner_other A (laid_heap s) dst src a v N)). exact O.
    + apply allocate_owns.
Qed.
Theorem copy_construct_exception_unchanged : forall src dst l f s t ex,
  copy_construct src dst l f s = Raised t ex -> t = s /\ f = Some ex.
Proof.
  intros src dst l f s t ex E. unfold copy_construct, laid_make in E.
  destruct (read_owned (laid_heap s) src); [|discriminate].
  destruct (slots (laid_heap s) dst); [discriminate|].
  destruct f; [inversion E; auto|]. destruct (layout_fresh s l); discriminate.
Qed.

(* The strong exception guarantee for copy assignment is obtained by not
   committing the replacement until allocation/copy succeeds. The layout of
   the new allocation is checked against the heap with the old owner removed;
   a failed layout check is not a successful assignment. *)
Definition copy_assign src dst layout failure : computation heap unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some _, Some _ =>
      if Nat.eqb src dst then Returned s tt else
      match read_owned (laid_heap s) src with
      | None => Undefined
      | Some v => match failure with
        | Some ex => Raised s ex
        | None => let dropped := laid_drop s dst in
            if layout_fresh dropped layout then Returned (laid_allocate dropped dst v layout) tt
            else Undefined end end
  | _, _ => Undefined end.
Lemma copy_assign_distinct_exact : forall src dst l f s t,
  src <> dst -> copy_assign src dst l f s = Returned t tt -> exists v p q,
    slots (laid_heap s) src = Some p /\ slots (laid_heap s) dst = Some q /\
    read_owned (laid_heap s) src = Some v /\ f = None /\
    layout_fresh (laid_drop s dst) l = true /\ t = laid_allocate (laid_drop s dst) dst v l.
Proof.
  intros src dst l f s t N E. unfold copy_assign in E.
  destruct (slots (laid_heap s) src) as [p|] eqn:S;
    destruct (slots (laid_heap s) dst) as [q|] eqn:D; try discriminate.
  apply Nat.eqb_neq in N. rewrite N in E.
  destruct (read_owned (laid_heap s) src) as [v|] eqn:R; [|discriminate].
  destruct f; [discriminate|]. destruct (layout_fresh (laid_drop s dst) l) eqn:L; [|discriminate].
  inversion E; subst t. exists v,p,q. repeat split; auto.
Qed.
Theorem copy_assign_self : forall s i p l f,
  slots (laid_heap s) i = Some p -> copy_assign i i l f s = Returned s tt.
Proof. intros. unfold copy_assign. now rewrite H, Nat.eqb_refl. Qed.
Theorem copy_assign_exception_unchanged : forall src dst l f s t ex,
  copy_assign src dst l f s = Raised t ex -> t = s /\ f = Some ex.
Proof.
  intros src dst l f s t ex E. unfold copy_assign in E.
  destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
  destruct (Nat.eqb src dst); [discriminate|]. destruct (read_owned (laid_heap s) src); [|discriminate].
  destruct f; [inversion E; auto|]. destruct (layout_fresh (laid_drop s dst) l); discriminate.
Qed.
Theorem copy_assign_wf : forall src dst l f s t,
  laid_wf s -> copy_assign src dst l f s = Returned t tt -> laid_wf t.
Proof.
  intros src dst l f s t W E. destruct (Nat.eq_dec src dst) as [Same|N].
  - subst dst. unfold copy_assign in E. destruct (slots (laid_heap s) src); try discriminate.
    rewrite Nat.eqb_refl in E. inversion E; subst. exact W.
  - apply (copy_assign_distinct_exact _ _ _ _ _ _ N) in E as [v [p [q [_ [_ [_ [_ [L ->]]]]]]]].
    apply laid_allocate_wf; [now apply laid_drop_wf|apply drop_slot_same|exact L].
Qed.
Theorem copy_assign_values : forall src dst l f s t,
  laid_wf s -> copy_assign src dst l f s = Returned t tt ->
  read_owned (laid_heap t) dst = read_owned (laid_heap s) src /\
  read_owned (laid_heap t) src = read_owned (laid_heap s) src.
Proof.
  intros src dst l f s t W E. destruct (Nat.eq_dec src dst) as [Same|N].
  - subst dst. unfold copy_assign in E. destruct (slots (laid_heap s) src); try discriminate.
    rewrite Nat.eqb_refl in E. inversion E; subst. auto.
  - apply (copy_assign_distinct_exact _ _ _ _ _ _ N) in E as [v [p [q [_ [_ [R [_ [_ ->]]]]]]]].
    cbn [laid_allocate laid_heap laid_drop]. split.
    + rewrite allocate_reads. symmetry. exact R.
    + rewrite allocate_preserves_other_value by (first [apply drop_preserves_wf; exact (proj1 W)|exact N]).
      apply drop_preserves_other_value; [exact (proj1 W)|exact N].
Qed.
Theorem copy_assign_replaces_token : forall src dst l f s t ptr access,
  laid_wf s -> src <> dst -> owns (laid_heap s) dst (pointer_token ptr) ->
  copy_assign src dst l f s = Returned t tt -> laid_read ptr access t = Undefined.
Proof.
  intros src dst l f s t ptr access W N Own E.
  apply (copy_assign_distinct_exact _ _ _ _ _ _ N) in E as [v [p [q [_ [_ [_ [_ [_ ->]]]]]]]].
  assert (Different : pointer_token ptr <> next_address (laid_heap (laid_drop s dst))).
  { cbn [laid_drop laid_heap drop next_address].
    pose proof (owner_below_next A (laid_heap s) dst (pointer_token ptr) (proj1 W) Own). lia. }
  assert (Dead : laid_layout (laid_drop s dst) (pointer_token ptr) = None).
  { unfold laid_drop. cbn [laid_layout]. unfold owns in Own. rewrite Own. apply update_same. }
  unfold laid_read. cbn [laid_allocate laid_layout]. rewrite update_other by exact Different.
  rewrite Dead. reflexivity.
Qed.
(* Only completed operations are projected. A failed physical-layout check
   must not turn into a successful logical operation. *)
Theorem copy_construct_success_projection : forall src dst l f s t,
  copy_construct src dst l f s = Returned t tt ->
  box_copy src dst f (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros src dst l f s t E. apply copy_construct_exact in E as [v [R [D [F [_ ->]]]]].
  unfold box_copy, box_make. rewrite R,D,F. reflexivity.
Qed.
Theorem copy_assign_success_projection : forall src dst l f s t,
  copy_assign src dst l f s = Returned t tt ->
  box_copy_assign src dst f (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros src dst l f s t E. destruct (Nat.eq_dec src dst) as [Same|N].
  - subst dst. unfold copy_assign in E. destruct (slots (laid_heap s) src) as [p|] eqn:O; try discriminate.
    rewrite Nat.eqb_refl in E. inversion E; subst. apply NativeOwnedStorage.copy_assign_self with (p:=p). exact O.
  - apply (copy_assign_distinct_exact _ _ _ _ _ _ N) in E as [v [p [q [S [D [R [F [_ ->]]]]]]]].
    unfold box_copy_assign. apply Nat.eqb_neq in N. rewrite S,D,N,R,F. reflexivity.
Qed.

(* This is the operation algebra consumed by statement execution. Extend the
   existing memory leaves instead of introducing a second state or heap. *)
Inductive operation :=
| Memory : @MemoryOperations.operation A -> operation
| CopyConstruct : nat -> nat -> object_layout -> option exception_kind -> operation
| CopyAssign : nat -> nat -> object_layout -> option exception_kind -> operation
| MoveConstruct : nat -> nat -> operation
| MoveAssign : nat -> nat -> operation.
Definition execute (op : operation) : computation heap unit :=
  match op with
  | Memory m => MemoryOperations.action m
  | CopyConstruct src dst l f => copy_construct src dst l f
  | CopyAssign src dst l f => copy_assign src dst l f
  | MoveConstruct src dst => move_construct src dst
  | MoveAssign src dst => move_assign src dst end.
Theorem execute_returned_wf : forall op s t,
  laid_wf s -> execute op s = Returned t tt -> laid_wf t.
Proof.
  intros op s t W E. destruct op as [o|src dst l f|src dst l f|src dst|src dst]; cbn [execute] in E.
  - pose proof (MemoryOperations.action_preserves_memory s o W) as P.
    rewrite E in P. exact P.
  - eapply copy_construct_wf; eauto.
  - eapply copy_assign_wf; eauto.
  - eapply move_construct_wf; eauto.
  - eapply move_assign_wf; eauto.
Qed.
Theorem execute_raised_wf : forall op s t ex,
  laid_wf s -> execute op s = Raised t ex -> laid_wf t.
Proof.
  intros op s t ex W E. destruct op as [o|src dst l f|src dst l f|src dst|src dst]; cbn [execute] in E.
  - pose proof (MemoryOperations.action_preserves_memory s o W) as P.
    rewrite E in P. exact P.
  - apply copy_construct_exception_unchanged in E as [-> _]. exact W.
  - apply copy_assign_exception_unchanged in E as [-> _]. exact W.
  - unfold move_construct in E. destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
    destruct (Nat.eqb src dst); discriminate.
  - unfold move_assign in E. destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
    destruct (Nat.eqb src dst); discriminate.
Qed.
Theorem execute_preserves_memory : forall op s,
  laid_wf s -> MemoryOperations.preserves_memory (execute op s).
Proof.
  intros op s W. destruct (execute op s) as [t []|t ex| |] eqn:E; cbn [MemoryOperations.preserves_memory];
    try exact I; eauto using execute_returned_wf, execute_raised_wf.
Qed.
End Transfer.
End ObjectTransfer.
