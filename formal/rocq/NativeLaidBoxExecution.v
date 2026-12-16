(* Connect the existing Box owner semantics to the complete-object layout
   model. Copy construction allocates a fresh token and layout; a move changes
   only the owner slot, not the payload address. Copy assignment constructs
   the replacement while the old destination is still live. The caller's
   proposed allocation must pass the existing disjointness and alignment
   check. This models the restricted source operations, not the host STL's
   implementation or placement policy. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.
Module LaidBoxExecution.

Definition laid_transfer {A} (s : laid_memory A) src dst p : laid_memory A :=
  {| laid_heap := transfer (laid_heap s) src dst p;
     laid_layout := laid_layout s; laid_limit := laid_limit s |}.
Lemma transfer_layout_preserves : forall A (s : laid_memory A) src dst p,
  laid_wf s -> src <> dst -> slots (laid_heap s) src = Some p ->
  slots (laid_heap s) dst = None -> laid_wf (laid_transfer s src dst p).
Proof.
  intros A s src dst p [W Rest] N S D. split.
  - eapply transfer_preserves_wf; eauto.
  - exact Rest.
Qed.
Definition move_construct {A} src dst : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some p,None => if src =? dst then Undefined else Returned (laid_transfer s src dst p) tt
  | _,_ => Undefined end.
Definition move_assign {A} src dst : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some p,Some _ => if src =? dst then Returned s tt
                     else Returned (laid_transfer (laid_drop s dst) src dst p) tt
  | _,_ => Undefined end.
Theorem move_construct_projection : forall A (s t : laid_memory A) src dst,
  move_construct src dst s = Returned t tt -> box_move src dst (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t src dst E. unfold move_construct in E. unfold box_move.
  destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
  destruct (src =? dst); inversion E; reflexivity.
Qed.
Theorem move_assign_projection : forall A (s t : laid_memory A) src dst,
  move_assign src dst s = Returned t tt -> box_move_assign src dst (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t src dst E. unfold move_assign in E. unfold box_move_assign.
  destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
  destruct (src =? dst); inversion E; reflexivity.
Qed.
Theorem move_construct_wf : forall A (s t : laid_memory A) src dst,
  laid_wf s -> move_construct src dst s = Returned t tt -> laid_wf t.
Proof.
  intros A s t src dst W E. unfold move_construct in E.
  destruct (slots (laid_heap s) src) as [p|] eqn:S;
    destruct (slots (laid_heap s) dst) eqn:D; try discriminate.
  destruct (src =? dst) eqn:N; [discriminate|]. apply Nat.eqb_neq in N.
  inversion E; subst t. eapply transfer_layout_preserves; eauto.
Qed.
Theorem move_assign_wf : forall A (s t : laid_memory A) src dst,
  laid_wf s -> move_assign src dst s = Returned t tt -> laid_wf t.
Proof.
  intros A s t src dst W E. unfold move_assign in E.
  destruct (slots (laid_heap s) src) as [p|] eqn:S;
    destruct (slots (laid_heap s) dst) eqn:D; try discriminate.
  destruct (src =? dst) eqn:N; [inversion E; subst; exact W|]. apply Nat.eqb_neq in N.
  inversion E; subst t. apply transfer_layout_preserves.
  - now apply laid_drop_wf.
  - exact N.
  - cbn [laid_drop laid_heap]. now rewrite drop_slot_other.
  - apply drop_slot_same.
Qed.
Theorem move_construct_pointer_stable : forall A (s t : laid_memory A) src dst ptr access,
  move_construct src dst s = Returned t tt ->
  pointer_address t ptr = pointer_address s ptr /\
  (forall x, laid_read ptr access s = Returned s x -> laid_read ptr access t = Returned t x).
Proof.
  intros A s t src dst ptr access E. unfold move_construct in E.
  destruct (slots (laid_heap s) src), (slots (laid_heap s) dst); try discriminate.
  destruct (src =? dst); [discriminate|]. inversion E; subst t.
  split; [reflexivity|]. intros x R. unfold laid_read in *.
  cbn [laid_transfer laid_layout laid_heap transfer cells].
  destruct (laid_layout s (pointer_token ptr)) as [layout|], (cells (laid_heap s) (pointer_token ptr)); try discriminate.
  destruct (complete_accessb layout ptr access); inversion R; reflexivity.
Qed.
Theorem move_assign_source_owner : forall A (s t : laid_memory A) src dst token,
  laid_wf s -> src <> dst -> owns (laid_heap s) src token ->
  move_assign src dst s = Returned t tt ->
  owns (laid_heap t) dst token /\ slots (laid_heap t) src = Some None /\
  laid_layout t token = laid_layout s token /\ cells (laid_heap t) token = cells (laid_heap s) token.
Proof.
  intros A s t src dst token W N O E. pose proof (proj1 W) as H.
  unfold move_assign in E. unfold owns in O. rewrite O in E.
  destruct (slots (laid_heap s) dst) as [p|] eqn:D; [|discriminate].
  assert (B : (src =? dst) = false) by (apply Nat.eqb_neq; exact N). rewrite B in E.
  inversion E; subst t. repeat split.
  - unfold owns. apply transfer_dst.
  - apply transfer_src. exact N.
  - cbn [laid_transfer laid_drop laid_layout]. rewrite D. destruct p as [old|]; [|reflexivity].
    apply update_other. intro Q. subst old. apply N. eapply unique_owner; eauto.
  - cbn [laid_transfer laid_heap transfer cells laid_drop]. apply drop_cell_other with (j := src); auto.
Qed.

Definition copy_construct {A} src dst layout failure : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some None,None => Raised s InvalidBoxFailure
  | Some (Some _),None => match read_owned (laid_heap s) src with
      | Some x => laid_make dst x layout failure s | None => Undefined end
  | _,_ => Undefined end.
(* Copy-assignment's allocation is checked against the entire live pre-state,
   including the destination. The commit destroys only the destination, then
   installs the replacement. Its token is the same fresh token that would
   have been chosen before destruction: drop does not increment next_address. *)
Definition copy_assign {A} src dst layout failure : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) src, slots (laid_heap s) dst with
  | Some p,Some _ => if src =? dst then Returned s tt else
    match p with None => Raised s InvalidBoxFailure
    | Some _ => match read_owned (laid_heap s) src with
      | None => Undefined
      | Some x => match failure with Some ex => Raised s ex
        | None => if layout_fresh s layout then Returned (laid_allocate (laid_drop s dst) dst x layout) tt
                  else Undefined end end end
  | _,_ => Undefined end.
Lemma fresh_after_drop : forall A (s : laid_memory A) dst layout,
  layout_fresh s layout = true -> layout_fresh (laid_drop s dst) layout = true.
Proof.
  intros A s dst layout F. unfold layout_fresh in *.
  apply andb_true_iff in F as [L B].
  apply andb_true_iff. split; [exact L|]. apply forallb_forall. intros token I.
  change (In token (seq 0 (next_address (laid_heap s)))) in I.
  apply forallb_forall with (x:=token) in B; [|exact I].
  destruct (laid_layout (laid_drop s dst) token) as [old|] eqn:O; [|reflexivity].
  apply laid_drop_layout_old in O. now rewrite O in B.
Qed.
Theorem copy_assign_wf : forall A (s t : laid_memory A) src dst layout failure,
  laid_wf s -> copy_assign src dst layout failure s = Returned t tt -> laid_wf t.
Proof.
  intros A s t src dst layout failure W E. unfold copy_assign in E.
  destruct (slots (laid_heap s) src) as [[p|]|], (slots (laid_heap s) dst); try discriminate;
    destruct (src =? dst); try (inversion E; subst; exact W); try discriminate.
  destruct (read_owned (laid_heap s) src) as [x|]; [|discriminate]. destruct failure; [discriminate|].
  destruct (layout_fresh s layout) eqn:F; [|discriminate]. inversion E; subst t.
  apply laid_allocate_wf; [now apply laid_drop_wf|apply drop_slot_same|now apply fresh_after_drop].
Qed.
Theorem copy_construct_wf : forall A (s t : laid_memory A) src dst layout failure,
  laid_wf s -> copy_construct src dst layout failure s = Returned t tt -> laid_wf t.
Proof.
  intros A s t src dst layout failure W E. unfold copy_construct in E.
  destruct (slots (laid_heap s) src) as [[p|]|], (slots (laid_heap s) dst) eqn:D; try discriminate.
  destruct (read_owned (laid_heap s) src) as [x|]; [|discriminate].
  unfold laid_make in E. rewrite D in E. destruct failure; [discriminate|].
  destruct (layout_fresh s layout) eqn:F; [|discriminate]. inversion E; subst t.
  now apply laid_allocate_wf.
Qed.
Theorem copy_assign_failure_atomic : forall A (s t : laid_memory A) src dst layout failure ex,
  copy_assign src dst layout failure s = Raised t ex -> t = s.
Proof.
  intros A s t src dst layout failure ex E. unfold copy_assign in E.
  destruct (slots (laid_heap s) src) as [[p|]|], (slots (laid_heap s) dst); try discriminate;
    destruct (src =? dst); try discriminate; try (inversion E; reflexivity).
  destruct (read_owned (laid_heap s) src); try discriminate. destruct failure;
    try (destruct (layout_fresh s layout); discriminate). inversion E; reflexivity.
Qed.
Theorem copy_construct_failure_atomic : forall A (s t : laid_memory A) src dst layout failure ex,
  copy_construct src dst layout failure s = Raised t ex -> t = s.
Proof.
  intros A s t src dst layout failure ex E. unfold copy_construct in E.
  destruct (slots (laid_heap s) src) as [[p|]|], (slots (laid_heap s) dst) eqn:D; try discriminate;
    try (inversion E; reflexivity).
  destruct (read_owned (laid_heap s) src); try discriminate. unfold laid_make in E. rewrite D in E.
  destruct failure; try (destruct (layout_fresh s layout); discriminate). inversion E; reflexivity.
Qed.
Theorem copy_assign_projection : forall A (s t : laid_memory A) src dst layout failure,
  copy_assign src dst layout failure s = Returned t tt ->
  box_copy_assign src dst failure (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t src dst layout failure E. unfold copy_assign in E. unfold box_copy_assign.
  destruct (slots (laid_heap s) src) as [[p|]|], (slots (laid_heap s) dst); try discriminate;
    destruct (src =? dst); try (inversion E; reflexivity); try discriminate.
  destruct (read_owned (laid_heap s) src); try discriminate. destruct failure; try discriminate.
  destruct (layout_fresh s layout); inversion E; reflexivity.
Qed.
Theorem copy_construct_projection : forall A (s t : laid_memory A) src dst layout failure,
  copy_construct src dst layout failure s = Returned t tt ->
  box_copy src dst failure (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t src dst layout failure E. unfold copy_construct in E. unfold box_copy.
  destruct (slots (laid_heap s) src) as [[p|]|] eqn:S, (slots (laid_heap s) dst) eqn:D; try discriminate.
  destruct (read_owned (laid_heap s) src); try discriminate. eapply laid_make_projection; exact E.
Qed.
Theorem copy_assign_fresh_owner : forall A (s t : laid_memory A) src dst layout failure token,
  laid_wf s -> src <> dst -> owns (laid_heap s) src token ->
  copy_assign src dst layout failure s = Returned t tt ->
  owns (laid_heap t) src token /\ owns (laid_heap t) dst (next_address (laid_heap s)) /\
  token <> next_address (laid_heap s).
Proof.
  intros A s t src dst layout failure token W N O E.
  pose proof (owner_below_next A (laid_heap s) src token (proj1 W) O) as B.
  unfold copy_assign in E. pose proof O as S. unfold owns in S. rewrite S in E.
  destruct (slots (laid_heap s) dst); [|discriminate].
  assert (Ne : (src =? dst) = false) by (apply Nat.eqb_neq; exact N). rewrite Ne in E.
  destruct (read_owned (laid_heap s) src); [|discriminate]. destruct failure; [discriminate|].
  destruct (layout_fresh s layout); [|discriminate]. inversion E; subst t.
  split.
  - cbn [laid_allocate laid_heap]. apply allocate_owner_other; [exact N|].
    unfold owns in *. cbn [laid_drop laid_heap]. now rewrite drop_slot_other.
  - split; [exact (allocate_owns A (drop (laid_heap s) dst) dst _)|lia].
Qed.

(* A history records only completed transitions. Refusal/undefined is not a
   successful step and exceptions have their actual unchanged state. *)
Inductive operation (A : Type) :=
| Make : nat -> A -> object_layout -> allocation_outcome -> operation A
| Copy : nat -> nat -> object_layout -> allocation_outcome -> operation A
| Assign : nat -> nat -> object_layout -> allocation_outcome -> operation A
| Move : nat -> nat -> operation A
| MoveAssign : nat -> nat -> operation A
| Destroy : nat -> operation A
| Store : native_pointer -> object_access -> A -> operation A.
Arguments Make {A} _ _ _ _.
Arguments Copy {A} _ _ _ _.
Arguments Assign {A} _ _ _ _.
Arguments Move {A} _ _.
Arguments MoveAssign {A} _ _.
Arguments Destroy {A} _.
Arguments Store {A} _ _ _.
Definition execute {A} (op : operation A) : computation (laid_memory A) unit :=
  match op with
  | Make i x l f => laid_make i x l f
  | Copy i j l f => copy_construct i j l f
  | Assign i j l f => copy_assign i j l f
  | Move i j => move_construct i j
  | MoveAssign i j => move_assign i j
  | Destroy i => laid_destroy i
  | Store p a x => laid_store p a x end.
Definition completed {A} (s : laid_memory A) op t :=
  execute op s = Returned t tt \/ exists ex, execute op s = Raised t ex.
Inductive history {A} : laid_memory A -> list (operation A) -> laid_memory A -> Prop :=
| HistoryNil : forall s, history s [] s
| HistoryCons : forall s t u op ops, completed s op t -> history t ops u -> history s (op::ops) u.
Theorem completed_wf : forall A (s t : laid_memory A) op,
  laid_wf s -> completed s op t -> laid_wf t.
Proof.
  intros A s t op W [R|[ex E]];
    destruct op as [i x l f|i j l f|i j l f|i j|i j|i|p access x]; cbn [execute] in *.
  - unfold laid_make in R. destruct (slots (laid_heap s) i) eqn:D; [discriminate|].
    destruct f; [discriminate|]. destruct (layout_fresh s l) eqn:F; [|discriminate].
    inversion R; subst t. eapply laid_allocate_wf; eauto.
  - eapply copy_construct_wf; eauto.
  - eapply copy_assign_wf; eauto.
  - eapply move_construct_wf; eauto.
  - eapply move_assign_wf; eauto.
  - unfold laid_destroy in R. destruct (slots (laid_heap s) i); [|discriminate].
    inversion R; subst t. now apply laid_drop_wf.
  - eapply laid_store_wf; eauto.
  - unfold laid_make in E. destruct (slots (laid_heap s) i); [discriminate|].
    destruct f; try (destruct (layout_fresh s l); discriminate). inversion E; subst; exact W.
  - apply copy_construct_failure_atomic in E. now subst t.
  - apply copy_assign_failure_atomic in E. now subst t.
  - unfold move_construct in E. destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
    destruct (i =? j); discriminate.
  - unfold move_assign in E. destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
    destruct (i =? j); discriminate.
  - unfold laid_destroy in E. destruct (slots (laid_heap s) i); discriminate.
  - unfold laid_store in E. destruct (laid_layout s (pointer_token p)) as [layout|], (cells (laid_heap s) (pointer_token p)); try discriminate.
    destruct (complete_accessb layout p access && object_writable layout); discriminate.
Qed.
Theorem history_wf : forall A (s t : laid_memory A) ops,
  history s ops t -> laid_wf s -> laid_wf t.
Proof. intros A s t ops H. induction H; intro W; [exact W|]. apply IHhistory. eapply completed_wf; eauto. Qed.
Theorem empty_history_wf : forall A limit (t : laid_memory A) ops,
  history (laid_empty limit) ops t -> laid_wf t.
Proof. intros. eapply history_wf; [exact H|apply laid_empty_wf]. Qed.
(* Old dead tokens stay dead through arbitrary completed operations, even
   when a future allocation chooses exactly the same numeric base. *)
Definition progresses {A} (s t : laid_memory A) :=
  next_address (laid_heap s) <= next_address (laid_heap t) /\
  forall token, token < next_address (laid_heap s) ->
    laid_layout s token = None -> laid_layout t token = None.
Lemma progresses_refl : forall A (s : laid_memory A), progresses s s.
Proof. intros. split; auto. Qed.
Lemma progresses_trans : forall A (s t u : laid_memory A),
  progresses s t -> progresses t u -> progresses s u.
Proof.
  intros A s t u [B D] [C E]. split; [lia|].
  intros token L N. apply E; [lia|now apply D].
Qed.
Lemma drop_progresses : forall A (s : laid_memory A) i, progresses s (laid_drop s i).
Proof.
  intros. split; [apply Nat.le_refl|]. intros token L N.
  destruct (laid_layout (laid_drop s i) token) eqn:E; [|reflexivity].
  apply laid_drop_layout_old in E. congruence.
Qed.
Lemma allocate_progresses : forall A (s : laid_memory A) i x l,
  progresses s (laid_allocate s i x l).
Proof.
  intros. split; [cbn [laid_allocate laid_heap allocate next_address]; lia|].
  intros token L N. cbn [laid_allocate laid_layout]. rewrite update_other by lia. exact N.
Qed.
Lemma transfer_progresses : forall A (s : laid_memory A) src dst p,
  progresses s (laid_transfer s src dst p).
Proof. intros. split; [apply Nat.le_refl|intros token L N; exact N]. Qed.
Lemma make_progresses : forall A (s t : laid_memory A) i x l f,
  laid_make i x l f s = Returned t tt -> progresses s t.
Proof.
  intros A s t i x l f E. unfold laid_make in E. destruct (slots (laid_heap s) i); [discriminate|].
  destruct f; [discriminate|]. destruct (layout_fresh s l); [|discriminate].
  inversion E; subst. apply allocate_progresses.
Qed.
Lemma copy_progresses : forall A (s t : laid_memory A) i j l f,
  copy_construct i j l f s = Returned t tt -> progresses s t.
Proof.
  intros A s t i j l f E. unfold copy_construct in E.
  destruct (slots (laid_heap s) i) as [[p|]|], (slots (laid_heap s) j); try discriminate.
  destruct (read_owned (laid_heap s) i); [|discriminate]. eapply make_progresses; eauto.
Qed.
Lemma assign_progresses : forall A (s t : laid_memory A) i j l f,
  copy_assign i j l f s = Returned t tt -> progresses s t.
Proof.
  intros A s t i j l f E. unfold copy_assign in E.
  destruct (slots (laid_heap s) i) as [[p|]|], (slots (laid_heap s) j); try discriminate;
    destruct (i =? j); try (inversion E; subst; apply progresses_refl); try discriminate.
  destruct (read_owned (laid_heap s) i); [|discriminate]. destruct f; [discriminate|].
  destruct (layout_fresh s l); [|discriminate]. inversion E; subst.
  eapply progresses_trans; [apply drop_progresses|apply allocate_progresses].
Qed.
Lemma move_progresses : forall A (s t : laid_memory A) i j,
  move_construct i j s = Returned t tt -> progresses s t.
Proof.
  intros A s t i j E. unfold move_construct in E.
  destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
  destruct (i =? j); [discriminate|]. inversion E; subst. apply transfer_progresses.
Qed.
Lemma move_assign_progresses : forall A (s t : laid_memory A) i j,
  move_assign i j s = Returned t tt -> progresses s t.
Proof.
  intros A s t i j E. unfold move_assign in E.
  destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
  destruct (i =? j); inversion E; subst; [apply progresses_refl|].
  eapply progresses_trans; [apply drop_progresses|apply transfer_progresses].
Qed.
Lemma destroy_progresses : forall A (s t : laid_memory A) i,
  laid_destroy i s = Returned t tt -> progresses s t.
Proof.
  intros A s t i E. unfold laid_destroy in E. destruct (slots (laid_heap s) i); [|discriminate].
  inversion E; subst. apply drop_progresses.
Qed.
Lemma store_progresses : forall A (s t : laid_memory A) p a x,
  laid_store p a x s = Returned t tt -> progresses s t.
Proof.
  intros A s t p a x E. unfold laid_store in E.
  destruct (laid_layout s (pointer_token p)) as [l|], (cells (laid_heap s) (pointer_token p)); try discriminate.
  destruct (complete_accessb l p a && object_writable l); [|discriminate].
  inversion E; subst. split; [apply Nat.le_refl|intros token L N; exact N].
Qed.
Lemma raised_unchanged : forall A (s t : laid_memory A) op ex,
  execute op s = Raised t ex -> t = s.
Proof.
  intros A s t op ex E; destruct op as [i x l f|i j l f|i j l f|i j|i j|i|p a x]; cbn [execute] in E.
  - unfold laid_make in E. destruct (slots (laid_heap s) i); [discriminate|].
    destruct f; try (destruct (layout_fresh s l); discriminate). inversion E; reflexivity.
  - eapply copy_construct_failure_atomic; eauto.
  - eapply copy_assign_failure_atomic; eauto.
  - unfold move_construct in E. destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
    destruct (i =? j); discriminate.
  - unfold move_assign in E. destruct (slots (laid_heap s) i), (slots (laid_heap s) j); try discriminate.
    destruct (i =? j); discriminate.
  - unfold laid_destroy in E. destruct (slots (laid_heap s) i); discriminate.
  - unfold laid_store in E. destruct (laid_layout s (pointer_token p)) as [l|], (cells (laid_heap s) (pointer_token p)); try discriminate.
    destruct (complete_accessb l p a && object_writable l); discriminate.
Qed.
Theorem completed_progresses : forall A (s t : laid_memory A) op,
  completed s op t -> progresses s t.
Proof.
  intros A s t op [R|[ex E]].
  - destruct op; cbn [execute] in R;
      eauto using make_progresses,copy_progresses,assign_progresses,move_progresses,
        move_assign_progresses,destroy_progresses,store_progresses.
  - apply raised_unchanged in E. subst. apply progresses_refl.
Qed.
Theorem history_progresses : forall A (s t : laid_memory A) ops,
  history s ops t -> progresses s t.
Proof.
  intros A s t ops H. induction H; [apply progresses_refl|].
  eapply progresses_trans; [eapply completed_progresses; eauto|exact IHhistory].
Qed.
Theorem dropped_layout_absent : forall A (s : laid_memory A) i token,
  owns (laid_heap s) i token -> laid_layout (laid_drop s i) token = None.
Proof. intros. unfold owns in H. cbn [laid_drop laid_layout]. rewrite H. apply update_same. Qed.
Theorem stale_pointer_never_revives : forall A (s t : laid_memory A) i p access ops,
  laid_wf s -> owns (laid_heap s) i (pointer_token p) ->
  history (laid_drop s i) ops t -> laid_read p access t = Undefined.
Proof.
  intros A s t i p access ops W O H.
  pose proof (owner_below_next A (laid_heap s) i (pointer_token p) (proj1 W) O) as B.
  pose proof (dropped_layout_absent A s i (pointer_token p) O) as N.
  apply history_progresses in H as [_ D].
  assert (E : laid_layout t (pointer_token p) = None).
  { apply D; [exact B|exact N]. }
  unfold laid_read. now rewrite E.
Qed.

(* The same temporal guarantee applies to writes, independently of access
   permissions and of the value supplied by the caller. *)
Theorem stale_pointer_store_never_revives : forall A (s t : laid_memory A) i p access (x : A) ops,
  laid_wf s -> owns (laid_heap s) i (pointer_token p) ->
  history (laid_drop s i) ops t -> laid_store p access x t = Undefined.
Proof.
  intros A s t i p access x ops W O H.
  pose proof (owner_below_next A (laid_heap s) i (pointer_token p) (proj1 W) O) as B.
  pose proof (dropped_layout_absent A s i (pointer_token p) O) as N.
  apply history_progresses in H as [_ D].
  assert (E : laid_layout t (pointer_token p) = None).
  { apply D; [exact B|exact N]. }
  unfold laid_store. now rewrite E.
Qed.

(* Expose the persistent absence of a dead token as a reusable invariant,
   rather than restricting clients to one particular pointer operation. *)
Theorem history_dead_token_absent : forall A (s t : laid_memory A) ops token,
  history s ops t -> token < next_address (laid_heap s) ->
  laid_layout s token = None -> laid_layout t token = None.
Proof.
  intros A s t ops token H B N.
  destruct (history_progresses A s t ops H) as [_ D].
  exact (D token B N).
Qed.

Theorem history_next_address_monotone : forall A (s t : laid_memory A) ops,
  history s ops t -> next_address (laid_heap s) <= next_address (laid_heap t).
Proof.
  intros A s t ops H. exact (proj1 (history_progresses A s t ops H)).
Qed.
(* Bind all Box ownership methods to the captured complete header. Stores
   through a returned reference belong to the caller, not to Box itself. *)
Definition box_operation {A} (op : operation A) : bool :=
  match op with Store _ _ _ => false | _ => true end.
Definition execute_header {A} src (op : operation A) (s : laid_memory A) :=
  if admits_box_source src && box_operation op then Some (execute op s) else None.
Theorem header_completed_wf : forall A src (s t : laid_memory A) op,
  laid_wf s ->
  (execute_header src op s = Some (Returned t tt) \/
   exists ex, execute_header src op s = Some (Raised t ex)) ->
  src = box_header /\ laid_wf t /\ progresses s t.
Proof.
  intros A src s t op W E. unfold execute_header in E.
  destruct (admits_box_source src && box_operation op) eqn:B.
  - apply andb_true_iff in B as [S O]. apply admitted_box_source_exact in S.
    assert (C : completed s op t).
    { destruct E as [R|[ex R]]; injection R as R; [left|right; exists ex]; exact R. }
    split; [exact S|]. split; [eapply completed_wf; eauto|eapply completed_progresses; eauto].
  - destruct E as [E|[ex E]]; discriminate.
Qed.
Theorem changed_header_refused : forall A src (op : operation A) s,
  src <> box_header -> execute_header src op s = None.
Proof.
  intros A src op s N. unfold execute_header. destruct (admits_box_source src) eqn:B; [|reflexivity].
  apply admitted_box_source_exact in B. contradiction.
Qed.

(* Concrete allocation/lifetime examples, including exact address reuse.
   The token, not the address, is the identity of a pointer. *)
Definition layout8 : object_layout := {| object_base := 16; object_bytes := 8;
  object_alignment := 8; object_type := 1; object_initialized := true; object_writable := true |}.
Definition layout8_other : object_layout := {| object_base := 24; object_bytes := 8;
  object_alignment := 8; object_type := 1; object_initialized := true; object_writable := true |}.
Definition word_access : object_access := {| access_bytes := 8; access_alignment := 8; access_type := 1 |}.
Definition pointer0 : native_pointer := {| pointer_token := 0; pointer_offset := 0 |}.
Definition pointer1 : native_pointer := {| pointer_token := 1; pointer_offset := 0 |}.
Definition example_empty := @laid_empty nat 64.
Definition example_one := laid_allocate example_empty 0 42 layout8.
Definition example_two := laid_allocate example_one 1 7 layout8_other.
Example move_keeps_address : move_construct 0 2 example_one =
  Returned (laid_transfer example_one 0 2 (Some 0)) tt /\
  pointer_address (laid_transfer example_one 0 2 (Some 0)) pointer0 = Some 16.
Proof. split; reflexivity. Qed.
Example overlap_copy_refused : copy_construct 0 2 layout8 None example_one = Undefined.
Proof. reflexivity. Qed.
Example assignment_checks_old_destination : copy_assign 0 1 layout8_other None example_two = Undefined.
Proof. reflexivity. Qed.
Example assignment_exception_atomic : copy_assign 0 1 layout8 (Some AllocationFailure) example_two =
  Raised example_two AllocationFailure.
Proof. reflexivity. Qed.
Definition example_reused := laid_allocate (laid_drop example_one 0) 0 13 layout8.
Example same_address_new_token : pointer_address example_reused pointer1 = Some 16 /\
  laid_read pointer0 word_access example_reused = Undefined /\
  laid_read pointer1 word_access example_reused = Returned example_reused 13.
Proof. repeat split; reflexivity. Qed.
Example source_store_not_box_method : execute_header box_header (Store pointer0 word_access 7) example_one = None.
Proof. reflexivity. Qed.
End LaidBoxExecution.
