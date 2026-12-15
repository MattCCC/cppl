(* Operational composition over the existing complete-object memory model.
   Pointer tokens retain provenance. A checked read/write is not a byte cast,
   and this interface does not silently allow subobject accesses. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeStatementExecution NativeStatementSimulation.
Import ListNotations.

Module MemoryOperations.
Section Operations.
Context {A : Type}.
Inductive operation :=
| Make : nat -> A -> object_layout -> option exception_kind -> operation
| Destroy : nat -> operation
| Store : native_pointer -> object_access -> A -> operation.
Record read_request := {
  read_pointer : native_pointer;
  read_access : object_access
}.
Definition action (op : operation) : computation (laid_memory A) unit :=
  match op with
  | Make slot value layout failure => laid_make slot value layout failure
  | Destroy slot => laid_destroy slot
  | Store ptr access value => laid_store ptr access value
  end.
Definition read (r : read_request) : computation (laid_memory A) A :=
  laid_read (read_pointer r) (read_access r).
Definition valid_read (s : laid_memory A) (p : native_pointer) (a : object_access) : bool :=
  match laid_layout s (pointer_token p), cells (laid_heap s) (pointer_token p) with
  | Some l, Some _ => complete_accessb l p a
  | _, _ => false
  end.
Definition valid_write (s : laid_memory A) (p : native_pointer) (a : object_access) : bool :=
  match laid_layout s (pointer_token p), cells (laid_heap s) (pointer_token p) with
  | Some l, Some _ => complete_accessb l p a && object_writable l
  | _, _ => false
  end.
Definition ready (s : laid_memory A) (op : operation) : bool :=
  match op with
  | Make slot _ layout failure =>
      match slots (laid_heap s) slot with
      | Some _ => false
      | None => match failure with Some _ => true | None => layout_fresh s layout end
      end
  | Destroy slot => match slots (laid_heap s) slot with Some _ => true | None => false end
  | Store p a _ => valid_write s p a
  end.
Definition safe_result {B} (o : outcome (laid_memory A) B) : Prop :=
  match o with
  | Returned s _ | Raised s _ => laid_wf s
  | Undefined => False
  | Terminated => True
  end.
Definition preserves_memory {B} (o : outcome (laid_memory A) B) : Prop :=
  match o with
  | Returned s _ | Raised s _ => laid_wf s
  | Undefined | Terminated => True
  end.

Theorem read_guard_exact : forall s p a,
  valid_read s p a = true <-> exists v, laid_read p a s = Returned s v.
Proof.
  intros s p a. unfold valid_read, laid_read.
  destruct (laid_layout s (pointer_token p)) as [l|];
    destruct (cells (laid_heap s) (pointer_token p)) as [x|];
    try (split; [discriminate|intros [v E]; discriminate]).
  destruct (complete_accessb l p a); split; intros H;
    try reflexivity; try discriminate; try (exists x; reflexivity).
  destruct H as [v E]. discriminate.
Qed.
Theorem write_guard_exact : forall s p a v,
  valid_write s p a = true <-> exists t, laid_store p a v s = Returned t tt.
Proof.
  intros s p a v. unfold valid_write, laid_store.
  destruct (laid_layout s (pointer_token p)) as [l|];
    destruct (cells (laid_heap s) (pointer_token p)) as [x|];
    try (split; [discriminate|intros [t E]; discriminate]).
  destruct (complete_accessb l p a && object_writable l); split; intros H;
    try reflexivity; try discriminate; try (eexists; reflexivity).
  destruct H as [t E]. discriminate.
Qed.
Theorem action_ready_exact : forall s op,
  ready s op = true <-> action op s <> Undefined.
Proof.
  intros s [slot v l failure|slot|p a v]; unfold ready, action.
  - unfold laid_make. destruct (slots (laid_heap s) slot) as [old|];
      [split; [discriminate|intro H; exfalso; apply H; reflexivity]|].
    destruct failure as [ex|]; [split; [congruence|reflexivity]|].
    destruct (layout_fresh s l); split; try congruence.
  - unfold laid_destroy. destruct (slots (laid_heap s) slot); split; congruence.
  - unfold valid_write, laid_store.
    destruct (laid_layout s (pointer_token p)) as [l|]; destruct (cells (laid_heap s) (pointer_token p)) as [old|];
      try (split; congruence).
    destruct (complete_accessb l p a && object_writable l); split; congruence.
Qed.
Theorem action_preserves_memory : forall s op,
  laid_wf s -> preserves_memory (action op s).
Proof.
  intros s [slot v l failure|slot|p a v] W; cbn [action].
  - unfold laid_make. destruct (slots (laid_heap s) slot) eqn:S; [exact I|].
    destruct failure; [exact W|]. destruct (layout_fresh s l) eqn:F; [|exact I].
    cbn [preserves_memory]. now apply laid_allocate_wf.
  - unfold laid_destroy. destruct (slots (laid_heap s) slot); [|exact I].
    cbn [preserves_memory]. now apply laid_drop_wf.
  - destruct (laid_store p a v s) as [t []|t e| |] eqn:E; try exact I.
    + cbn [preserves_memory]. eapply laid_store_wf; eauto.
    + unfold laid_store in E.
      destruct (laid_layout s (pointer_token p)) as [l|]; destruct (cells (laid_heap s) (pointer_token p)) as [old|];
        try discriminate. destruct (complete_accessb l p a && object_writable l); discriminate.
Qed.
Theorem ready_action_safe : forall s op,
  laid_wf s -> ready s op = true -> safe_result (action op s).
Proof.
  intros s op W R. apply action_ready_exact in R.
  pose proof (action_preserves_memory s op W) as P.
  destruct (action op s); cbn in *; try exact P; try exact I.
  exfalso. apply R. reflexivity.
Qed.
Theorem read_safe : forall s p a,
  laid_wf s -> valid_read s p a = true -> safe_result (laid_read p a s).
Proof.
  intros s p a W R. apply read_guard_exact in R as [v E]. rewrite E. exact W.
Qed.
Theorem write_preserves_layout : forall (s : laid_memory A) t p a v,
  laid_store p a v s = Returned t tt ->
  laid_layout t = laid_layout s /\ laid_limit t = laid_limit s /\
  slots (laid_heap t) = slots (laid_heap s) /\
  next_address (laid_heap t) = next_address (laid_heap s).
Proof.
  intros s t p a v E. unfold laid_store in E.
  destruct (laid_layout s (pointer_token p)) as [l|]; destruct (cells (laid_heap s) (pointer_token p)) as [old|];
    try discriminate. destruct (complete_accessb l p a && object_writable l); try discriminate.
  inversion E; subst t. repeat split; reflexivity.
Qed.
Theorem store_read_same : forall (s : laid_memory A) t p a v,
  laid_store p a v s = Returned t tt -> laid_read p a t = Returned t v.
Proof.
  intros s t p a v E. unfold laid_store in E.
  destruct (laid_layout s (pointer_token p)) as [l|] eqn:L; [|discriminate].
  destruct (cells (laid_heap s) (pointer_token p)) as [old|] eqn:Old; [|discriminate].
  destruct (complete_accessb l p a && object_writable l) eqn:B; [|discriminate].
  apply andb_true_iff in B as [Access _]. inversion E; subst t.
  unfold laid_read. cbn [laid_heap laid_layout replace_live cells].
  rewrite L, update_same, Access. reflexivity.
Qed.
Theorem store_read_other : forall (s : laid_memory A) t p a v q b x,
  laid_store p a v s = Returned t tt -> pointer_token q <> pointer_token p ->
  laid_read q b s = Returned s x -> laid_read q b t = Returned t x.
Proof.
  intros s t p a v q b x Store Distinct Read.
  apply laid_read_exact in Read as [_ [l [Layout [Value Access]]]].
  destruct (write_preserves_layout _ _ _ _ _ Store) as [Same _].
  unfold laid_read. rewrite Same, Layout, (laid_store_preserves_other _ _ _ _ _ _ _ Store Distinct), Value.
  apply complete_accessb_exact in Access. now rewrite Access.
Qed.

(* Cleanup runs in reverse construction order. No exception is caught as a
   successful result, and a second exception follows the native scope algebra. *)
Fixpoint cleanup (constructed : list nat) : computation (laid_memory A) unit :=
  match constructed with
  | [] => pure tt
  | slot :: rest => bind (laid_destroy slot) (fun _ => cleanup rest)
  end.
Definition live_slot (s : laid_memory A) (slot : nat) : Prop :=
  exists owned, slots (laid_heap s) slot = Some owned.
Definition unique_cleanup (s : laid_memory A) (constructed : list nat) :=
  NoDup constructed /\ Forall (live_slot s) constructed.
Lemma cleanup_preserves_memory : forall constructed s,
  laid_wf s -> preserves_memory (cleanup constructed s).
Proof.
  induction constructed as [|i rest IH]; intros s W; cbn [cleanup pure bind].
  - exact W.
  - unfold bind, laid_destroy. destruct (slots (laid_heap s) i); [|exact I].
    apply IH. now apply laid_drop_wf.
Qed.
Lemma cleanup_empty : forall s, cleanup [] s = Returned s tt.
Proof. reflexivity. Qed.
Lemma cleanup_next : forall i rest s,
  live_slot s i -> cleanup (i::rest) s = cleanup rest (laid_drop s i).
Proof. intros i rest s [owned O]. cbn [cleanup]. unfold bind, laid_destroy. now rewrite O. Qed.
Theorem cleanup_unwind : forall (B : Type) (body : computation (laid_memory A) B)
  constructed s t u ex,
  body s = Raised t ex -> cleanup constructed t = Returned u tt ->
  scoped body (cleanup constructed) s = Raised u ex.
Proof. intros. eapply unwind_runs_destructor; eauto. Qed.
Theorem cleanup_normal : forall (B : Type) (body : computation (laid_memory A) B)
  constructed s t u v,
  body s = Returned t v -> cleanup constructed t = Returned u tt ->
  scoped body (cleanup constructed) s = Returned u v.
Proof. intros. unfold scoped. now rewrite H, H0. Qed.
End Operations.
End MemoryOperations.
