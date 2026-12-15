(* Reverse-construction-order destruction for the existing laid heap. The
   scope ledger lists only successfully constructed complete objects. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess NativeMemoryOperations.
Import ListNotations.
Module ScopeCleanup.
Section Scope.
Context {A : Type}.
Local Abbreviation heap := (laid_memory A).
Definition slot_state (s : heap) i := slots (laid_heap s) i.
Lemma drop_same : forall (s : heap) i, slot_state (laid_drop s i) i = None.
Proof. intros. unfold slot_state. apply drop_slot_same. Qed.
Lemma drop_other : forall (s : heap) i j, j <> i ->
  slot_state (laid_drop s i) j = slot_state s j.
Proof. intros. unfold slot_state. now apply drop_slot_other. Qed.
Lemma live_after_other_drop : forall (s : heap) i j,
  j <> i -> MemoryOperations.live_slot s j -> MemoryOperations.live_slot (laid_drop s i) j.
Proof.
  intros s i j N [owned H]. exists owned. change (slot_state (laid_drop s i) j = Some owned).
  rewrite drop_other by exact N. exact H.
Qed.
Lemma remaining_live : forall (s : heap) i rest,
  ~ In i rest -> Forall (MemoryOperations.live_slot s) rest ->
  Forall (MemoryOperations.live_slot (laid_drop s i)) rest.
Proof.
  intros s i rest Not Live. apply Forall_forall. intros j InJ.
  apply live_after_other_drop; [intro E; subst; contradiction|].
  apply Forall_forall with (x:=j) in Live; assumption.
Qed.
Theorem cleanup_complete : forall constructed (s : heap),
  NoDup constructed -> Forall (MemoryOperations.live_slot s) constructed ->
  exists t, MemoryOperations.cleanup constructed s = Returned t tt.
Proof.
  induction constructed as [|i rest IH]; intros s Unique Live.
  - exists s. reflexivity.
  - inversion Unique as [|? ? Not ND]; subst. inversion Live as [|? ? L LS]; subst.
    rewrite MemoryOperations.cleanup_next by exact L.
    apply IH; [exact ND|]. now apply remaining_live.
Qed.
Theorem cleanup_slot_exact : forall constructed (s t : heap),
  MemoryOperations.cleanup constructed s = Returned t tt ->
  forall i, slot_state t i = if in_dec Nat.eq_dec i constructed then None else slot_state s i.
Proof.
  induction constructed as [|j rest IH]; intros s t E i.
  - cbn [MemoryOperations.cleanup pure] in E. inversion E; subst. reflexivity.
  - cbn [MemoryOperations.cleanup] in E. unfold bind, laid_destroy in E.
    destruct (slots (laid_heap s) j) as [old|] eqn:Live; [|discriminate].
    rewrite (IH (laid_drop s j) t E i).
    destruct (in_dec Nat.eq_dec i rest) as [Inside|Outside];
      destruct (in_dec Nat.eq_dec i (j::rest)) as [InAll|NotAll].
    + reflexivity.
    + exfalso. apply NotAll. now right.
    + destruct InAll as [Same|InRest]; [subst; apply drop_same|contradiction].
    + apply drop_other. intro Same. apply NotAll. now left.
Qed.
Theorem cleanup_removes_every_slot : forall constructed (s t : heap) i,
  MemoryOperations.cleanup constructed s = Returned t tt -> In i constructed -> slot_state t i = None.
Proof.
  intros. rewrite (cleanup_slot_exact _ _ _ H i). destruct (in_dec Nat.eq_dec i constructed); [reflexivity|contradiction].
Qed.
Theorem cleanup_preserves_unrelated_slot : forall constructed (s t : heap) i,
  MemoryOperations.cleanup constructed s = Returned t tt -> ~ In i constructed -> slot_state t i = slot_state s i.
Proof.
  intros. rewrite (cleanup_slot_exact _ _ _ H i). destruct (in_dec Nat.eq_dec i constructed); [contradiction|reflexivity].
Qed.
Theorem cleanup_success_wf : forall constructed (s t : heap),
  laid_wf s -> MemoryOperations.cleanup constructed s = Returned t tt -> laid_wf t.
Proof.
  intros constructed s t W E. pose proof (MemoryOperations.cleanup_preserves_memory constructed s W) as P.
  rewrite E in P. exact P.
Qed.
(* Every token removed by the first destructor stays absent. Later
   destructors can only remove cells, and never manufacture a new layout. *)
Lemma cleanup_layout_old : forall constructed (s t : heap) token layout,
  MemoryOperations.cleanup constructed s = Returned t tt ->
  laid_layout t token = Some layout -> laid_layout s token = Some layout.
Proof.
  induction constructed as [|i rest IH]; intros s t token l E L.
  - cbn [MemoryOperations.cleanup pure] in E. inversion E; subst. exact L.
  - cbn [MemoryOperations.cleanup] in E. unfold bind, laid_destroy in E.
    destruct (slots (laid_heap s) i); [|discriminate].
    eapply laid_drop_layout_old. eapply IH; eauto.
Qed.
Lemma cleanup_dead_layout_stays_dead : forall constructed (s t : heap) token,
  MemoryOperations.cleanup constructed s = Returned t tt ->
  laid_layout s token = None -> laid_layout t token = None.
Proof.
  intros constructed s t token E Dead. destruct (laid_layout t token) as [l|] eqn:L; [|reflexivity].
  pose proof (cleanup_layout_old _ _ _ _ _ E L). congruence.
Qed.
Theorem cleanup_invalidates_owned_pointer : forall constructed (s t : heap) i p access,
  laid_wf s -> MemoryOperations.cleanup constructed s = Returned t tt ->
  In i constructed -> owns (laid_heap s) i (pointer_token p) -> laid_read p access t = Undefined.
Proof.
  intros constructed s t i p access W E InI Own.
  assert (W' : laid_wf t) by (eapply cleanup_success_wf; eauto).
  assert (Dead : slot_state t i = None) by (eapply cleanup_removes_every_slot; eauto).
  (* Show that destruction of the original owner removes its cell: the
     owner cannot move to another slot in a sequence consisting only of drops. *)
  assert (OwnerOld : forall j a, owns (laid_heap t) j a -> owns (laid_heap s) j a).
  { clear Dead W' InI Own W p access i. revert s t E.
    induction constructed as [|k ks IH]; intros s t E j a O.
    - cbn [MemoryOperations.cleanup pure] in E. inversion E; subst. exact O.
    - cbn [MemoryOperations.cleanup] in E. unfold bind, laid_destroy in E.
      destruct (slots (laid_heap s) k); [|discriminate].
      apply (IH _ _ E) in O. apply drop_owner_old in O as [_ O]. exact O. }
  unfold laid_read. destruct (laid_layout t (pointer_token p)) as [l|]; [|reflexivity].
  destruct (cells (laid_heap t) (pointer_token p)) as [v|] eqn:C; [|reflexivity].
  destruct W' as [HeapW _]. destruct (cell_has_owner HeapW _ _ C) as [j O].
  pose proof (OwnerOld _ _ O) as Old. destruct W as [HeapOld _].
  assert (i = j) by exact (unique_owner HeapOld i j _ Own Old). subst j.
  unfold slot_state in Dead. unfold owns in O. congruence.
Qed.
Theorem unwind_all_constructed : forall B (body : computation heap B) s t ex constructed,
  body s = Raised t ex -> laid_wf t -> NoDup constructed ->
  Forall (MemoryOperations.live_slot t) constructed ->
  exists u, scoped body (MemoryOperations.cleanup constructed) s = Raised u ex /\
    laid_wf u /\ (forall i, In i constructed -> slot_state u i = None).
Proof.
  intros B body s t ex constructed Body W ND Live.
  destruct (cleanup_complete constructed t ND Live) as [u C]. exists u. split.
  - eapply unwind_runs_destructor; eauto.
  - split; [eapply cleanup_success_wf; eauto|]. intros; eapply cleanup_removes_every_slot; eauto.
Qed.
End Scope.
End ScopeCleanup.
