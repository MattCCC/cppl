From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition release_ticket (x : nat * block) := DropBlock (fst x) (base (snd x)).
Definition relinquish (xs : grants) := map release_ticket xs.

Lemma no_local_blocks : forall h lower, owns_prefix h lower [] -> active h = lower.
Proof.
  intros * [Ok (prefix & View & Empty)]. apply Permutation_nil in Empty. now subst.
Qed.

Lemma release_serial : forall local h t, replay_events h (relinquish local) = Some t ->
  serial t = serial h.
Proof.
  intros local h t Steps. rewrite (serial_exact _ _ _ Steps).
  assert (Count : grant_count (relinquish local) = 0).
  { clear Steps. induction local as [|[id b] local IH];[reflexivity|exact IH]. }
  rewrite Count. lia.
Qed.

Theorem release_selected : forall batch h lower own rest,
  owns_prefix h lower own -> Permutation own (batch ++ rest) ->
  exists t, replay_events h (relinquish batch) = Some t /\
    owns_prefix t lower rest /\ Forall (retired t) (map fst batch).
Proof.
  induction batch as [|[id b] batch IH];intros h lower own rest Frame Plan.
  - exists h. split;[reflexivity|]. split;[|constructor].
    exact (owns_reorder _ _ _ _ Frame (Permutation_sym Plan)).
  - destruct (owns_drop h lower own id b (batch ++ rest) Frame Plan) as (mid & Step & After & Gone).
    destruct (IH mid lower _ rest After (Permutation_refl _)) as (t & Done & Last & Others).
    exists t. split.
    + change (match arena_step h (DropBlock id (base b)) with
        | Some k => replay_events k (relinquish batch) | None => None end = Some t).
      now rewrite Step.
    + split;[exact Last|]. constructor;[|exact Others].
      exact (retired_forever _ _ _ _ Gone Done).
Qed.

Theorem release_all : forall h lower own, owns_prefix h lower own ->
  forall order, Permutation own order ->
  replay_events h (relinquish order) = Some (Arena (serial h) lower).
Proof.
  intros * Frame order Order.
  destruct (release_selected order h lower own [] Frame ltac:(now rewrite app_nil_r))
    as (t & Release & Empty & Retired).
  pose proof (release_serial _ _ _ Release) as Clock.
  pose proof (no_local_blocks _ _ Empty) as Old.
  destruct t as [q xs]. cbn in Clock,Old. now subst.
Qed.

Theorem release_order_independent : forall h lower own, owns_prefix h lower own ->
  forall order, Permutation own order ->
    replay_events h (relinquish order) = replay_events h (relinquish own).
Proof.
  intros * Frame order Plan. rewrite (release_all _ _ _ Frame order Plan).
  symmetry. exact (release_all _ _ _ Frame own (Permutation_refl _)).
Qed.

Theorem unwind_keeps_lower : forall h lower own, owns_prefix h lower own ->
  Forall (keeps (map fst lower)) (relinquish own).
Proof.
  intros * Frame. eapply still_live_not_dropped.
  - exact (proj1 Frame).
  - exact (release_all _ _ _ Frame own (Permutation_refl _)).
  - intros x Member. exact Member.
Qed.

Theorem unwind_retired : forall h lower own, owns_prefix h lower own ->
  Forall (retired (Arena (serial h) lower)) (map fst own).
Proof.
  intros * Frame. apply Forall_forall. intros id Member.
  split;[|exact (owns_separation _ _ _ Frame id Member)].
  apply (proj1 (Forall_forall _ _) (owns_bound _ _ _ Frame) id). now apply in_or_app;left.
Qed.

Theorem unwind_stale : forall h lower own, owns_prefix h lower own ->
  forall id, In id (map fst own) -> forall later t, replay_events (Arena (serial h) lower) later = Some t ->
    forall addr, arena_step t (DropBlock id addr) = None.
Proof.
  intros * Frame id Member later t Suffix addr.
  pose proof (retired_forever _ _ _ _ (proj1 (Forall_forall _ _) (unwind_retired _ _ _ Frame) _ Member)
    Suffix) as [_ Gone].
  destruct (arena_step t (DropBlock id addr)) as [u|] eqn:Step;[|reflexivity].
  apply drop_block in Step as (b & rest & Take & _).
  exfalso. apply Gone. exact (in_map fst _ _ (take_origin _ _ _ _ Take)).
Qed.

Theorem join_frames : forall h mid lower inner outer,
  owns_prefix mid lower outer -> owns_prefix h (active mid) inner ->
  owns_prefix h lower (inner ++ outer).
Proof.
  intros * [_ (a & A & P)] [Ok (b & B & Q)].
  split;[exact Ok|]. exists (b ++ a). split.
  - now rewrite B,A,app_assoc.
  - now apply Permutation_app.
Qed.

Theorem resume_parent : forall h mid lower inner outer,
  owns_prefix mid lower outer -> owns_prefix h (active mid) inner ->
  let resumed := Arena (serial h) (active mid) in
  replay_events h (relinquish inner) = Some resumed /\ owns_prefix resumed lower outer.
Proof.
  intros * Parent Nested resumed.
  pose proof (release_all _ _ _ Nested _ (Permutation_refl _)) as Resume.
  split;[exact Resume|]. split.
  - exact (replay_preserves _ _ _ (proj1 Nested) Resume).
  - exact (proj2 Parent).
Qed.

Theorem release_audited : forall log h lower own, audit_events log = Some h ->
  owns_prefix h lower own -> audit_events (log ++ relinquish own) = Some (Arena (serial h) lower).
Proof.
  intros * Log Frame. unfold audit_events in *. rewrite replay_append,Log.
  exact (release_all _ _ _ Frame _ (Permutation_refl _)).
Qed.
