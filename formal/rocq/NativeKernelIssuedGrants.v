From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The serial interval includes temporaries erased in the loop. A stale
   drop stays invalid even after recycling the same physical address. *)
Fixpoint issued (events : list allocation_action) :=
  match events with
  | [] => []
  | GrantBlock k _ :: more => k :: issued more
  | DropBlock _ _ :: more => issued more
  end.

Theorem issued_seq : forall events h t,
  replay_events h events = Some t ->
  issued events = seq (serial h) (grant_count events).
Proof.
  induction events as [|a tail IH]; intros h t Run;[reflexivity|].
  cbn [replay_events] in Run. destruct (arena_step h a) as [m|] eqn:One; [|discriminate].
  specialize (IH _ _ Run). destruct a.
  - apply permit_block in One as [-> [_ ->]]. cbn [issued seq grant_count]. now rewrite IH.
  - apply drop_block in One as [b [rest [_ [_ ->]]]]. exact IH.
Qed.

Theorem issued_range : forall events h t id,
  replay_events h events = Some t ->
  (In id (issued events) <-> serial h <= id < serial t).
Proof.
  intros * Run. rewrite (issued_seq _ _ _ Run), (serial_exact _ _ _ Run). apply in_seq.
Qed.

Theorem issued_unique : forall events h t,
  replay_events h events = Some t -> NoDup (issued events).
Proof.
  intros * Run. rewrite (issued_seq _ _ _ Run). apply seq_NoDup.
Qed.

Theorem restored_retired : forall events h t,
  arena_ok h -> replay_events h events = Some t -> active t = active h ->
  Forall (retired t) (issued events).
Proof.
  intros * [Fresh _] Run Restored. apply Forall_forall. intros id InRange.
  apply (issued_range _ _ _ _ Run) in InRange as [Low High].
  split;[exact High|]. rewrite Restored. intros Member.
  unfold fresh_keys in Fresh. rewrite Forall_forall in Fresh. specialize (Fresh _ Member). lia.
Qed.

Theorem restored_stale : forall events h t,
  arena_ok h -> replay_events h events = Some t -> active t = active h ->
  forall id, In id (issued events) ->
  forall later next, replay_events t later = Some next ->
  forall addr, arena_step next (DropBlock id addr) = None.
Proof.
  intros * Ok Run Same id Local later next Future addr.
  pose proof (restored_retired _ _ _ Ok Run Same) as All.
  rewrite Forall_forall in All.
  pose proof (retired_forever _ _ _ _ (All _ Local) Future) as [_ Gone].
  destruct (arena_step next (DropBlock id addr)) as [u|] eqn:Step;[|reflexivity].
  apply drop_block in Step as (b & rest & Take & _).
  exfalso. apply Gone. exact (in_map fst _ _ (take_origin _ _ _ _ Take)).
Qed.

Theorem issued_separate : forall before middle after first second,
  replay_events before first = Some middle -> replay_events middle second = Some after ->
  forall i j, In i (issued first) -> In j (issued second) -> i < j.
Proof.
  intros * First Second i j I J.
  apply (issued_range _ _ _ _ First) in I.
  apply (issued_range _ _ _ _ Second) in J. lia.
Qed.
