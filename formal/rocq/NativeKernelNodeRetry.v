From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile
  NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelNodeReservations NativeKernelNodeAttempts.
Import ListNotations.
Local Open Scope list_scope.

Definition node_cycle E serial0 ps :=
  grant_nodes E serial0 ps ++ release_nodes E serial0 ps.

Definition used_nodes E bs n := length (attempted_nodes E bs n).

Fixpoint cycle_log E bs serial0 counts :=
  match counts with
  | [] => []
  | n::rest =>
    node_cycle E serial0 (attempted_nodes E bs n) ++
      cycle_log E bs (serial0 + used_nodes E bs n)%nat rest
  end.

Definition consumed E bs counts :=
  fold_right Nat.add 0%nat (map (used_nodes E bs) counts).

Theorem cycle_preserves : forall E h n, arena_ok h ->
  replay_events h (node_cycle E (serial h) (attempted_nodes E (inventory h) n)) =
    Some (Arena (serial h + used_nodes E (inventory h) n)%nat (active h)).
Proof.
  intros * Good. apply temporary_nodes; [exact Good|apply attempted_packed].
Qed.

Theorem cycles_preserve : forall E counts h, arena_ok h ->
  replay_events h (cycle_log E (inventory h) (serial h) counts) =
    Some (Arena (serial h + consumed E (inventory h) counts)%nat (active h)).
Proof.
  intros E counts. induction counts as [|n rest IH]; intros h Good.
  - destruct h as [id xs]. cbn [cycle_log replay_events consumed map fold_right serial active].
    now rewrite Nat.add_0_r.
  - pose proof (cycle_preserves E h n Good) as One.
    pose proof (replay_preserves _ _ _ Good One) as Next.
    cbn [cycle_log]. rewrite replay_append,One.
    specialize (IH _ Next). cbn [serial active] in IH.
    unfold inventory in *. cbn [active] in *. rewrite IH. unfold consumed.
    cbn [map fold_right]. now rewrite Nat.add_assoc.
Qed.

Theorem consumed_bound : forall E bs counts,
  consumed E bs counts <= fold_right Nat.add 0%nat counts.
Proof.
  intros E bs counts. unfold consumed,used_nodes.
  induction counts as [|n tail IH]; cbn [fold_right map]; [lia|].
  pose proof (attempt_bound E n bs). lia.
Qed.

Theorem consumed_all : forall E bs counts, consumed E bs counts = fold_right Nat.add 0%nat counts <->
  Forall (fun n => place_nodes E bs n <> None) counts.
Proof.
  intros E bs counts. unfold consumed,used_nodes.
  induction counts as [|n tail IH]; [cbn; intuition constructor|].
  cbn [map fold_right]. rewrite Forall_cons_iff,<- IH.
  pose proof (consumed_bound E bs tail) as Tail. unfold consumed,used_nodes in Tail.
  pose proof (attempt_bound E n bs) as Bound.
  pose proof (failure_at_capacity E n bs) as Failure. cbn zeta in Failure.
  unfold not. rewrite Failure. lia.
Qed.

Lemma same_live_image : forall E low under owners log ids data im extra h tail t,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> replay_events h tail = Some t ->
  active t = active h ->
  recorded_image E low under owners (log ++ tail) ids data = Some (im,extra).
Proof.
  intros * Ready Start Trace Same.
  unfold recorded_image,audit_events in *. rewrite replay_append,Start,Trace,Same.
  now rewrite Start in Ready.
Qed.

Theorem repeated_reservations : forall E low under owners log ids data im extra h counts,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h ->
  let tail := cycle_log E (inventory h) (serial h) counts in
  audit_events (log ++ tail) = Some (Arena (serial h + consumed E (inventory h) counts)%nat (active h)) /\
  recorded_image E low under owners (log ++ tail) ids data = Some (im,extra) /\
  Forall (keeps ids) tail.
Proof.
  intros * Ready Start tail.
  pose proof (cycles_preserve E counts h (audited_arena _ _ Start)) as Trace.
  pose proof (same_live_image _ _ _ _ _ _ _ _ _ _ _ _ Ready Start Trace eq_refl) as End.
  split.
  - unfold audit_events in *. rewrite replay_append,Start. exact Trace.
  - exact (conj End (recorded_prefix _ _ _ _ _ _ _ _ _ _ End)).
Qed.
