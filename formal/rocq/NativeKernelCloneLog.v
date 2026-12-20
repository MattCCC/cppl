(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory NativeKernelCellGrants NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelCloneInventory NativeKernelNodeAttempts NativeKernelAllocationPacking NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelAllocationReconcile NativeKernelImageNodes NativeKernelImageStorage NativeKernelExpressionImage NativeKernelImageSubtract NativeKernelNodeRetry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition clone_exhausted E heap n :=
  (~ exists ps, length ps = n /\ physical E (inventory heap) ps) /\
  exists ps full, length ps < n /\
    replay_events heap (grant_nodes E (serial heap) ps) = Some full /\
    serial full = serial heap + length ps /\
    replay_events full (release_nodes E (serial heap) ps) = Some (Arena (serial full) (active heap)) /\
    ~ space_for E (inventory heap) (S (length ps)).

Lemma exact_exhaustion : forall E heap n, arena_ok heap ->
  (place_nodes E (inventory heap) n = None <-> clone_exhausted E heap n).
Proof.
  intros * Ok. pose proof (packing_exact E _ n (proj2 (proj2 Ok))) as Test.
  split;[intros No|intros [Absent _];now apply Test].
  exact (conj (proj1 Test No) (failed_attempt_unwinds E n heap Ok No)).
Qed.

Definition clone_booking E heap n f t u reserve :=
  match place_nodes E (inventory heap) (length (cells t)) with
  | None => clone_exhausted E heap (length (cells t))
  | Some ps =>
      exists full, replay_events heap (clone_grants E (serial heap) t ps) = Some full /\
      serial full = serial heap + length (cells t) /\
      two_tables full (active heap) reserve (number_cells (serial heap) (preorder t))
        (clone_locations E n f t ps) t u
  end.

Theorem booking_ready : forall E heap n f t u reserve, arena_ok heap ->
  Permutation (map f (cells u) ++ reserve) (inventory heap) ->
  NoDup (preorder t) -> Forall (fun i => n <= i) (preorder t) ->
  Forall (fun i => i < n) (cells u) ->
  clone_booking E heap n f t u reserve.
Proof.
  intros * Ok Old Unique Fresh Donor. unfold clone_booking.
  destruct (place_nodes E (inventory heap) (length (cells t))) as [ps|] eqn:Plan.
  - apply clone_tables;try assumption. now rewrite (packing_permutation _ _ _ _ Old).
  - exact (proj1 (exact_exhaustion _ _ _ Ok) Plan).
Qed.

Theorem booked_allocation : forall E log heap n f t u reserve ps,
  audit_events log = Some heap -> clone_booking E heap n f t u reserve ->
  place_nodes E (inventory heap) (length (cells t)) = Some ps ->
  let grants := clone_grants E (serial heap) t ps in
  let tag := number_cells (serial heap) (preorder t) in
  let loc := clone_locations E n f t ps in
  exists full, audit_events (log ++ grants) = Some full /\
    two_tables full (active heap) reserve tag loc t u /\
    Forall (keeps (map fst (active heap))) grants /\
    forall order, Permutation (cells t) order ->
      audit_events (log ++ grants ++ relinquish (tickets tag loc order)) =
      Some (Arena (serial heap + length (cells t)) (active heap)).
Proof.
  intros * Log Booking Plan grants tag loc.
  unfold clone_booking in Booking. rewrite Plan in Booking.
  destruct Booking as (full & Run & Size & Frame).
  change (replay_events heap grants = Some full) in Run.
  exists full. unfold audit_events in *. split;[now rewrite replay_append,Log|].
  split;[exact Frame|]. split.
  - eapply still_live_not_dropped;[exact (audited_arena _ _ Log)|exact Run|].
    exact (prefix_member _ _ _ (proj1 Frame)).
  - intros order Perm. rewrite replay_append,Log,replay_append,Run.
    unfold tag,loc. rewrite (two_release _ _ _ _ _ _ _ Frame order Perm),Size. reflexivity.
Qed.

Theorem exhausted_allocation : forall E log heap count,
  audit_events log = Some heap -> place_nodes E (inventory heap) count = None ->
  exists ps, length ps < count /\ ~ space_for E (inventory heap) (S (length ps)) /\
    audit_events (log ++ node_cycle E (serial heap) ps) =
      Some (Arena (serial heap + length ps) (active heap)).
Proof.
  intros * Log Failed.
  destruct (failed_attempt_unwinds _ _ _ (audited_arena _ _ Log) Failed)
    as (ps & full & Less & First & Clock & Release & Last).
  exists ps. split;[exact Less|]. split;[exact Last|].
  unfold audit_events in *. unfold node_cycle. now rewrite replay_append,Log,replay_append,First,Release,Clock.
Qed.
