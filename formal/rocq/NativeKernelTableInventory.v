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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The local table owns exactly the prefix above the protected grants.
   The remaining inventory contains the donor and all external blocks. *)
Definition two_tables heap lower reserve tag loc t u :=
  booked heap lower tag loc (cells t) /\
  Permutation (map loc (cells u) ++ reserve) (map snd lower).

Lemma two_tables_ok : forall heap lower reserve tag loc t u,
  two_tables heap lower reserve tag loc t u -> arena_ok heap.
Proof. intros * [[Ok _] _]. exact Ok. Qed.

Theorem two_inventory : forall heap lower reserve tag loc t u,
  two_tables heap lower reserve tag loc t u ->
  Permutation (active_nodes loc t u ++ reserve) (inventory heap).
Proof.
  intros * [Frame Donor]. unfold active_nodes. rewrite map_app,<- app_assoc.
  eapply Permutation_trans;[apply Permutation_app_head;exact Donor|].
  exact (booked_inventory _ _ _ _ _ Frame).
Qed.

Theorem two_release : forall heap lower reserve tag loc t u,
  two_tables heap lower reserve tag loc t u ->
  forall order, Permutation (cells t) order ->
    replay_events heap (relinquish (tickets tag loc order)) = Some (Arena (serial heap) lower).
Proof. intros * [Frame _]. exact (book_release _ _ _ _ _ Frame). Qed.

Theorem two_active : forall heap lower reserve tag loc t u,
  two_tables heap lower reserve tag loc t u ->
  forall x, In x (cells t) -> In (tag x,loc x) (active heap) /\ tag x < serial heap /\
    ~ In (tag x) (map fst lower).
Proof.
  intros * [Frame _] x Member.
  destruct (booked_alive _ _ _ _ _ Frame _ Member) as [Live Time].
  exact (conj Live (conj Time (proj2 (booked_unique _ _ _ _ _ Frame) _ Member))).
Qed.

Theorem two_insert : forall heap lower reserve tag loc t u t' x i b full,
  two_tables heap lower reserve tag loc t u -> ~ In x (cells t ++ cells u) ->
  cells t' = insert_at i x (cells t) ->
  arena_step heap (GrantBlock (serial heap) b) = Some full ->
  two_tables full lower reserve (put_ticket tag x (serial heap)) (put_block loc x b) t' u.
Proof.
  intros * [Frame Donor] Fresh Rows Step. rewrite in_app_iff in Fresh.
  assert (Left : ~ In x (cells t)) by tauto. assert (Right : ~ In x (cells u)) by tauto.
  split.
  - rewrite Rows. exact (book_insert _ _ _ _ _ _ _ _ _ Frame Left Step).
  - rewrite (old_blocks _ _ _ _ Right). exact Donor.
Qed.

Theorem two_remove : forall heap lower reserve tag loc t u t' x i,
  two_tables heap lower reserve tag loc t u ->
  nth_error (cells t) i = Some x -> cells t' = remove_at i (cells t) ->
  exists full, arena_step heap (DropBlock (tag x) (base (loc x))) = Some full /\
    two_tables full lower reserve tag loc t' u /\ retired full (tag x).
Proof.
  intros * [Frame Donor] At Rows.
  destruct (book_remove _ _ _ _ _ _ _ Frame At) as (full & Step & Rest & Gone).
  exists full. split;[exact Step|]. split;[|exact Gone].
  split;[now rewrite Rows|exact Donor].
Qed.

Theorem two_reorder : forall heap lower reserve tag loc t u t',
  two_tables heap lower reserve tag loc t u ->
  Permutation (cells t) (cells t') -> two_tables heap lower reserve tag loc t' u.
Proof.
  intros * [Frame Donor] P. split;[|exact Donor]. apply (owns_reorder _ _ _ _ Frame).
  apply Permutation_map. now symmetry.
Qed.

Definition local_address E reserve loc t u := automatic E reserve (active_nodes loc t u).
Definition charged_policy E reserve loc t u :=
  terms_policy E (local_address E reserve loc t u) loc t u.

Theorem two_grant : forall E heap lower reserve tag loc t u j,
  two_tables heap lower reserve tag loc t u ->
  let p := local_address E reserve loc t u j in
  serves_node (charged_policy E reserve loc t u) j = None <->
    serves_node E j = None /\ room_for E (inventory heap) p = true.
Proof.
  intros * Frame p. rewrite <- (room_permutation E _ _ p (two_inventory _ _ _ _ _ _ _ Frame)).
  exact (automatic_placement E reserve (active_nodes loc t u) j).
Qed.

Theorem two_capacity : forall E heap lower reserve tag loc t u j,
  two_tables heap lower reserve tag loc t u ->
  serves_node (charged_policy E reserve loc t u) j = None <->
  serves_node E j = None /\ exists p, room_for E (inventory heap) p = true.
Proof.
  intros * Frame.
  assert (Gap : (exists p, room_for E (inventory heap) p = true) <->
      exists p, room_for E (active_nodes loc t u ++ reserve) p = true).
  { split;intros [p Test];exists p;
      rewrite (room_permutation E _ _ p (two_inventory _ _ _ _ _ _ _ Frame)) in *;exact Test. }
  rewrite Gap. exact (automatic_complete E reserve (active_nodes loc t u) j).
Qed.

Theorem two_reservation : forall E heap lower reserve tag loc t u j,
  two_tables heap lower reserve tag loc t u ->
  serves_node (charged_policy E reserve loc t u) j = None ->
  let p := local_address E reserve loc t u j in
  arena_step heap (GrantBlock (serial heap) (node_at E p)) = Some (push_node E heap p).
Proof.
  intros * Frame Granted p.
  exact (node_can_enter heap E p (two_tables_ok _ _ _ _ _ _ _ Frame)
    (proj2 (proj1 (two_grant _ _ _ _ _ _ _ _ _ Frame) Granted))).
Qed.
