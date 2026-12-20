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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The address search returns positions in key order. The copy
   constructor allocates in preorder, and serials must follow that
   order even when the keys have another order. *)
Lemma reorder_physical : forall E bs ps qs,
  Permutation ps qs -> physical E bs ps -> physical E bs qs.
Proof.
  intros * Order [Clear Good]. split.
  - exact (disjoint_transport _ _ Clear (Permutation_app_tail _ (Permutation_map _ Order))).
  - exact (Permutation_Forall Order Good).
Qed.

Lemma reorder_placement : forall E bs ps qs, disjoint bs ->
  Permutation ps qs -> placement E bs ps -> placement E bs qs.
Proof.
  intros * Clear Order Plan. apply (proj2 (layout_placement _ _ _ Clear)).
  exact (reorder_physical _ _ _ _ Order (proj1 (layout_placement _ _ _ Clear) Plan)).
Qed.

Definition clone_locations E n f t ps := copy_blocks E n f (addresses (cells t) ps).
Definition clone_grants E start t ps :=
  grant_nodes E start (map (addresses (cells t) ps) (preorder t)).

Lemma chosen_addresses : forall E heap t ps,
  NoDup (preorder t) -> place_nodes E (inventory heap) (length (cells t)) = Some ps ->
  Permutation ps (map (addresses (cells t) ps) (preorder t)).
Proof.
  intros * Unique Plan.
  assert (Listed : map (addresses (cells t) ps) (cells t) = ps).
  { apply address_list;[exact (Permutation_NoDup (preorder_cells t) Unique)|].
    exact (proj1 (place_nodes_sound _ _ _ _ Plan)). }
  rewrite <- Listed at 1. apply Permutation_map. symmetry. apply preorder_cells.
Qed.

Theorem clone_placement : forall E heap t ps, arena_ok heap ->
  NoDup (preorder t) -> place_nodes E (inventory heap) (length (cells t)) = Some ps ->
  placement E (inventory heap) (map (addresses (cells t) ps) (preorder t)).
Proof.
  intros * Ok Unique Plan.
  exact (reorder_placement _ _ _ _ (proj2 (proj2 Ok))
    (chosen_addresses _ _ _ _ Unique Plan) (proj2 (place_nodes_sound _ _ _ _ Plan))).
Qed.

Lemma table_order : forall heap lower tag loc t,
  booked heap lower tag loc (preorder t) -> booked heap lower tag loc (cells t).
Proof.
  intros * Frame. apply (owns_reorder _ _ _ _ Frame).
  apply Permutation_map. symmetry. apply preorder_cells.
Qed.

Theorem clone_prefix : forall E heap n f t ps, arena_ok heap ->
  NoDup (preorder t) -> Forall (fun i => n <= i) (preorder t) ->
  place_nodes E (inventory heap) (length (cells t)) = Some ps ->
  exists full, replay_events heap (clone_grants E (serial heap) t ps) = Some full /\
    serial full = serial heap + length (cells t) /\
    booked full (active heap) (number_cells (serial heap) (preorder t)) (clone_locations E n f t ps) (cells t).
Proof.
  intros * Ok Unique Fresh Plan.
  destruct (grant_book (preorder t) E (map (addresses (cells t) ps) (preorder t))
    heap (clone_locations E n f t ps) Ok Unique (new_node_list _ _ _ _ _ Fresh)
    (clone_placement _ _ _ _ Ok Unique Plan)) as (full & Run & Size & Frame).
  exists full. split;[exact Run|]. split.
  - now rewrite (Permutation_length (preorder_cells t)) in Size.
  - now apply table_order.
Qed.

Theorem clone_tables : forall E heap n f t u reserve ps,
  arena_ok heap -> Permutation (map f (cells u) ++ reserve) (inventory heap) ->
  NoDup (preorder t) -> Forall (fun i => n <= i) (preorder t) ->
  Forall (fun i => i < n) (cells u) ->
  place_nodes E (map f (cells u) ++ reserve) (length (cells t)) = Some ps ->
  exists full, replay_events heap (clone_grants E (serial heap) t ps) = Some full /\
    serial full = serial heap + length (cells t) /\
    two_tables full (active heap) reserve (number_cells (serial heap) (preorder t))
      (clone_locations E n f t ps) t u.
Proof.
  intros * Ok Donor Unique Fresh Old Plan.
  rewrite (packing_permutation _ _ _ _ Donor) in Plan.
  destruct (clone_prefix E heap n f t ps Ok Unique Fresh Plan) as (full & Run & Clock & Prefix).
  exists full. split;[exact Run|]. split;[exact Clock|]. split;[exact Prefix|].
  unfold clone_locations. rewrite (old_node_list _ _ _ _ _ Old). exact Donor.
Qed.

Theorem clone_ticket : forall heap lower reserve start loc t u,
  two_tables heap lower reserve (number_cells start (preorder t)) loc t u ->
  NoDup (preorder t) -> forall i x, nth_error (preorder t) i = Some x ->
    In (start+i,loc x) (active heap) /\ start+i < serial heap /\
    ~ In (start+i) (map fst lower).
Proof.
  intros * Frame Unique i x At.
  rewrite <- (number_at _ start _ _ Unique At).
  exact (two_active _ _ _ _ _ _ _ Frame x
    (Permutation_in x (preorder_cells t) (nth_error_In _ _ At))).
Qed.
