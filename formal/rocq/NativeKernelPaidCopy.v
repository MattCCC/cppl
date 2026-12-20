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
From CppL Require Import NativeKernelCloneLog.
From CppL Require Import NativeKernelTicketDelta NativeKernelEntryHistory NativeKernelTableLedger NativeKernelPaidTraversal NativeKernelPaidLoop NativeKernelPaidReport NativeKernelLoggedClone.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The abstract local copy can return even if the concrete prefix runs out
   of space. Only a complete booking starts a charged subtraction. *)
Definition paid_copy E heap reserve sc env n f b d h u V m R D x y t s :=
  match place_nodes E (inventory heap) (length (cells t)) with
  | None =>
      clone_exhausted E heap (length (cells t)) /\
      ~ exists ps, length ps = length (cells t) /\ physical E (map f (cells u) ++ reserve) ps
  | Some ps =>
      let k := next s in let start := install_tree (memory s) k t in
      let checker := install_map V m t in
      let loc := clone_locations E n f t ps in
      let tag := number_cells (serial heap) (preorder t) in
      exists full, replay_events heap (clone_grants E (serial heap) t ps) = Some full /\
      serial full = serial heap + length (cells t) /\
      map (addresses (cells t) ps) (cells t) = ps /\
      disjoint (map loc (cells t ++ cells u) ++ reserve) /\
      term_pair E loc k m b d 0 h t u start checker /\
      paid_pair E (active heap) reserve full tag loc t sc env k m b d h u
        (memory start) (S k) (memory checker) (S m) R D x y
  end.

Theorem charge_copy : forall E heap reserve sc env n f b d h u V m R D x y t s,
  Permutation (map f (cells u) ++ reserve) (inventory heap) ->
  clone_booking E heap n f t u reserve ->
  copy_result E reserve sc env n f b d h u V m R D x y t s ->
  below m V -> rows t = enc_terms R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  paid_copy E heap reserve sc env n f b d h u V m R D x y t s.
Proof.
  intros * P Booking Result BV Rows Fit Donor Good X Y.
  unfold copy_result in Result. rewrite (packing_permutation _ E _ _ P) in Result.
  unfold clone_booking in Booking. unfold paid_copy.
  destruct (place_nodes E (inventory heap) (length (cells t))) as [ps|] eqn:Plan.
  2: { exact (conj Booking Result). }
  destruct Booking as (full & Run & Size & Frame).
  destruct Result as (Ps & Disjoint & Pair & _).
  assert (Next : below (S m) (memory (install_map V m t))).
  { apply below_cons; [eapply below_le; [exact BV|lia]|lia]. }
  exists full. split;[exact Run|]. split;[exact Size|]. split;[exact Ps|].
  split;[exact Disjoint|]. split;[exact Pair|].
  exact (paid_report E (active heap) reserve full (number_cells (serial heap) (preorder t))
    sc env (clone_locations E n f t ps) (next s) m b d 0 h t u _ _ _ _ R D x y
    Frame Pair Next Rows Fit Donor Good X Y).
Qed.

Theorem paid_booking : forall E heap reserve sc env n f b d h u V m R D x y t s,
  paid_copy E heap reserve sc env n f b d h u V m R D x y t s ->
  clone_booking E heap n f t u reserve.
Proof.
  intros * Paid. unfold paid_copy in Paid. unfold clone_booking.
  destruct (place_nodes E (inventory heap) (length (cells t))) as [ps|].
  2: { exact (proj1 Paid). }
  destruct Paid as (full & Run & Size & _ & _ & _ & Log).
  exists full. split;[exact Run|]. split;[exact Size|].
  exact (paid_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log).
Qed.

Theorem recorded_paid_copy : forall E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap,
  recorded_image E low under (pre ++ enc_expression D y :: post) log ids data = Some (im,extra) ->
  audit_events log = Some heap ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> below m V -> rows t = enc_terms R -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := donor_map pre im D u in
  let reserve := enclosing_live pre im D extra in
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      NoDup (preorder t') /\ paid_copy E heap reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap Recorded Trace Left Ready T U B BV Rows Donor Lookup f reserve.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Recorded) as [g [sel [_ [_ [_ [Read _]]]]]].
  destruct (donor_preserves_inventory E low under pre post im D y u M n b d h V m log ids data extra heap
    Recorded Trace Ready U B Donor Lookup) as [Rep [All P]].
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as [Good [Y _]].
  destruct (image_storage _ _ _ _ _ Read) as [Written _].
  rewrite Forall_forall in Written.
  destruct (expression_written _ _ _ _ (Written _ Left)) as [Fit X].
  eapply wp_mono; [exact (recorded_copy E low under pre post im sc env M n a b t u d h V m R D x y
    log ids data extra heap Recorded Trace Left Ready T U B BV Rows Donor Lookup)| |].
  - intros s r (t' & Ret & Copy & New & Unique & Booking & Result).
    exists t'. split;[exact Ret|]. split;[exact Copy|]. split;[exact New|].
    split;[exact Unique|].
    exact (charge_copy E heap reserve sc env n f b d h u V m R D x y t' s
      P Booking Result BV New Fit Donor Good X Y).
  - intros s e Bad. exact Bad.
Qed.
