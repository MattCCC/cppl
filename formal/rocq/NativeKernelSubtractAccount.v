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
From CppL Require Import NativeKernelPaidCopy NativeKernelEventCosts NativeKernelIssuedGrants.
From CppL Require Import NativeKernelScopedRecovery.
From CppL Require Import NativeKernelDeliveryLedger.
From CppL Require Import NativeKernelDeliveryBounds NativeKernelPlacedSubtract.
From CppL Require Import NativeKernelCallerAccount.
From CppL Require Import NativeKernelAccountedEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition accounted_pair E low under owners log ids data im extra initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y :=
  exists steps pre view how s w,
    let j := after_clock how (next pre) in let k := after_clock how (next view) in
    let F := exit_policy E steps k j x y how in
    accounted_end E low under owners log ids data im extra initial opens heap reserve u tag f t
      steps a c b d h pre view (after_constant x y how) s w R D /\
    intervals m n steps /\ bounded_log m n (next view) (next pre) steps /\
    Forall (routed F) steps /\
    (forall site, phase x y how = Some site -> text_request F k site = text_request E j site) /\
    (exists z, n <= z /\ managed E (automatic E reserve) a c b d h u 0 (State M z) (State V m) steps) /\
    walk_result E a c b d h u R D steps pre view how /\
    j <= next s /\ k <= next w /\
    (phase x y how <> None -> j < next s /\ k < next w) /\
    ends (reported E E sc env x y (release_terms a) (source_loop E a b steps)) (State M n)
      (delivered E j x y how s) /\
    ends (reported E F sc env x y (free_cell c) (checker_loop E F c d h)) (State V m)
      (delivered E j x y how w) /\
    output_ok E a c b d h u R D x y j how s w.


Theorem account_pair : forall E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> replay_events initial opens = Some heap ->
  serial heap = serial initial + length (cells t) -> rows t = enc_terms R ->
  paid_pair E (active initial) reserve heap tag f t sc env a c b d h u M n V m R D x y ->
  accounted_pair E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y.
Proof.
  intros * Image Log Copy Clock Rows (steps & pre & view & how & s & w & Ledger & Rest).
  exists steps,pre,view,how,s,w. split;[|exact Rest].
  destruct Rest as (_ & _ & _ & _ & _ & Walk & Time & _ & _ & _ & _ & Post & _).
  assert (Later : next pre <= next s).
  { destruct how; cbn [after_clock] in Time; lia. }
  exact (account_delivery E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view (after_constant x y how) s w R D x y Image Log Copy Clock Rows Ledger
    Later (proj1 (walk_limit _ _ _ _ _ _ _ _ _ _ _ _ _ Walk)) Post).
Qed.

Definition accounted_copy E low under owners log ids data im extra heap reserve sc env n f b d h u V m R D x y t s :=
  match place_nodes E (inventory heap) (length (cells t)) with
  | None =>
      (exists ps full,
        let trace := grant_nodes E (serial heap) ps ++ release_nodes E (serial heap) ps in
        let clean := Arena (serial full) (active heap) in
        length ps < length (cells t) /\ ~ space_for E (inventory heap) (S (length ps)) /\
        replay_events heap (grant_nodes E (serial heap) ps) = Some full /\
        serial full = serial heap + length ps /\
        length trace = 2 * length ps /\
        caller_account E low under owners log ids data im extra heap trace clean []) /\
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
      accounted_pair E low under owners log ids data im extra heap
        (clone_grants E (serial heap) t ps) full reserve tag loc t sc env k m b d h u
        (memory start) (S k) (memory checker) (S m) R D x y
  end.

Theorem account_copy : forall E low under owners log ids data im extra heap reserve sc env n f b d h u V m R D x y t s,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some heap -> rows t = enc_terms R ->
  paid_copy E heap reserve sc env n f b d h u V m R D x y t s ->
  accounted_copy E low under owners log ids data im extra heap reserve sc env n f b d h u V m R D x y t s.
Proof.
  intros * Image Log Rows Paid.
  unfold paid_copy in Paid. unfold accounted_copy.
  destruct (place_nodes E (inventory heap) (length (cells t))) as [ps|] eqn:Plan.
  - destruct Paid as (full & Copy & Clock & Addresses & Disjoint & Pair & Walk).
    exists full. split;[exact Copy|]. split;[exact Clock|]. split;[exact Addresses|].
    split;[exact Disjoint|]. split;[exact Pair|].
    exact (account_pair E low under owners log ids data im extra heap
      (clone_grants E (serial heap) t ps) full reserve (number_cells (serial heap) (preorder t))
      (clone_locations E n f t ps) t sc env (next s) m b d h u _ _ _ _ R D x y
      Image Log Copy Clock Rows Walk).
  - exact (conj (account_refusal _ _ _ _ _ _ _ _ _ _ _ Image Log (proj1 Paid)) (proj2 Paid)).
Qed.

Theorem recorded_subtract_account : forall E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap,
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
      NoDup (preorder t') /\ accounted_copy E low under (pre ++ enc_expression D y :: post)
        log ids data im extra heap reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap Recorded Trace Left Ready T U B BV Rows Donor Lookup f reserve.
  eapply wp_mono; [exact (recorded_paid_copy E low under pre post im sc env M n a b t u d h V m R D x y
    log ids data extra heap Recorded Trace Left Ready T U B BV Rows Donor Lookup)| |].
  - intros s r (t' & Ret & Copy & New & Unique & Paid).
    exists t'. split;[exact Ret|]. split;[exact Copy|]. split;[exact New|].
    split;[exact Unique|].
    exact (account_copy E low under _ log ids data im extra heap reserve sc env n f b d h u V m
      R D x y t' s Recorded Trace New Paid).
  - intros s e Bad. exact Bad.
Qed.
