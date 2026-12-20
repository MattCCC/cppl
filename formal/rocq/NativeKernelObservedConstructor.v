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
From CppL Require Import NativeKernelSubtractAccount NativeKernelTrialCharges NativeKernelRefusedTrial.
From CppL Require Import NativeKernelNestedDonor NativeKernelSubtractComparison NativeKernelImageExecution NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelNestedCheck NativeKernelNestedReplay NativeKernelSubtractionInputs NativeKernelCallerLifetime NativeKernelExpressionExit NativeKernelTablePairRead NativeKernelProtectedGrants NativeKernelNestedProtection NativeKernelNodeCapacity NativeKernelSubtractDecision NativeKernelGuardedReplay NativeKernelDenialRecovery NativeKernelObservedLedger NativeKernelGrantSections NativeKernelOwnerTickets NativeKernelBorrowedTickets NativeKernelObservedSections NativeKernelStackOwners NativeKernelExpressionRead NativeKernelStackOperands.
From CppL Require Import NativeKernelObservationReplay NativeKernelObservedReservations NativeKernelScopedReservations NativeKernelNestedAccount NativeKernelSectionAliases NativeKernelNestedHistory NativeKernelReplayHistory.
From CppL Require Import NativeKernelWitnessedRuns.
From CppL Require Import NativeKernelWitnessedCopy NativeKernelMemoryEntry NativeKernelScannedSubtraction.
From CppL Require Import NativeKernelObservedExecution.
From CppL Require Import NativeKernelObservedAttempt NativeKernelCloneSchedule NativeKernelClockOrder NativeKernelCloneCalls NativeKernelCloneClocks NativeKernelMeasuredClone NativeKernelMeasuredCopy NativeKernelCloneLimit NativeKernelCloneSlots NativeKernelSourceRefusal NativeKernelPlannedCopy NativeKernelPredictCopy NativeKernelPredictedTermination NativeKernelPredictedRelease.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observed_constructor : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h, audit_events log = Some h ->
  exists o, ends (planned_local E h n t a) (State M n) o /\ planned_result E h M n t R o.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h Log.
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (Bound & T & Rows & _).
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & Fit & _).
  exact (predicted_termination E h M n a t R (audited_arena _ _ Log) T Bound Rows Fit).
Qed.

Theorem observed_constructor_at : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h d o, audit_events log = Some h ->
  planned_local E h n t a d (State M n) = Some o -> planned_result E h M n t R o.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h LogDepth out Log Run.
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (Bound & T & Rows & _).
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & Fit & _).
  exact (simulation_at_depth E h M n a t R (audited_arena _ _ Log) T Bound Rows Fit LogDepth out Run).
Qed.

Theorem observed_constructor_time : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h d s z, audit_events log = Some h ->
  planned_local E h n t a d (State M n) = Some (Returned s z) ->
  next s = n + 9 * length R + 2 /\ copy_local E a d (State M n) = Some (Returned s z) /\
  exists ps, place_nodes E (inventory h) (length R) = Some ps /\ physical E (inventory h) ps.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h d s z Log Run.
  destruct (observed_constructor_at E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Log Run) as [Pass [_ [Time _]]].
  apply predict_ready in Pass as [Space _].
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & _ & Rows & _).
  split.
  - rewrite finish_duration,(copied_count _ _ Rows) in Time. lia.
  - unfold planned_local in Run. rewrite (clone_unchanged _ _ _ _ Space) in Run.
    split;[exact Run|]. rewrite (copied_count _ _ Rows) in Space.
    destruct (place_nodes_complete _ _ _ Space) as [ps Plan].
    exists ps. split;[exact Plan|].
    pose proof (capacity_exact E _ _ Log (length R)) as Parts.
    unfold arena_capacity in Parts. rewrite Plan in Parts. exact (proj2 Parts).
Qed.

Theorem observed_constructor_refusal : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h d s e, audit_events log = Some h ->
  planned_local E h n t a d (State M n) = Some (Raised s e) ->
  memory s = M /\ only_allocation e /\
  exists count j, predict_copy E h n t = CopyStops count j e /\
    count < length R /\ S n + count <= j < next s /\
    let events := refusal_events E h t count in
    audit_events (log ++ events) = Some (after_refusal h count) /\
    length events = 2 * count /\
    (forall k, m <= k ->
      observe_pair E low under args (log ++ events) ids data V k p q M n a b =
        Some (im,extra,(((R,x),l),((D,y),r),(t,u)))) /\
    (forall prefix suffix, events = prefix ++ suffix ->
      exists newer, observe_pair E low under args (log ++ prefix) ids data V m p q M n a b =
        Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u)))).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h d s e Log Run.
  destruct (observed_constructor_at E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Log Run)
    as (Memory & Storage & Abort & count & j & Pred & Size & Time).
  pose proof (predicted_release _ _ _ _ _ _ _ _ Abort Pred) as Closed.
  split;[exact Memory|]. split;[exact Storage|].
  exists count,j. split;[exact Pred|]. split;[exact Size|]. split;[exact Time|].
  split.
  - unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Closed)).
  - split;[exact (proj1 (predicted_retirement _ _ _ _ _ _ _ _ Abort Pred))|]. split.
    + intros k Later. exact (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Scan _ _ _ _ _ Log Closed Later) eq_refl).
    + intros prefix suffix Cut.
      destruct (observation_inside E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ Log Closed
        prefix suffix m Cut (le_n m)) as (mid & newer & _ & _ & Kept & _).
      now exists newer.
Qed.

Theorem observed_constructor_agreement : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  forall h d s z sc env, audit_events log = Some h ->
  planned_local E h n t a d (State M n) = Some (Returned s z) ->
  exists t' ps, z = RVal (VObj s_table [(s_root,owner_of t')]) /\
    copy_of t t' /\ rows t' = enc_terms R /\ NoDup (preorder t') /\
    place_nodes E (inventory h) (length R) = Some ps /\ physical E (inventory h) ps /\
    nested_witness E low under args log ids data im extra h sc env n b u V m R D x y r t' s ps payload.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth returned payload Success h d s z sc env Log Run.
  destruct (observed_constructor_time E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ Log Run)
    as (_ & Copy & ps & Plan & Physical).
  pose proof (observed_attempt E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Success _ sc env Log) as Attempt.
  unfold witnessed_attempt in Attempt.
  destruct (local_copy_at _ _ _ _ _ Attempt _ _ Copy) as
    (t' & Result & Tree & Rows & Unique & _ & Continue).
  exists t',ps. exact (conj Result (conj Tree (conj Rows (conj Unique
    (conj Plan (conj Physical (Continue ps Plan))))))).
Qed.
