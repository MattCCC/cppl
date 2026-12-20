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
From CppL Require Import NativeKernelObservedConstructor.
From CppL Require Import NativeKernelLoopReceipt.
From CppL Require Import NativeKernelCopyReceipt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The copy is run with a capacity-limited platform. On a returned
   copy, dispose of the final temporary table after the replay.
   A rejected copy never starts the subtraction loop. *)
Inductive settled_call E im extra sc env M n a b t u V m R D x y r payload :
    arena -> list allocation_action -> arena -> Prop :=
| CopyRejected : forall h d s e count j,
    planned_local E h n t a d (State M n) = Some (Raised s e) ->
    memory s = M -> only_allocation e -> refused_copy E h n t (next s) e ->
    predict_copy E h n t = CopyStops count j e -> count < length R ->
    settled_call E im extra sc env M n a b t u V m R D x y r payload
      h (refusal_events E h t count) (after_refusal h count)
| CopyAccepted : forall h d s t' ps trace final local order,
    planned_local E h n t a d (State M n) = Some (Returned s (RVal (VObj s_table [(s_root,owner_of t')]))) ->
    copy_of t t' -> rows t' = enc_terms R -> NoDup (preorder t') ->
    place_nodes E (inventory h) (length R) = Some ps -> physical E (inventory h) ps ->
    copy_receipt E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps payload
      trace final local ->
    Permutation local order ->
    settled_call E im extra sc env M n a b t u V m R D x y r payload
      h (trace ++ relinquish order) (Arena (serial final) (active h)).

Theorem settled_exists : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  forall h sc env, audit_events log = Some h ->
  exists events final, settled_call E im extra sc env M n a b t u V m R D x y r payload h events final.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth returned payload Success h sc env Log.
  destruct (observed_constructor E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h Log)
    as ([s z|s e| |] & [d Done] & Post);try contradiction.
  - specialize (Done d (le_n _)).
    destruct (observed_constructor_agreement E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Success _ _ _ _ sc env Log Done)
      as (t' & ps & -> & Tree & Rows & Unique & Plan & Blocks & Witness).
    destruct (copy_has_receipt E low under (owners_of V args) log ids data im extra h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps payload Witness)
      as (trace & final & local & Receipt).
    exists (trace ++ relinquish local),(Arena (serial final) (active h)).
    exact (CopyAccepted E im extra sc env M n a b t u V m R D x y r payload h d s t' ps trace final local local
      Done Tree Rows Unique Plan Blocks Receipt (Permutation_refl _)).
  - destruct Post as (Keep & Class & Abort & count & j & Price & Short & _).
    exists (refusal_events E h t count),(after_refusal h count).
    exact (CopyRejected E im extra sc env M n a b t u V m R D x y r payload h d s e count j
      (Done d (le_n _)) Keep Class Abort Price Short).
Qed.

Theorem settled_scope : forall E im extra sc env M n a b t u V m R D x y r payload h events last,
  settled_call E im extra sc env M n a b t u V m R D x y r payload h events last -> arena_ok h ->
  scoped_run h events last [] /\ serial last <= serial h + length R + length D.
Proof.
  intros E im extra sc env M n a b t u V m R D x y r payload h events last Run Ok.
  destruct Run as [h d s e count j Done Keep Class Abort Price Short|
     h d s t' ps trace final local order Done Tree Rows Unique Plan Blocks Receipt P].
  - split;[exact (predicted_release _ _ _ _ _ _ _ _ Abort Price)|].
    cbn [after_refusal serial]. lia.
  - pose proof (copy_scope E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps payload trace final local Receipt Ok) as Scoped.
    split;[exact (scoped_dispose _ _ _ _ Scoped _ P)|].
    exact (proj2 (proj1 (copy_count E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps payload trace final local Receipt Rows))).
Qed.
