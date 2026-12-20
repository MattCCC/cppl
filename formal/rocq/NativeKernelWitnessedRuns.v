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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Keep the same steps, delivery states and event trace for the
   reported source and checker runs. *)
Definition witnessed_runs E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload :=
  exists steps F pre view s w,
    (forall i step, nth_error steps i = Some step -> charge E reserve a c b d h u i step) /\
    Forall (routed F) steps /\
    let left := reported E E sc env x y (release_terms a) (source_loop E a b steps) in
    let right := reported E F sc env x y (free_cell c) (checker_loop E F c d h) in
    let account := accounted_end E low under owners log ids data im extra initial opens heap
      reserve u tag f t steps a c b d h pre view in
    (length steps = length D /\ payload = enc_expression (subtract_rows D R) (x-y) /\
      ends left (State M n) (Returned s None) /\ ends right (State V m) (Returned w None) /\
      walk_result E a c b d h u R D steps pre view Continue /\ account Continue s w R D) \/
    (exists e, rejected_request E reserve steps e /\
      ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e) /\
      walk_result E a c b d h u R D steps pre view (Failed e) /\ account (Failed e) s w R D).

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.

Theorem fitting_account : forall E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload,
  increasing R -> increasing D -> difference_fits R D x y ->
  payload = enc_expression (subtract_rows D R) (x-y) ->
  accounted_pair E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y ->
  witnessed_runs E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload.
Proof.
  intros * I J Good Value (steps & pre & view & how & s & w & Ledger & _ & _ & Routes & _ &
    (k & _ & Plan) & Walk & _ & _ & _ & Source & Checker & _).
  exists steps,(exit_policy E steps (after_clock how (next view)) (after_clock how (next pre)) x y how),
    pre,view,s,w. split;[exact (charged_steps _ _ _ _ _ _ _ _ _ _ _ Plan)|].
  split;[exact Routes|].
  pose proof (no_diagnostic_when_fitting _ _ _ _ _ _ _ _ _ _ _ _ _ x y I J Walk Good) as No.
  destruct (fitting_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y _ _ I J Good Plan Walk)
    as [[Done [Count End]]|(e & Done & Bad)]; subst how.
  - left. unfold delivered in Source,Checker. rewrite No in Source,Checker. rewrite End in Ledger.
    exact (conj Count (conj Value (conj Source (conj Checker (conj Walk Ledger))))).
  - right. exists e. exact (conj Bad (conj Source (conj Checker (conj Walk Ledger)))).
Qed.

Theorem witnessed_comparison : forall E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload,
  witnessed_runs E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload ->
  matching_runs E reserve sc env a c b d h u M n V m R D x y payload.
Proof.
  intros * (steps & F & pre & view & s & w & Plan & Routes & Post).
  exists steps,F,s,w. split;[exact Plan|]. split;[exact Routes|].
  destruct Post as [(Count & Value & Left & Right & _ & trace & final & local & _ & _ & _ & Output)|
    (e & Bad & Left & Right & _)].
  - destruct Output as (code & loc & last & g & _ & _ & Pair & Rows).
    left. split;[exact Count|]. split;[exact Left|]. split;[exact Right|].
    exists loc,g,last. exact (conj Pair (conj Value Rows)).
  - right. exists e. exact (conj Bad (conj Left Right)).
Qed.
