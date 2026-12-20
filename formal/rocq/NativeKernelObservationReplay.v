From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands NativeKernelNestedCheck.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationImage NativeKernelAllocationPacking
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelNodeRetry.
From CppL Require Import NativeKernelTableRead NativeKernelTreeRead NativeKernelOrderedTableHistory NativeKernelMemoryImage.
From CppL Require Import NativeKernelObservedLedger NativeKernelExpressionImage NativeKernelGrantOwnership NativeKernelCellTickets.
From CppL Require Import NativeKernelGrantSections.
From CppL Require Import NativeKernelOwnerTickets NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelBorrowedTickets NativeKernelImageSlices NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelObservedSections NativeKernelAllocationSnapshot.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observation_later : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall k, m <= k ->
  observe_pair E low under args log ids data V k p q M n a b = Some (im,extra,decoded).
Proof.
  intros * Scan k Time. apply observation_exact in Scan as [Image Check].
  apply observation_exact. split;[exact Image|].
  destruct decoded as [[[[R x] l] [[D y] r]] [t u]].
  apply check_nested_exact in Check as [Live Rest]. apply check_nested_exact.
  split;[exact (stacked_later _ _ _ Live Time)|exact Rest].
Qed.

Theorem observation_after : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall tail final k, audit_events (log ++ tail) = Some final -> m <= k ->
  (Forall (keeps ids) tail <->
    exists more, observe_pair E low under args (log ++ tail) ids data V k p q M n a b =
      Some (im,more,decoded)).
Proof.
  intros * Scan tail final k End Time.
  pose proof (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan k Time) as Next.
  apply observation_exact in Next as [Image Check].
  rewrite (recorded_after _ _ _ _ _ _ _ _ _ _ _ Image End). split.
  - intros [more Last]. exists more. apply observation_exact. exact (conj Last Check).
  - intros [more Last]. apply observation_exact in Last as [New _]. now exists more.
Qed.

Theorem observation_stable : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall tail k im' other result, m <= k ->
  observe_pair E low under args (log ++ tail) ids data V k p q M n a b = Some (im',other,result) ->
  im = im' /\ decoded = result /\ Forall (keeps ids) tail.
Proof.
  intros * Scan tail k im' other result Time After.
  apply observation_exact in After as [End Check'].
  pose proof (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan k Time) as Next.
  apply observation_exact in Next as [Image Check].
  destruct (image_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Image End) as [-> Keeps].
  split;[reflexivity|]. split;[congruence|exact Keeps].
Qed.

Theorem observation_restore : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall tail heap final k, audit_events log = Some heap ->
  replay_events heap tail = Some final -> active final = active heap -> m <= k ->
  observe_pair E low under args (log ++ tail) ids data V k p q M n a b = Some (im,extra,decoded).
Proof.
  intros * Scan tail heap final k Log Run Same Time.
  pose proof (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan k Time) as Next.
  apply observation_exact in Next as [Image Check].
  apply observation_exact. split;[|exact Check].
  exact (same_live_image _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run Same).
Qed.

Theorem observation_released : forall E low under args log ids data V k p q M n a b tail id addr,
  In id ids -> In (DropBlock id addr) tail ->
  observe_pair E low under args (log ++ tail) ids data V k p q M n a b = None.
Proof.
  intros * Member Release. unfold observe_pair.
  now rewrite (reject_released _ _ _ _ _ _ _ _ _ _ Member Release).
Qed.

Theorem observation_expired : forall E low under args log ids data V m p q M n a b,
  expired (State V m) p \/ expired (State V m) q ->
  observe_pair E low under args log ids data V m p q M n a b = None.
Proof.
  intros * Stale. unfold observe_pair.
  destruct (recorded_image _ _ _ _ _ _ _) as [[im extra]|];[|reflexivity].
  unfold check_nested. destruct (_ && _);[|reflexivity].
  destruct Stale as [Old|Old];pose proof (expired_nested under _ _ Old) as Missing;
    cbn [memory] in Missing;rewrite Missing;[reflexivity|].
  destruct (read_nested under V p) as [[[] l]|];reflexivity.
Qed.
