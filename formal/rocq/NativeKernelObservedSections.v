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
From CppL Require Import NativeKernelObjects.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observed_ranges : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  increasing R /\ rows_fit R /\ fits_wide x /\ increasing D /\ rows_fit D /\ fits_wide y.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan.
  apply observation_exact in Scan as [Image Check].
  apply check_nested_exact in Check as (Live & Read & L & H & Ready & Bound & T & Rows & U & Donor & Own).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & FR & X & Size).
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get' At') as (_ & _ & FD & Y & Size').
  exact (conj I (conj FR (conj X (conj J (conj FD Y))))).
Qed.

Theorem observed_snapshots : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall heap, audit_events log = Some heap ->
  table_snapshot heap ids im extra l R t /\ table_snapshot heap ids im extra r D u.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan heap Trace.
  apply observation_exact in Scan as [Image Check].
  apply check_nested_exact in Check as (Live & Read & L & H & Ready & Bound & T & Rows & U & Donor & Own).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (table_owned _ _ _ _ _ T))) as Left.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (table_owned _ _ _ _ _ U))) as Right.
  exact (conj (snapshot_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Trace Get At Left Rows)
    (snapshot_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Trace Get' At' Right Donor)).
Qed.

Theorem observed_members : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  (forall z, In z (cells t) -> survives (borrowed_tag ids l R t z) (nested_mapping im l R t z) log) /\
  (forall z, In z (cells u) -> survives (borrowed_tag ids r D u z) (nested_mapping im r D u z) log).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (heap & Trace & _).
  destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [Left Right].
  split; intros z Member;apply (proj1 (surviving_grants _ _ Trace _ _)).
  - exact (snapshot_live _ _ _ _ _ _ _ Left z Member).
  - exact (snapshot_live _ _ _ _ _ _ _ Right z Member).
Qed.

Theorem observed_identity : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall heap, audit_events log = Some heap ->
  (forall z, In z (cells t) ->
    exists rest, take_grant (borrowed_tag ids l R t z) (active heap) =
      Some (nested_mapping im l R t z,rest)) /\
  (forall z, In z (cells u) ->
    exists rest, take_grant (borrowed_tag ids r D u z) (active heap) =
      Some (nested_mapping im r D u z,rest)).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan heap Trace.
  destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [Left Right].
  destruct (audited_arena _ _ Trace) as [_ [Unique _]].
  split; intros z Member;apply take_member;try exact Unique.
  - exact (snapshot_live _ _ _ _ _ _ _ Left z Member).
  - exact (snapshot_live _ _ _ _ _ _ _ Right z Member).
Qed.

Theorem observed_sections : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  length (borrowed_ids ids l R) = length R /\ length (borrowed_ids ids r D) = length D.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (heap & Trace & _).
  destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [Left Right].
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & _ & Rows & _ & Donor & _).
  rewrite <- (snapshot_ids _ _ _ _ _ _ _ Left),<- (snapshot_ids _ _ _ _ _ _ _ Right).
  rewrite !length_map. exact (conj (copied_count _ _ Rows) (copied_count _ _ Donor)).
Qed.
