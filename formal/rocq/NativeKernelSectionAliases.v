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
From CppL Require Import NativeKernelScopedRecovery NativeKernelScopedReservations NativeKernelEventCosts NativeKernelGrantUnwind NativeKernelCallerAccount NativeKernelIssuedGrants NativeKernelSelectionFrame.
From CppL Require Import NativeKernelObservationReplay.
From CppL Require Import NativeKernelObservedReservations NativeKernelExpressionIntervals.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma section_index : forall ids start count i id,
  nth_error (section_ids ids start count) i = Some id ->
  i < count /\ nth_error ids (start + i) = Some id.
Proof.
  intros * Hit. unfold section_ids in Hit.
  rewrite nth_error_firstn in Hit. destruct (Nat.ltb i count) eqn:Bound;[|discriminate].
  split;[now apply Nat.ltb_lt|]. now rewrite <- nth_error_skipn.
Qed.

Lemma separate_sections : forall ids a n b m, NoDup ids ->
  a + n <= b \/ b + m <= a ->
  forall id, In id (section_ids ids a n) -> ~ In id (section_ids ids b m).
Proof.
  intros * Unique Gap id Left Right.
  apply In_nth_error in Left as [i A]. apply In_nth_error in Right as [j B].
  destruct (section_index _ _ _ _ _ A) as [L X]. destruct (section_index _ _ _ _ _ B) as [H Y].
  assert (a + i = b + j).
  { apply (proj1 (NoDup_nth_error _) Unique);[apply nth_error_Some;congruence|congruence]. }
  lia.
Qed.

Theorem observed_ids_unique : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  NoDup ids /\ (forall id, In id ids -> ~ In id (map fst extra)).
Proof.
  intros * Scan. apply observation_exact in Scan as [Image _].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as (h & chosen & Audit & Pick & _).
  pose proof (gathered_keys _ _ _ _ (proj1 (proj2 (audited_arena _ _ Audit))) Pick) as Distinct.
  split;[exact (nodup_app_left _ _ Distinct)|].
  intros id Member. exact (nodup_app_apart _ _ _ Distinct Member).
Qed.

Theorem same_borrowed_tickets : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  a = b -> R = D /\ x = y /\ l = r /\ t = u /\
    borrowed_tickets ids im l R t = borrowed_tickets ids im r D u.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Same.
  destruct (observation_shared E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as [Alias Equal].
  pose proof (proj2 (same_expression_exact _ _) (proj1 Alias Same)) as Shared.
  apply observation_exact in Scan as [_ Check].
  apply check_nested_exact in Check as (_ & _ & L & H & _).
  destruct (shared_expression_read _ _ _ _ _ _ _ _ _ _ Shared L H) as [-> [-> ->]].
  rewrite (Equal Same). repeat split.
Qed.

Theorem distinct_borrowed_ids : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  a <> b -> forall id, In id (borrowed_ids ids l R) -> ~ In id (borrowed_ids ids r D).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Diff.
  pose proof (proj1 (observed_ids_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)) as Unique.
  pose proof (proj1 (observation_shared E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)) as Alias.
  apply observation_exact in Scan as [_ Check].
  apply check_nested_exact in Check as (_ & _ & L & H & _).
  assert (Apart : same_expression p q = false).
  { destruct (same_expression p q) eqn:Eq;[|reflexivity].
    exfalso. apply Diff. apply Alias. now apply same_expression_exact. }
  exact (separate_sections _ _ _ _ _ Unique (row_intervals _ _ _ _ _ _ _ _ _ _ L H Apart)).
Qed.

Theorem distinct_borrowed_tags : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  a <> b -> forall i j, In i (cells t) -> In j (cells u) ->
    borrowed_tag ids l R t i <> borrowed_tag ids r D u j.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Diff i j Left Right Eq.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Trace & _).
  destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [First Second].
  apply (distinct_borrowed_ids E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Diff (borrowed_tag ids l R t i)).
  - rewrite <- (snapshot_ids _ _ _ _ _ _ _ First). now apply in_map.
  - rewrite Eq,<- (snapshot_ids _ _ _ _ _ _ _ Second). now apply in_map.
Qed.

Theorem cell_ticket_alias : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall i j, In i (cells t) -> In j (cells u) ->
  (borrowed_tag ids l R t i = borrowed_tag ids r D u j <-> i = j).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan i j Left Right.
  destruct (Nat.eq_dec a b) as [Same|Apart].
  - destruct (same_borrowed_tickets E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Same) as [-> [_ [-> [-> _]]]].
    destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Trace & _).
    destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra D x r D y r u u
      Scan _ Trace) as [_ (more & Pick & _)].
    pose proof (gathered_keys _ _ _ _ (proj1 (proj2 (audited_arena _ _ Trace))) Pick) as Unique.
    rewrite <- (proj1 (gather_partition _ _ _ _ Pick)) in Unique.
    unfold borrowed_tickets in Unique. rewrite ticket_ids in Unique.
    split;[|now intros ->]. intros Eq.
    apply In_nth_error in Left as [a0 A]. apply In_nth_error in Right as [b0 B].
    assert (a0 = b0).
    { apply (proj1 (NoDup_nth_error _) (nodup_app_left _ _ Unique)).
      - rewrite length_map. apply nth_error_Some. congruence.
      - rewrite !nth_error_map,A,B. cbn [option_map]. now rewrite Eq. }
    subst b0. congruence.
  - split.
    + intro Eq. exact (False_rect _ (distinct_borrowed_tags E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Apart i j Left Right Eq)).
    + intros ->. pose proof (observation_distinct E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan Apart) as Distinct.
      exfalso. exact (nodup_app_apart _ _ _ Distinct (or_intror Left) (or_intror Right)).
Qed.
