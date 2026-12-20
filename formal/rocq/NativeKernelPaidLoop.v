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
From CppL Require Import NativeKernelTableInventory.
From CppL Require Import NativeKernelOpenInventory.
From CppL Require Import NativeKernelLoggedSubscript.
From CppL Require Import NativeKernelBookedEntry.
From CppL Require Import NativeKernelTicketDelta.
From CppL Require Import NativeKernelEntryHistory.
From CppL Require Import NativeKernelTableLedger.
From CppL Require Import NativeKernelPaidTraversal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Theorem paid_loop : forall E lower reserve heap tag f a c b d g h t u M n V m R D,
  two_tables heap lower reserve tag f t u ->
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D ->
  exists steps s w how,
    (exists actions full tag' loc' last g',
      table_log E lower reserve u heap tag f t steps actions full tag' loc' last /\
      term_pair E loc' a c b d g' h last u s w) /\
    intervals m n steps /\ bounded_log m n (next w) (next s) steps /\
    (exists k, n <= k /\ managed E (automatic E reserve) a c b d h u 0 (State M k) (State V m) steps) /\
    ends (source_loop E a b steps) (State M n) (exit_at s how) /\
    (forall F, Forall (routed F) steps -> ends (checker_loop E F c d h) (State V m) (exit_at w how)) /\
    walk_result E a c b d h u R D steps s w how.
Proof.
  intros E lower reserve heap tag f a c b d g h t u M n V m R D Frame Pair BV Rows Inc Fit Donor Good.
  pose proof Pair as [_ [_ [_ [_ [U Bound _ Lookup]]]]].
  cbn [memory] in Lookup.
  destruct (begin_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M n b u _ _ U Bound)
    as [[[M1 n1] r| | |] [Begin Post]]; try contradiction.
  destruct Post as [Mem [Time ->]]. cbn [memory next] in Mem, Time. subst M1.
  destruct (end_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M n1 b)
    as [[[M2 n2] r| | |] [End Post]]; try contradiction.
  destruct Post as [Mem [Later ->]]. cbn [memory next] in Mem, Later. subst M2.
  destruct (paid_rows D E lower reserve heap tag f a c b d g h t u M n2 V m 0 R Frame
    (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ n2 Pair ltac:(lia)) BV Rows Inc Fit Donor Good)
    as (steps & s & w & how & Records & Times & Bounds & Src & Left & Right & Result).
  assert (Range : intervals m n steps).
  { cbn [next] in Times. eapply earlier_intervals; [exact Times|lia|lia]. }
  exists steps,s,w,how. split;[exact Records|]. split; [exact Range|]. split.
  { destruct Bounds as [M0 [N0 Tail]]. cbn [next] in M0,N0. split; [exact M0|]. split; [lia|exact Tail]. }
  split; [exists n2; split; [lia|exact Src]|]. split.
  - eapply completed_chain; [exact Begin|]. eapply completed_chain; [exact End|exact Left].
  - split; [|exact Result]. intros F Route.
    assert (Read : ends (load (at_cell d)) (State V m)
      (Returned (State V m) (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows u)))).
    { exists 0. intros k _. unfold load. cbn [memory]. rewrite (fetch_cell _ _ _ _ Lookup). reflexivity. }
    eapply completed_chain; [exact Read|]. cbv beta iota. rewrite Donor, length_terms. exact (Right _ Route).
Qed.

Definition close_events tag f t how :=
  match how with
  | Continue => []
  | _ => relinquish (tickets tag f (cells t))
  end.

Definition close_arena full lower how :=
  match how with
  | Continue => full
  | _ => Arena (serial full) lower
  end.

Definition logged_end E lower reserve u heap tag f t steps a c b d h pre view how s w :=
  exists actions full tag' loc' last g',
    table_log E lower reserve u heap tag f t steps actions full tag' loc' last /\
    term_pair E loc' a c b d g' h last u pre view /\
    memory s = kept how (memory pre) (drop a (dropped last (memory pre))) /\
    memory w = kept how (memory view) (drop c (memory view)).

Theorem close_log : forall full lower reserve tag f last u how,
  two_tables full lower reserve tag f last u ->
  replay_events full (close_events tag f last how) = Some (close_arena full lower how).
Proof.
  intros * Frame. destruct how;[reflexivity| |];
    exact (two_release _ _ _ _ _ _ _ Frame _ (Permutation_refl _)).
Qed.

Theorem close_ownership : forall full lower reserve tag f last u how,
  two_tables full lower reserve tag f last u ->
  owns_prefix (close_arena full lower how) lower
    (match how with Continue => tickets tag f (cells last) | _ => [] end).
Proof.
  intros * Frame. pose proof (replay_preserves _ _ _ (two_tables_ok _ _ _ _ _ _ _ Frame)
    (close_log _ _ _ _ _ _ _ how Frame)) as Ok.
  destruct how;[exact (proj1 Frame)| |];exact (owns_empty _ Ok).
Qed.

Theorem trail_closed : forall E lower reserve u heap tag f t steps changes full tag' loc' last how,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  replay_events heap (changes ++ close_events tag' loc' last how) =
    Some (close_arena full lower how) /\
  Forall (keeps (map fst lower)) (changes ++ close_events tag' loc' last how).
Proof.
  intros * Trail.
  pose proof (trail_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) as Before.
  pose proof (trail_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) as After.
  assert (End : replay_events heap (changes ++ close_events tag' loc' last how) =
    Some (close_arena full lower how)).
  { rewrite replay_append,(trail_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail).
    exact (close_log _ _ _ _ _ _ _ _ After). }
  split;[exact End|].
  exact (still_live_not_dropped _ _ _ _ (two_tables_ok _ _ _ _ _ _ _ Before) End
    (prefix_member _ _ _ (close_ownership _ _ _ _ _ _ _ _ After))).
Qed.
