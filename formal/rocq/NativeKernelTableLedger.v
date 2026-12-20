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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

(* The next step uses the exact arena, addresses and allocation
   numbers left by its predecessor. A refusal is terminal. *)
Inductive table_log E lower reserve u :
  arena -> (nat -> nat) -> (nat -> block) -> tree ->
  list trial -> list allocation_action ->
  arena -> (nat -> nat) -> (nat -> block) -> tree -> Prop :=
| NoWork : forall heap tag f t, two_tables heap lower reserve tag f t u ->
    table_log E lower reserve u heap tag f t [] [] heap tag f t
| NoGrant : forall heap tag f t m j e,
    two_tables heap lower reserve tag f t u ->
    serves_node (charged_policy E reserve f t u) j = Some e ->
    (serves_node E j <> None \/ ~space_for E (inventory heap) 1) ->
    table_log E lower reserve u heap tag f t
      [Trial (charged_policy E reserve f t u) (Some (m,j))] [] heap tag f t
| NextCell : forall heap tag f t n R v mid tag' loc' last changes event
    steps actions full final_tag final_loc final_tree,
    two_tables heap lower reserve tag f t u ->
    served_entry (charged_policy E reserve f t u) (has_key v R) event ->
    cell_history E reserve lower heap tag f t u n R v mid tag' loc' last changes ->
    table_log E lower reserve u mid tag' loc' last steps actions full final_tag final_loc final_tree ->
    table_log E lower reserve u heap tag f t
      (Trial (charged_policy E reserve f t u) event :: steps) (changes ++ actions)
        full final_tag final_loc final_tree.

Theorem trail_origin : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  two_tables heap lower reserve tag f t u.
Proof. intros * Trail. destruct Trail;assumption. Qed.

Theorem trail_destination : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  two_tables full lower reserve tag' loc' last u.
Proof. intros * Trail. induction Trail;assumption. Qed.

Theorem trail_replay : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  replay_events heap changes = Some full.
Proof.
  intros * Trail. induction Trail;try reflexivity.
  match goal with H : cell_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    rewrite replay_append,(proj1 (history_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) end.
  assumption.
Qed.

Lemma count_append : forall a b, grant_count (a ++ b) = grant_count a + grant_count b.
Proof.
  induction a as [|[id b|id addr] a IH];intros more;cbn [grant_count app];try reflexivity;now rewrite IH.
Qed.

Lemma drop_count_bound : forall heap lower reserve tag f t u i x last full actions,
  refund heap lower reserve tag f t u i x last full actions ->
  grant_count actions = 0 /\ length actions <= 1.
Proof.
  intros * [_ [_ [[_ ->]|[_ [_ [-> _]]]]]];split;cbn;lia.
Qed.

Lemma addition_count : forall E reserve n t u heap tag loc found z i t' full tag' loc' actions,
  open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions ->
  length actions = grant_count actions /\ length actions <= 1 /\
  length (cells t') = length (cells t) + length actions.
Proof.
  intros * Log. unfold open_log in Log. destruct found.
  - destruct Log as (-> & _ & _ & _ & ->). cbn. lia.
  - destruct Log as (j & _ & _ & _ & _ & -> & -> & _).
    pose proof (Permutation_length (insert_permutation _ (cells t) i z)) as Size.
    cbn [length grant_count] in *. lia.
Qed.

Theorem history_balance : forall E reserve lower heap tag f t u n R v full tag' loc' last actions,
  cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions ->
  length actions <= 2 /\ grant_count actions <= 1 /\
  length (cells last) + length actions = length (cells t) + 2 * grant_count actions.
Proof.
  intros * (opened & x & mid & adds & drops & -> & Add & _ & _ & Drop).
  pose proof (addition_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Add) as A.
  pose proof (drop_count_bound _ _ _ _ _ _ _ _ _ _ _ _ Drop) as B.
  pose proof (refund_size _ _ _ _ _ _ _ _ _ _ _ _ Drop) as C.
  rewrite length_app,count_append. lia.
Qed.

Theorem trail_balance : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  length changes <= 2 * length steps /\ grant_count changes <= length steps /\
  length (cells last) + length changes = length (cells t) + 2 * grant_count changes.
Proof.
  intros * Trail. induction Trail;cbn [length grant_count];try lia.
  match goal with H : cell_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (history_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as One end.
  rewrite length_app,count_append. lia.
Qed.
