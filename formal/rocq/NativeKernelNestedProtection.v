(* Keep the original caller allocations in the exclusion set for
   every grant, including when both operands designate the donor.
   The donor also occurs in the live pair. Rechecking an occupied
   block is harmless for the availability test. *)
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
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelNestedDonor
  NativeKernelSubtractComparison NativeKernelImageSubtract NativeKernelImagePacking
  NativeKernelImageExecution NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedCheck NativeKernelNestedReplay NativeKernelSubtractionInputs
  NativeKernelCallerLifetime NativeKernelExpressionExit NativeKernelTablePairRead
  NativeKernelSubtractDecision NativeKernelExpressionImage NativeKernelNodeCapacity.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition full_replay E im sc env b u V m R D x y payload s t' :=
  let k := next s in let start := install_tree (memory s) k t' in
  let checker := install_map (memory (install_map V m u)) (S m) t' in
  matching_runs E (allocations im) sc env k (S m) b m 0 u
    (memory start) (S k) (memory checker) (S (S m)) R D x y payload.

Theorem protect_copy : forall E im sc env n f reserve b u V m R D x y payload s t',
  increasing R -> increasing D -> difference_fits R D x y ->
  payload = enc_expression (subtract_rows D R) (x-y) ->
  rows t' = enc_terms R -> rows_fit R -> rows u = enc_terms D -> rows_fit D ->
  fits_wide x -> fits_wide y -> below (S m) (memory (install_map V m u)) ->
  copy_result E reserve sc env n f b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ->
  forall ps, place_nodes E (map f (cells u) ++ reserve) (length (cells t')) = Some ps ->
  full_replay E im sc env b u V m R D x y payload s t'.
Proof.
  intros * I J Fit Value Rows FR Donor FD X Y Bound Copy ps Placed.
  unfold copy_result in Copy. cbv zeta in Copy. rewrite Placed in Copy.
  destruct Copy as (_ & _ & Pair & _).
  assert (Next : below (S (S m)) (memory (install_map (memory (install_map V m u)) (S m) t'))).
  { apply below_cons; [eapply below_le; [exact Bound|lia]|lia]. }
  unfold full_replay. eapply managed_comparison; [exact I|exact J|exact Fit|exact Value|].
  exact (managed_report E (automatic E (allocations im)) sc env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Pair Next Rows FR Donor FD X Y).
Qed.

Theorem protected_replay : forall E low under args im V m p q M n a b R x l D y r t u
    depth returned payload sc env,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) ->
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some (Returned returned (expression_success payload)) ->
  wp (copy_local E a)
    (fun s z => exists t',
      z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      copy_space E im (length (cells t')) /\
      (forall ps, place_nodes E (allocations im) (length (cells t')) = Some ps ->
        full_replay E im sc env b u V m R D x y payload s t'))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Check Done.
  destruct (nested_execution E low under args im V m p q M n a b R x l D y r t u Check)
    as (o & _ & Unique & Exit & _).
  specialize (Unique _ _ Done). subst o.
  destruct Exit as [_ [[Value [Fit _]]|[err [Bad _]]]]; [|discriminate].
  injection Value as Value.
  apply check_nested_exact in Check as (Live & Read & L & H & Ready & Bound & T & Rows & U & Donor & _).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & FR & X & _).
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get' At') as (_ & _ & FD & Y & _).
  destruct (local_donor _ _ _ _ (stacked_below _ _ Live) Donor) as [More Map].
  destruct (nested_table E low under V args im q r D y u M n b m 0 (memory (install_map V m u)) (S m)
    Read Get' At' Ready U Bound Donor Map) as [Rep [All Perm]].
  eapply wp_mono; [exact (copy_automatic E (surrounding im r D) sc env
    (nested_mapping im r D u) M n a b t u m 0 (memory (install_map V m u)) (S m)
    R D x y T Rep All More Rows FR Donor FD X Y)| |].
  - intros s z (copy & Ret & Tree & Terms & Managed). exists copy.
    split; [exact Ret|]. split; [exact Tree|]. split; [exact Terms|].
    split; [exact (image_space E _ im _ All Perm)|]. intros ps Plan.
    eapply (protect_copy E im sc env n (nested_mapping im r D u) (surrounding im r D)
      b u V m R D x y payload s copy I J Fit Value Terms FR Donor FD X Y More Managed ps).
    now rewrite (packing_permutation _ E _ _ Perm).
  - intros s e Bad. exact Bad.
Qed.
