(* The charged requests and the compared exits belong to the same
   replay. Use the capacity test on the original image, before the
   copy has chosen any cell identities. *)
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
  NativeKernelProtectedGrants NativeKernelNestedProtection NativeKernelPlacedSubtract NativeKernelNodeCapacity NativeKernelSubtractDecision.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition guarded_runs E im sc env a c b d h u M n V m R D x y payload :=
  exists steps F s w,
    Forall (guarded_request E im) steps /\
    Forall (routed F) steps /\
    let source := reported E E sc env in
    let checker := reported E F sc env in
    let left := source x y (release_terms a) (source_loop E a b steps) in
    let right := checker x y (free_cell c) (checker_loop E F c d h) in
    (length steps = length D /\
     ends left (State M n) (Returned s None) /\
     ends right (State V m) (Returned w None) /\
     exists f g t, term_pair E f a c b d g h t u s w /\
       payload = enc_expression (subtract_rows D R) (x-y) /\
       rows t = enc_terms (subtract_rows D R)) \/
    (exists e, rejected_request E (allocations im) steps e /\
      ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e)).

Lemma grants_and_exits : forall E im sc env a c b d h u M n V m R D x y payload,
  matching_runs E (allocations im) sc env a c b d h u M n V m R D x y payload ->
  guarded_runs E im sc env a c b d h u M n V m R D x y payload.
Proof.
  intros * (steps & F & s & w & Charges & Rest).
  exists steps,F,s,w. split; [eapply guarded_steps; exact Charges|exact Rest].
Qed.

Definition placed_trace E im sc env b u V m R D x y payload s t' :=
  let k := next s in let start := install_tree (memory s) k t' in
  let checker := install_map (memory (install_map V m u)) (S m) t' in
  (exists ps, place_nodes E (allocations im) (length (cells t')) = Some ps /\
    length ps = length (cells t') /\ physical E (allocations im) ps) /\
  guarded_runs E im sc env k (S m) b m 0 u
    (memory start) (S k) (memory checker) (S (S m)) R D x y payload.

Theorem guarded_replay : forall E low under args im V m p q M n a b R x l D y r t u
    depth returned payload sc env,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) ->
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some (Returned returned (expression_success payload)) ->
  suffix_check E (allocations im) (length R) = true ->
  wp (copy_local E a)
    (fun s z => exists t',
      z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      placed_trace E im sc env b u V m R D x y payload s t')
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Check Done Capacity.
  eapply wp_mono; [exact (protected_replay E low under args im V m p q M n a b R x l D y r t u
    depth returned payload sc env Check Done)| |].
  - intros s z (copy & Ret & Tree & Rows & Space & Run).
    exists copy. split; [exact Ret|]. split; [exact Tree|]. split; [exact Rows|].
    destruct (suffix_capacity _ _ _ Capacity) as [ps Plan].
    rewrite <- (copied_count _ _ Rows) in Plan. split.
    + exists ps. split; [exact Plan|]. unfold copy_space in Space. now rewrite Plan in Space.
    + exact (grants_and_exits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Run ps Plan)).
  - intros s e Bad. exact Bad.
Qed.
