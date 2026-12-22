From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesSpan.
From CppL Require Import NativeTypeAdmission.
From CppL Require Import NativeKernelFromTypesInputs.
From CppL Require Import NativeKernelFromTypesOrders NativeKernelScheduledTruth.
From CppL Require Import NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelIntegerFactoryFrame NativeKernelPredicateRuns NativeKernelFromTypesVerified NativeKernelExistentialPartition.
From CppL Require Import NativeCxxParameterCell.
From CppL Require Import NativeKernelFromTypesLocals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition convert_with k base (before : list value) p (h : environment -> exec rv) :=
  with_cell (V_index k) (fun r =>
    with_cell (VSpan base (List.length before) 2) (fun t =>
      with_cell (VPtr (Some p)) (fun z => h (convert_env r t z)))).

Lemma convert_close : forall M n k base before p h P X,
  pure (h (convert_locals n)) (memory (convert_cells M n k base before p)) (S (S (S n))) P X ->
  pure (convert_with k base before p h) M n P X.
Proof. intros. apply close_pure_cell,close_pure_cell,close_pure_cell. exact H. Qed.

Theorem convert_run : forall E sc M n k base before after p F w s,
  below n M -> convert_storage M base before after F w s ->
  fetch M p = Some (floating_object F) -> fits_index k -> fits_width w ->
  forall h : environment -> exec rv,
    predicate_run E sc (convert_locals n) convert_row_id convert_args (h (convert_locals n)) ->
    pure (convert_with k base before p h) M n (convert_verified k F w s) only_allocation.
Proof.
  intros * B Get Obj K W h Plan.
  pose proof (convert_local_inputs M n k base before after p F w s B Get Obj K W) as Input.
  pose proof (proj2 (convert_extend M n k base before p B)) as Fresh.
  apply convert_close. destruct Plan as [Eq|(order & run & Arr & Eq)];rewrite Eq.
  - exact (proj1 (conversion_verified E sc _ _ _ _ _ _ _ _ _ _ _ Fresh Input)).
  - apply NativeCxxOrderBridge.pure_begun. intros j Le.
    exact (proj2 (conversion_verified E sc _ _ _ _ _ _ _ _ _ _ _ (below_later _ _ _ Fresh Le) Input)
      order run Arr).
Qed.

Theorem live_conversion : forall E sc M n k base before after F w s,
  below n M -> convert_storage M base before after F w s -> fits_index k -> fits_width w ->
  exists p, root p = root base /\ format_projection M p base before F /\
    forall h : environment -> exec rv,
      predicate_run E sc (convert_locals n) convert_row_id convert_args (h (convert_locals n)) ->
      pure (convert_with k base before p h) M n (convert_verified k F w s) only_allocation.
Proof.
  intros * B Get K W.
  destruct (convert_format_place _ _ _ _ _ _ _ Get) as (p & Root & Obj & View).
  exists p. split;[exact Root|]. split;[exact View|].
  exact (convert_run E sc M n k base before after p F w s B Get Obj K W).
Qed.
