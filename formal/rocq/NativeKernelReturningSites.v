From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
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
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
From CppL Require Import NativeKernelFloatingReplay NativeKernelComparisonExits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition step_body id f := format_body id f ++ step_sites id f.

Lemma step_split : forall id f, Permutation (body_sites f)
  (step_body id f ++ comparison_class id f ++ after_step id f).
Proof.
  intros id f. transitivity (format_body id f ++ comparison_class id f ++ after_comparisons id f).
  - exact (comparison_split id f).
  - unfold step_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (comparison_class id f ++ step_sites id f ++ after_step id f).
    + apply Permutation_app_head. exact (step_divide id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem step_partition : Permutation direct_calls
    (by_function (fun id f => step_body id f ++ comparison_class id f) ++ by_function after_step).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (step_split id f). Qed.

Theorem step_totals :
  (length direct_calls,length (by_function step_body),length (by_function comparison_class),
    length (by_function after_step)) = (974,867,107,0).
Proof. vm_compute. reflexivity. Qed.

(* The class of the step and the class behind it hold no site on the text that
   names the type before the call (step_sites_code, after_step_code): the calls
   of induction_step, f1 and f2 are static move sites, which the class of the
   static moves covers. A site of either class would be ready as it stands;
   there is none. *)
Definition step_ready id f p env st :=
  format_ready id f p env st \/ In p (step_sites id f).

Lemma step_member : forall id f p env st, step_ready id f p env st -> In p (step_body id f).
Proof.
  intros * [R|R];apply in_or_app;[left;exact (format_member _ _ _ _ _ R)|now right].
Qed.

Theorem step_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> step_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|Site] Src.
  - exact (format_result id f i es Owner E env M j t v B X Src).
  - exfalso. exact (step_sites_none id f (i,es) Owner Site).
Qed.

Definition returning_calls id f := step_body id f ++ after_step id f.
Definition classified_calls id f := returning_calls id f ++ comparison_class id f.

Theorem returning_split : forall id f, Permutation (body_sites f) (classified_calls id f).
Proof.
  intros id f. transitivity (step_body id f ++ comparison_class id f ++ after_step id f).
  - exact (step_split id f).
  - unfold classified_calls,returning_calls. rewrite <- app_assoc.
    apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Theorem classified_partition : Permutation direct_calls
    (by_function returning_calls ++ by_function comparison_class).
Proof. apply partition_by_function. exact returning_split. Qed.

Theorem classified_totals :
  (length direct_calls,length (by_function returning_calls),length (by_function comparison_class),
    length (by_function comparison_checked)) = (974,867,107,115).
Proof. vm_compute. reflexivity. Qed.

Theorem classified_member : forall id f p, In p (body_sites f) <->
  In p (returning_calls id f) \/ In p (comparison_class id f).
Proof.
  intros id f p. rewrite <- in_app_iff. split.
  - exact (Permutation_in p (returning_split id f)).
  - exact (Permutation_in p (Permutation_sym (returning_split id f))).
Qed.

Definition returning_ready id f i es env st :=
  step_ready id f (i,es) env st \/ In (i,es) (after_step id f).

Lemma returning_member : forall id f i es env st, returning_ready id f i es env st ->
  In (i,es) (returning_calls id f).
Proof.
  intros * [R|R];apply in_or_app;[left;exact (step_member _ _ _ _ _ R)|now right].
Qed.

Theorem returning_order : forall id f i es, In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> returning_ready id f i es env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|Site] Src.
  - exact (step_result id f i es Owner E env M j t v B X Src).
  - exfalso. exact (after_step_none id f (i,es) Owner Site).
Qed.
