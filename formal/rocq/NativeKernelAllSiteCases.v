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
From CppL Require Import NativeKernelReturningSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A checked plan has a unique eventual exit. Both exit cases preserve
   the caller's heap and the fresh-cell counter is monotone. *)
Theorem checked_unique : forall m M n Q, checked_exit M n Q m ->
  forall j, n <= j -> exists o, valid_call_exit M j Q o /\
    forall v, ends m (State M j) v <-> v = o.
Proof.
  intros * Run j Ge. destruct (Run j Ge) as [[o End] All].
  exists o. split;[exact (All o End)|]. intros v. split;[|intros ->;exact End].
  destruct End as [d O]. intros [h V]. specialize (O (d+h) ltac:(lia)).
  rewrite (V (d+h) ltac:(lia)) in O. now injection O.
Qed.

Lemma checked_defined : forall m M n Q, checked_exit M n Q m ->
  forall j, n <= j -> ~ ends m (State M j) Undefined /\ ~ ends m (State M j) Terminated.
Proof.
  intros * Run j Ge. destruct (Run j Ge) as [_ All].
  split;intro X;specialize (All _ X);inversion All.
Qed.

Lemma checked_memory : forall m M n Q, checked_exit M n Q m ->
  forall j, n <= j ->
    (forall s r, ends m (State M j) (Returned s r) -> memory s = M /\ j <= next s /\ Q r) /\
    (forall s e, ends m (State M j) (Raised s e) ->
      memory s = M /\ j <= next s /\ substitution_fails e).
Proof.
  intros * Run j Ge. destruct (Run j Ge) as [_ All]. split.
  - intros s r R. specialize (All _ R). inversion All;subst;auto.
  - intros s e R. specialize (All _ R). inversion All;subst;auto.
Qed.

Definition checked_family E f env M n i es mode Q :=
  checked_coverage E f env i es mode /\
  forall m, checked_plan E f env i es mode m -> checked_exit M n Q m.

Theorem checked_family_source : forall E f env M n i es mode Q,
  checked_family E f env M n i es mode Q ->
  checked_exit M n Q (row_source E f env i es).
Proof. intros * [[Original _] Run]. exact (Run _ Original). Qed.

Theorem checked_family_runs : forall E f env M n i es mode Q,
  checked_family E f env M n i es mode Q ->
  forall m, checked_plan E f env i es mode m -> forall j, n <= j ->
  (exists o, valid_call_exit M j Q o /\ forall v, ends m (State M j) v <-> v = o) /\
  ~ ends m (State M j) Undefined /\ ~ ends m (State M j) Terminated.
Proof.
  intros * [_ Run] m Plan j Ge. specialize (Run m Plan).
  exact (conj (checked_unique _ _ _ _ Run j Ge) (checked_defined _ _ _ _ Run j Ge)).
Qed.

Definition returned_in_order E f env M n i es :=
  forall t y, ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M n) (Returned t y) ->
    let us := entry_roles E (kernel E) f env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        ends (run (kernel E i)) (NativeCxxOrderBridge.started us (State M n)) (Returned t y).

Theorem ordered_result_unique : forall E f env M n i es,
  returned_in_order E f env M n i es ->
  forall t y, ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M n) (Returned t y) ->
  forall order run, arranged rv (entry_roles E (kernel E) f env es) order run ->
    forall o, ends (run (kernel E i))
      (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) (State M n)) o <->
    o = Returned t y.
Proof.
  intros * All t y Source order run Plan o.
  pose proof (proj2 (All t y Source order (arrangement_permutation _ _ _ _ Plan)) run Plan) as End.
  split;[|intros ->;exact End].
  destruct End as [d R]. intros [h V]. specialize (R (h+d) ltac:(lia)).
  rewrite (V (h+d) ltac:(lia)) in R. now injection R.
Qed.

Theorem all_site_cases : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  (In (i,es) (returning_calls id f) /\
    forall E env M j, below j M -> returning_ready id f i es env (State M j) ->
      returned_in_order E f env M j i es) \/
  (In (i,es) (comparison_class id f) /\ In (i,es) (comparison_checked id f) /\
    forall E env M j, below j M -> comparison_ready id f i es env M ->
      exists mode Q, comparison_mode id f i es env M mode /\ checked_family E f env M j i es mode Q).
Proof.
  intros * Owner Site. destruct (proj1 (classified_member id f (i,es)) Site) as [A|B].
  - left. split;[exact A|]. intros E env M j Fresh Ready t v.
    exact (returning_order id f i es Owner E env M j t v Fresh Ready).
  - right. split;[exact B|]. split;[exact (comparison_class_checked id f _ B)|].
    intros E env M j Fresh Ready.
    exact (comparison_exits id f i es E env M j Owner Fresh Ready).
Qed.
