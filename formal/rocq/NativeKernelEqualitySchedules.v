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
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive equation_input env M F : list expr -> prop -> Prop :=
| NegationInput : forall a p o, negation_input env M a p o F ->
    equation_input env M F negation_args (negation_equation o F)
| DivisionInput : forall a w s, division_input env M a w s ->
    equation_input env M F division_args (division_equation w s).

Theorem equation_schedule : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (equation_sites id f) ->
  forall E env M n F P, below n M -> equation_input env M F es P ->
    planned_prop E (scope_of f) env M n F 17 (ECall (EFunction i) es) P.
Proof.
  intros * Owner Site E env M n F P B Input.
  pose proof (equation_resolves _ _ _ _ Owner Site) as Scope.
  destruct (equation_shape _ _ _ _ Owner Site) as [-> _].
  destruct Input as [a p o Frame|a w s Frame].
  - exact (negation_schedule E _ _ _ _ _ _ _ _ 14 B Frame Scope).
  - exact (division_schedule E _ _ _ _ F _ _ _ 13 B Frame Scope).
Qed.

Theorem equation_runs : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (equation_sites id f) ->
  below n M -> equation_input env M F es P ->
  prop_fits P /\ forall route j, n <= j ->
    pure (row_source E f env i es) M j (eq (RVal (enc_of_prop P))) only_allocation /\
    pure (row_selected E f env i es F route) M j (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Owner Site B Input.
  destruct (equation_schedule id f i es Owner Site E env M n F P B Input) as [Fit Ready].
  split;[exact Fit|]. intros route j Ge.
  exact (planned_runs _ _ _ _ _ _ _ _ _ Ready _ [] (indexed_strategy_ok route) j Ge).
Qed.

Theorem equation_agreement : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (equation_sites id f) ->
  below n M -> equation_input env M F es P ->
  forall left right j k u v x y, n <= j -> n <= k ->
    ends (row_selected E f env i es F left) (State M j) (Returned u x) ->
    ends (row_selected E f env i es F right) (State M k) (Returned v y) ->
    x = y /\ x = RVal (enc_of_prop P) /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * Owner Site B Input left right j k u v x y J K L R.
  destruct (equation_schedule id f i es Owner Site E env M n F P B Input) as [_ Ready].
  exact (schedules_agree E _ _ _ _ _ _ _ _ (Ready _ [] (indexed_strategy_ok left))
    (Ready _ [] (indexed_strategy_ok right)) j k u v x y J K L R).
Qed.
