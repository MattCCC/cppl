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
From CppL Require Import NativeKernelEqualitySchedules.
From CppL Require Import NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition equation_ready id f i es env M :=
  checked_ready id f i es env M \/ (In (i,es) (equation_sites id f) /\
    exists F P, equation_input env M F es P).

Definition equation_mode id f i es env M mode :=
  checked_input id f i es env M mode \/
  match mode with
  | ParameterMode F => In (i,es) (equation_sites id f) /\ exists P, equation_input env M F es P
  | _ => False end.

Lemma equation_ready_member : forall id f i es env M, equation_ready id f i es env M ->
  In (i,es) (equation_checked id f).
Proof.
  intros * [Earlier|[Site _]];apply in_or_app;
    [left;exact (checked_membership _ _ _ _ _ _ Earlier)|now right].
Qed.

Theorem row_equation_plan : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (equation_sites id f) ->
  below n M -> equation_input env M F es P ->
  forall m, checked_plan E f env i es (ParameterMode F) m ->
    forall j, n <= j -> pure m M j (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Owner Site B Input m [->|[route ->]] j Le.
  - exact (proj1 (proj2 (equation_runs _ _ _ _ E _ _ _ _ _ Owner Site B Input)
      (fun _ _ => []) j Le)).
  - exact (proj2 (proj2 (equation_runs _ _ _ _ E _ _ _ _ _ Owner Site B Input) route j Le)).
Qed.

Theorem equation_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> equation_ready id f i es env M ->
  exists mode Q, equation_mode id f i es env M mode /\ checked_coverage E f env i es mode /\
    forall m, checked_plan E f env i es mode m -> checked_exit M n Q m.
Proof.
  intros * Owner B [Earlier|[Site [F [P Input]]]].
  - destruct (checked_exits id f i es E env M n Owner B Earlier) as (mode & Q & Data & Plans & Run).
    exists mode,Q. split;[now left|]. exact (conj Plans Run).
  - exists (ParameterMode F),(eq (RVal (enc_of_prop P))).
    split;[right;split;[exact Site|now exists P]|]. split;[apply coverage_complete|].
    intros m Plan j Le. exact (pure_call_exit _ _ _ _ _
      (row_equation_plan _ _ _ _ E _ _ _ _ _ Owner Site B Input m Plan j Le)
      (fun e H => or_introl H)).
Qed.
