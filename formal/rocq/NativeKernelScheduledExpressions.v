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
From CppL Require Import NativeKernelEqualityRows NativeKernelNanCases NativeKernelNanRows NativeKernelNanReturn.
From CppL Require Import NativeKernelScheduledTruth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive valid_expression sc env M F : expr -> prop -> Prop :=
| InvariantExpression : forall i a p o, invariant_class i o ->
    negation_scope sc -> negation_input env M a p o F ->
    valid_expression sc env M F kept_expression (kept_prop F o)
| DivisionExpression : forall a w s, int_ty_ok w s = true ->
    division_scope sc -> division_input env M a w s ->
    valid_expression sc env M F reconstructed_expression (reconstructed_prop w s)
| HelperExpression : forall i a p o arg, nan_row i o arg ->
    nan_scope sc -> nan_frame env M p F a o -> optional_index env M arg ->
    valid_expression sc env M F (helper_code arg) (helper_prop F o arg).

Theorem expression_meaning : forall sc env M F e P,
  valid_expression sc env M F e P ->
  forall Abs (I : interp Abs) rho, holds Abs I rho P.
Proof.
  intros * Case. destruct Case as [i a p o Row Scope Input |a w s Ok Scope Input|i a p o arg Row Scope Frame Arg].
  - exact (kept_sound i o F Row).
  - exact (reconstruction_sound w s Ok).
  - exact (helper_sound F i o arg Row).
Qed.

Theorem expression_plan : forall E sc env M n F e P, below n M ->
  valid_expression sc env M F e P -> planned_prop E sc env M n F 18 e P.
Proof.
  intros * B Case. destruct Case as [i a p o Row Scope Input |a w s Ok Scope Input|i a p o arg Row Scope Frame Arg].
  - exact (planned_negation_row E sc env M n p F a o 14 B Input Scope).
  - exact (planned_division_row E sc env M n F a w s 13 B Input Scope).
  - exact (planned_helper E sc env M n p F a o arg B Scope Frame Arg).
Qed.

Theorem scheduled_expression : forall E sc env M n F e P,
  below n M -> valid_expression sc env M F e P ->
  forall pick path, strategy_ok pick -> forall j, n <= j ->
    pure (act (fact_arg E sc env e)) M j (built_row P) only_allocation /\
    pure (row_run 18 E sc env F pick path e) M j (built_row P) only_allocation.
Proof.
  intros * B Case.
  exact (planned_row_valid _ _ _ _ _ _ _ _ _ (expression_plan E sc env M n F e P B Case)
    (expression_meaning sc env M F e P Case)).
Qed.

Theorem returned_expression : forall E sc env M j F e P pick path t r,
  below j M -> valid_expression sc env M F e P -> strategy_ok pick ->
  ends (row_run 18 E sc env F pick path e) (State M j) (Returned t r) ->
  memory t = M /\ j <= next t /\ built_row P r.
Proof.
  intros * B Case OK [d End].
  destruct (proj2 (scheduled_expression E sc env M j F e P B Case pick path OK j (le_n j)))
    as [o [[b Run] Post]].
  specialize (Run (b+d) ltac:(lia)). rewrite (End (b+d) ltac:(lia)) in Run.
  injection Run as <-. exact Post.
Qed.
