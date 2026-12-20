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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition valid_row P := prop_fits P /\ forall Abs (I : interp Abs) rho, holds Abs I rho P.
Definition built_row P r := r = RVal (enc_of_prop P) /\ valid_row P.

Lemma valid_row_result : forall m M n P, valid_row P ->
  pure m M n (eq (RVal (enc_of_prop P))) only_allocation ->
  pure m M n (built_row P) only_allocation.
Proof.
  intros * Valid Run.
  eapply wp_mono;[exact Run| |].
  - intros t r [Mem [Le <-]]. exact (conj Mem (conj Le (conj eq_refl Valid))).
  - intros t e X. exact X.
Qed.

Theorem planned_row_valid : forall E sc env M n F d e P,
  planned_prop E sc env M n F d e P ->
  (forall Abs (I : interp Abs) rho, holds Abs I rho P) ->
  forall pick path, strategy_ok pick -> forall j, n <= j ->
    pure (act (fact_arg E sc env e)) M j (built_row P) only_allocation /\
    pure (row_run d E sc env F pick path e) M j (built_row P) only_allocation.
Proof.
  intros * [Fit Ready] Sound pick path OK j Ge.
  destruct (planned_runs _ _ _ _ _ _ _ _ _ Ready pick path OK j Ge) as [Source Selected].
  split;apply valid_row_result;[now split|exact Source|now split|exact Selected].
Qed.

Inductive invariant_class : nat -> fop -> Prop :=
| KeepNaN : invariant_class 27 IsNan
| KeepInf : invariant_class 28 IsInf
| KeepFinite : invariant_class 29 IsFinite.

Lemma kept_row : forall i o F, invariant_class i o ->
  FloatFacts.float_row i [TFloat F] = Some (kept_prop F o).
Proof. intros * C. destruct C;reflexivity. Qed.

Theorem kept_sound : forall i o F, invariant_class i o ->
  forall Abs (I : interp Abs) rho, holds Abs I rho (kept_prop F o).
Proof.
  intros * C Abs I rho.
  exact (FloatFacts.float_row_sound Abs I i [TFloat F] _ rho (kept_row i o F C)).
Qed.

Theorem reconstruction_sound : forall w s, int_ty_ok w s = true ->
  forall Abs (I : interp Abs) rho, holds Abs I rho (reconstructed_prop w s).
Proof.
  intros * OK Abs I rho.
  exact (IntFacts.int_row_sound Abs I 9 [TInt w s] _ rho (division_row w s OK)).
Qed.

Theorem helper_sound : forall F i o arg, nan_row i o arg ->
  forall Abs (I : interp Abs) rho, holds Abs I rho (helper_prop F o arg).
Proof.
  intros * Row Abs I rho.
  exact (FloatFacts.float_row_sound Abs I i [TFloat F] _ rho (nan_row_meaning F i o arg Row)).
Qed.
