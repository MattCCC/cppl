From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
From CppL Require Import NativeKernelConversionSites NativeKernelTwoEvaluations.
From CppL Require Import NativeKernelLimitClocks.
From CppL Require Import NativeKernelLimitReads NativeKernelSpanArithmetic NativeKernelCleanActions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition span_operands E sc env x y := [fact_arg E sc env (limit_call high_id x);
  fact_arg E sc env (limit_call low_id y)].

Lemma span_source : forall E sc env x y,
  act (fact_arg E sc env (span_expr x y)) =
    NativeCxxOperands.operands E false (span_operands E sc env x y) (span_continuation E).
Proof. reflexivity. Qed.

Theorem span_orders : forall E sc env M j x y w s t u,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u ->
  let st := State M j in
  let final := Returned st (RVal (V_wide (limit_span w s t u))) in
  ends (act (fact_arg E sc env (span_expr x y))) st final /\
  forall order run, arranged rv (span_operands E sc env x y) order run ->
    ends (run (span_continuation E)) st final.
Proof.
  intros * B X Y High Low st final. rewrite span_source.
  exact (clean_orders rv E (fact_arg E sc env (limit_call high_id x))
    (fact_arg E sc env (limit_call low_id y)) st (RVal (V_wide (max_int w s)))
    (RVal (V_wide (min_int t u))) (conj eq_refl eq_refl) (conj eq_refl eq_refl)
    (upper_normal E sc env M j x w s B X High) (lower_normal E sc env M j y t u B Y Low)
    (span_continuation E) final (span_calculated E st w s t u (proj1 High) (proj1 Low))).
Qed.

Definition span_choice E sc env x y m :=
  m = act (fact_arg E sc env (span_expr x y)) \/
  exists order run, arranged rv (span_operands E sc env x y) order run /\
    m = run (span_continuation E).

Lemma span_choice_exact : forall E sc env M j x y w s t u,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u ->
  forall m, span_choice E sc env x y m ->
    ends m (State M j) (Returned (State M j) (RVal (V_wide (limit_span w s t u)))).
Proof.
  intros * B X Y H L m Choice.
  destruct (span_orders E sc env M j x y w s t u B X Y H L) as [Source Orders].
  destruct Choice as [-> | (order & run & Plan & ->)];[exact Source|exact (Orders _ _ Plan)].
Qed.
