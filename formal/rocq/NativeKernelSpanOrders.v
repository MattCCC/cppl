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
Definition span_operands E sc env x y := [unsequenced (fact_arg E sc env (limit_call high_id x));
  unsequenced (fact_arg E sc env (limit_call low_id y))].

Lemma span_source : forall E sc env x y,
  act (fact_arg E sc env (span_expr x y)) =
    NativeCxxOperands.operands E false (span_operands E sc env x y) (span_continuation E).
Proof. reflexivity. Qed.

(* An operand that reads leaves the store alone, so the check on it passes. *)
Lemma watched_ends : forall u s r, spent u = [] ->
  ends (act u) s (Returned s r) -> ends (watched u) s (Returned s r).
Proof.
  intros * Empty [h Now]. exists h. intros d D. unfold watched. rewrite Empty.
  cbv beta iota zeta delta [chain store_now places_named NativeCxxMachine.ret]. rewrite (Now d D).
  cbv beta iota zeta delta [steady without]. rewrite (proj2 (heap_same_iff _ _) eq_refl).
  reflexivity.
Qed.

Theorem span_orders : forall E sc env M j x y w s t u,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u ->
  let st := State M j in
  let final := Returned (State M (S j)) (RVal (V_wide (limit_span w s t u))) in
  ends (act (fact_arg E sc env (span_expr x y))) st final /\
  forall order run, arranged rv (span_operands E sc env x y) order run ->
    ends (run (span_continuation E)) (State M (S j)) final.
Proof.
  intros * B X Y High Low st final. rewrite span_source.
  assert (B' : below (S j) M) by (eapply below_later; [exact B|lia]).
  exact (clean_orders rv E (unsequenced (fact_arg E sc env (limit_call high_id x)))
    (unsequenced (fact_arg E sc env (limit_call low_id y))) st (RVal (V_wide (max_int w s)))
    (RVal (V_wide (min_int t u))) (conj eq_refl eq_refl) (conj eq_refl eq_refl)
    (watched_ends (fact_arg E sc env (limit_call high_id x)) _ _ eq_refl (upper_normal E sc env M (S j) x w s B' X High))
    (watched_ends (fact_arg E sc env (limit_call low_id y)) _ _ eq_refl (lower_normal E sc env M (S j) y t u B' Y Low))
    (span_continuation E) final (span_calculated E (State M (S j)) w s t u (proj1 High) (proj1 Low))).
Qed.

Definition span_choice E sc env x y m :=
  m = act (fact_arg E sc env (span_expr x y)) \/
  exists order run, arranged rv (span_operands E sc env x y) order run /\
    m = (fun d s => run (span_continuation E) d (State (memory s) (S (next s)))).

Lemma span_choice_exact : forall E sc env M j x y w s t u,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u ->
  forall m, span_choice E sc env x y m ->
    ends m (State M j) (Returned (State M (S j)) (RVal (V_wide (limit_span w s t u)))).
Proof.
  intros * B X Y H L m Choice.
  destruct (span_orders E sc env M j x y w s t u B X Y H L) as [Source Orders].
  destruct Choice as [-> | (order & run & Plan & ->)];[exact Source|exact (Orders _ _ Plan)].
Qed.
