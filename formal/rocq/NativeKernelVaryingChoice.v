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
From CppL Require Import NativeKernelSpanOrders NativeKernelFloorTotal NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelFloorPlans.
From CppL Require Import NativeKernelLinearState NativeKernelPremiseHeap NativeKernelFloorReplay.
From CppL Require Import NativeKernelOutsideCall.
From CppL Require Import NativeKernelAboveLimit.
From CppL Require Import NativeKernelPredicateSites NativeKernelPredicatePartition NativeKernelPredicateSelection NativeKernelLimitsPartition NativeKernelPredicateLiteral NativeKernelBoxedField NativeKernelConditionUnwind.
From CppL Require Import NativeKernelScaleSites.
From CppL Require Import NativeKernelScaleFields.
From CppL Require Import NativeKernelScaleDecision.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition rhs_test := ECall (EMember (EArrow (EId "rhs" []) "terms") "empty") [].
Definition payload_address x := EUn UAddr (EUn UDeref (EId x [])).
Definition right_choice := ECond rhs_test (payload_address "lhs") ENull.
Definition varying_choice := ECond scale_test (payload_address "rhs") right_choice.

Definition choose_varying rows terms (p q : place) :=
  if empty_side rows then Some q else if empty_side terms then Some p else None.

Lemma rhs_decision : forall E sc env M r q terms m,
  assoc "rhs" env = Some (BObj expression_result r) -> payload_at M r q terms m ->
  named_argument E sc env M rhs_test (RVal (VBool (empty_side terms))).
Proof.
  intros * Right R.
  pose proof (proj2 (payload_field E sc env M "rhs" "terms" F_terms r q terms m
    ltac:(discriminate) eq_refl eq_refl Right R)) as Read.
  split;[reflexivity|]. intros d j.
  unfold rhs_test,fact_arg,argument_role in *;cbn [operand_of act] in *.
  rewrite eval_method. unfold chain at 1. rewrite Read.
  exact (empty_query E terms M (member q F_terms) j d (proj1 (expression_values _ _ _ _ _ R))).
Qed.

Lemma payload_pointer : forall E sc env M x a p rows k,
  x <> "std::is_same_v" -> assoc x env = Some (BObj expression_result a) ->
  payload_at M a p rows k ->
  named_argument E sc env M (payload_address x) (RVal (VPtr (Some p))).
Proof.
  intros * Ne Name [Get [_ Part]].
  destruct (named_cell E sc env M x a Ne (ex_intro _ expression_result (or_introl Name))) as [_ Eval].
  split;[reflexivity|]. intros d n.
  unfold payload_address,fact_arg,argument_role in *. cbn [operand_of act] in *.
  rewrite !eval_unary. unfold chain at 1 2. rewrite Eval.
  cbv beta iota zeta delta [dereference read load memory chain pointee NativeCxxMachine.ret].
  rewrite Get. unfold good_expression. cbv beta iota zeta. rewrite Get.
  unfold good_expression. cbv beta iota zeta. now rewrite Part.
Qed.

Lemma choose_after_left : forall E sc env M l r p q rows k terms m,
  scale_names env l r -> payload_at M l p rows k -> payload_at M r q terms m ->
  named_argument E sc env M right_choice
    (RVal (VPtr (if empty_side terms then Some p else None))).
Proof.
  intros * [Left Right] L R.
  pose proof (proj2 (rhs_decision E sc env M r q terms m Right R)) as Read.
  split;[reflexivity|]. intros d j. unfold right_choice,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_conditional. unfold chain at 1. rewrite Read.
  destruct (empty_side terms);[|reflexivity].
  exact (proj2 (payload_pointer E sc env M "lhs" l p rows k ltac:(discriminate) Left L) d j).
Qed.

Theorem varying_selected : forall E sc env M l r p q rows k terms m,
  scale_names env l r -> payload_at M l p rows k -> payload_at M r q terms m ->
  named_argument E sc env M varying_choice (RVal (VPtr (choose_varying rows terms p q))).
Proof.
  intros * Names L R.
  pose proof (proj2 (scale_decision E sc env M l p rows k (proj1 Names) L)) as Read.
  split;[reflexivity|]. intros d j. unfold varying_choice,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_conditional. unfold chain at 1. rewrite Read.
  unfold choose_varying. destruct (empty_side rows).
  - exact (proj2 (payload_pointer E sc env M "rhs" r q terms m ltac:(discriminate) (proj2 Names) R) d j).
  - exact (proj2 (choose_after_left E sc env M l r p q rows k terms m Names L R) d j).
Qed.
