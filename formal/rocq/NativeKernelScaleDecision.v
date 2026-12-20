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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition empty_side (rows : list (nat * Z)) :=
  match rows with [] => true | _ => false end.

Lemma empty_query : forall E rows M p j d,
  fetch M p = Some (coefficient_map rows) ->
  call_method E kernel_layout MEmpty (RLoc p) [] d (State M j) =
    Some (Returned (State M j) (RVal (VBool (empty_side rows)))).
Proof.
  intros * Get.
  cbv beta iota zeta delta [call_method chain read load memory NativeCxxMachine.ret].
  rewrite Get. destruct rows;reflexivity.
Qed.

Lemma scale_decision : forall E sc env M l p rows k,
  assoc "lhs" env = Some (BObj expression_result l) -> payload_at M l p rows k ->
  named_argument E sc env M scale_test (RVal (VBool (empty_side rows))).
Proof.
  intros * Left L.
  pose proof (proj2 (payload_field E sc env M "lhs" "terms" F_terms l p rows k
    ltac:(discriminate) eq_refl eq_refl Left L)) as Read.
  split;[reflexivity|]. intros d j.
  unfold scale_test,fact_arg,argument_role in *;cbn [operand_of act] in *.
  rewrite eval_method. unfold chain at 1. rewrite Read.
  exact (empty_query E rows M (member p F_terms) j d (proj1 (expression_values _ _ _ _ _ L))).
Qed.

Definition factor_place rows (p q : place) := if empty_side rows then p else q.

Theorem selected_factor : forall E sc env M l r p q rows k terms m,
  scale_names env l r -> payload_at M l p rows k -> payload_at M r q terms m ->
  named_argument E sc env M factor_expr (RLoc (member (factor_place rows p q) F_constant)).
Proof.
  intros * [Left Right] L R.
  pose proof (proj2 (scale_decision E sc env M l p rows k Left L)) as Read.
  pose proof (constant_type sc env "lhs" l ltac:(discriminate) Left) as X.
  pose proof (constant_type sc env "rhs" r ltac:(discriminate) Right) as Y.
  split;[reflexivity|]. intros d j.
  unfold factor_expr,fact_arg,argument_role in *;cbn [operand_of act] in *.
  rewrite eval_conditional. unfold arm_type. rewrite X,Y.
  unfold chain at 1. rewrite Read. unfold factor_place. destruct (empty_side rows).
  - exact (proj2 (payload_field E sc env M "lhs" "constant" F_constant l p rows k
      ltac:(discriminate) eq_refl eq_refl Left L) d j).
  - exact (proj2 (payload_field E sc env M "rhs" "constant" F_constant r q terms m
      ltac:(discriminate) eq_refl eq_refl Right R) d j).
Qed.
