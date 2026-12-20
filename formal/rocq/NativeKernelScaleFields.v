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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition good_expression rows k :=
  VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rows k).

Definition payload_at M a p rows k :=
  fetch M a = Some (good_expression rows k) /\
  fetch M p = Some (enc_expression rows k) /\
  forall d n, part a PSome d (State M n) = Some (Returned (State M n) p).

Lemma expression_place : forall M a rows k, fetch M a = Some (good_expression rows k) ->
  exists p, root p = root a /\ payload_at M a p rows k.
Proof.
  intros * Get.
  destruct (part_place M a PSome _ (enc_expression rows k) Get eq_refl) as (p & At & Root & Part).
  exists p. split;[exact Root|]. exact (conj Get (conj At Part)).
Qed.

Lemma payload_field : forall E sc env M x field key a p rows k,
  x <> "std::is_same_v" -> intern kernel_names field = Some key ->
  member_of field (reference_fields kernel_tables) = false ->
  assoc x env = Some (BObj expression_result a) -> payload_at M a p rows k ->
  named_argument E sc env M (EArrow (EId x []) field) (RLoc (member p key)).
Proof.
  intros * Ne F Ref Name [Get [_ Part]].
  destruct (named_cell E sc env M x a Ne (ex_intro _ expression_result (or_introl Name))) as [_ Eval].
  split;[reflexivity|]. intros d n.
  unfold fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_arrow.
  unfold chain at 1. rewrite Eval,F,Ref.
  cbv beta iota zeta delta [arrow read load memory chain pointee NativeCxxMachine.ret].
  rewrite Get. unfold good_expression. cbv beta iota zeta. rewrite Get.
  unfold good_expression. cbv beta iota zeta. now rewrite Part.
Qed.

Definition coefficient_map rows :=
  VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms rows).

Lemma expression_values : forall M a p rows k, payload_at M a p rows k ->
  fetch M (member p F_terms) = Some (coefficient_map rows) /\
  fetch M (member p F_constant) = Some (V_wide k).
Proof.
  intros * [_ [Get _]]. split.
  - exact (fetch_member M p F_terms _ (coefficient_map rows) Get eq_refl).
  - exact (fetch_member M p F_constant _ (V_wide k) Get eq_refl).
Qed.
