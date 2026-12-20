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
From CppL Require Import NativeKernelVaryingChoice.
From CppL Require Import NativeKernelScaleSyntax NativeKernelScaleArguments.
From CppL Require Import LinearCanonical.
From CppL Require Linear Certificate NativeKernelLinearConstraints.
From CppL Require Import NativeKernelScaleResult.
From CppL Require Import NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelIntegerFactoryFrame NativeKernelPredicateRuns.
From CppL Require Import NativeCxxParameterCell.
From CppL Require Import NativeKernelScaleFrame NativeKernelScaleMeaning.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition varying_check := EBin BEq (EId "varying" []) ENull.
Definition missing_ptr (ptr : option place) := match ptr with None => true | Some _ => false end.

Lemma varying_guard : forall E sc env M a ptr,
  cell_named env "varying" a -> fetch M a = Some (VPtr ptr) ->
  named_argument E sc env M varying_check (RVal (VBool (missing_ptr ptr))).
Proof.
  intros * Name Get.
  destruct (named_cell E sc env M "varying" a ltac:(discriminate) Name) as [_ Eval].
  split;[reflexivity|]. intros d n.
  unfold varying_check,fact_arg,argument_role in *. cbn [operand_of act] in *.
  rewrite eval_binary. cbv zeta.
  match goal with |- context [interfere ?us] =>
    assert (No : interfere us = false) by reflexivity;rewrite No end.
  unfold chain at 1. rewrite Eval.
  cbv beta iota zeta delta [read load memory chain]. rewrite Get.
  destruct ptr;reflexivity.
Qed.

Definition nonlinear_pair rows terms := negb (empty_side rows || empty_side terms).

Lemma guard_value : forall rows terms p q,
  missing_ptr (choose_varying rows terms p q) = nonlinear_pair rows terms.
Proof. intros [|x xs] [|y ys] p q;reflexivity. Qed.

Theorem product_decision : forall E sc env M j l r p q rows k terms m,
  below j M -> scale_context env M l r p q rows k terms m ->
  let ptr := choose_varying rows terms p q in
  named_argument E sc env M varying_choice (RVal (VPtr ptr)) /\
  named_argument E sc (add_varying env (at_cell j)) (varying_memory M j ptr)
    varying_check (RVal (VBool (nonlinear_pair rows terms))) /\
  (nonlinear_pair rows terms = true <-> rows <> [] /\ terms <> []).
Proof.
  intros * B C ptr.
  destruct (scale_fresh _ _ _ _ _ _ _ _ _ _ _ ptr B C) as [_ [_ [Name Get]]].
  split;[exact (varying_selected E sc env M l r p q rows k terms m
    (proj1 C) (proj1 (proj2 C)) (proj2 (proj2 C)))|].
  rewrite <- (guard_value rows terms p q). split.
  - exact (varying_guard E sc _ _ _ _ Name Get).
  - rewrite <- (varying_null rows terms p q). destruct (choose_varying rows terms p q);
      cbn [missing_ptr];intuition discriminate.
Qed.
