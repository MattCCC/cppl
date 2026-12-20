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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Retain the outer sequence, skipping the earlier error branches.
   A test counts only if it returns before the product declaration. *)
Fixpoint scale_statements st :=
  match st with
  | SBlock body => scale_statements body
  | SSeq a b => scale_statements a ++ scale_statements b
  | SDecl _ "varying" (IEq x) | SDecl _ "product" (IEq x) => [x]
  | SIf _ SSkip (CExpr (EBin BEq (EId "varying" []) ENull))
      (SBlock (SReturn _)) SSkip => [EBin BEq (EId "varying" []) ENull]
  | _ => [] end.

Definition scale_sequence (fn : positive * func) :=
  match scale_sites (fst fn) (snd fn),fn_body (snd fn) with
  | _ :: _, Some st => [scale_statements st]
  | _,_ => [] end.

Theorem product_syntax : flat_map scale_sequence kernel_functions =
  [[varying_choice; EBin BEq (EId "varying" []) ENull; ECall (EFunction scaled_id) scale_args]].
Proof. vm_compute. reflexivity. Qed.

Theorem varying_null : forall rows terms p q,
  choose_varying rows terms p q = None <-> rows <> [] /\ terms <> [].
Proof. intros [|x xs] [|y ys] p q;cbn [choose_varying empty_side];intuition discriminate. Qed.

Lemma varying_payload : forall rows terms p q a, choose_varying rows terms p q = Some a ->
  (rows = [] /\ a = q /\ factor_place rows p q = p) \/
  (rows <> [] /\ terms = [] /\ a = p /\ factor_place rows p q = q).
Proof.
  intros [|x xs] [|y ys] p q a;cbn [choose_varying empty_side factor_place];intros Eq;
    try discriminate; injection Eq as <-;intuition discriminate.
Qed.
