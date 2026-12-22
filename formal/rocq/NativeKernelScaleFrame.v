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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition add_varying (env : environment) a := ("varying",BObj RPtr a) :: env.
Definition varying_memory (M : heap) j ptr := (j,Cell 0 (VPtr ptr)) :: M.

Lemma payload_preserved : forall M N a p rows k,
  extends M N -> payload_at M a p rows k -> payload_at N a p rows k.
Proof.
  intros * Ext [A [P Part]].
  split;[eapply fetch_extends;eassumption|]. split;[eapply fetch_extends;eassumption|].
  intros d n. specialize (Part d n). unfold part in *. cbn [memory] in *.
  destruct (lookup (root a) M) as [c|] eqn:C;[|discriminate].
  rewrite (Ext _ _ C). destruct (current a c);[|discriminate].
  injection Part as Eq. now rewrite Eq.
Qed.

Lemma scale_fresh : forall M j env l r p q rows k terms m ptr,
  below j M -> scale_context env M l r p q rows k terms m ->
  let env' := add_varying env (at_cell j) in
  let N := varying_memory M j ptr in
  below (S j) N /\ scale_context env' N l r p q rows k terms m /\
  cell_named env' "varying" (at_cell j) /\ fetch N (at_cell j) = Some (VPtr ptr).
Proof.
  intros * B [Names [L R]] env' N.
  pose proof (parameter_extends M j (VPtr ptr) B) as Ext.
  split;[exact (below_extended (State M j) (VPtr ptr) B)|].
  split.
  - split;[exact Names|]. split;[exact (payload_preserved M N _ _ _ _ Ext L)|
      exact (payload_preserved M N _ _ _ _ Ext R)].
  - split;[exists RPtr;now left|apply fetch_here].
Qed.

Definition scoped_product env ptr (k : environment -> exec rv) :=
  with_cell (VPtr ptr) (fun a => k (add_varying env a)).

Theorem product_frame : forall E sc env M j l r p q rows k terms m v (h : environment -> exec rv),
  below j M -> scale_context env M l r p q rows k terms m ->
  scale_fit rows k -> scale_fit terms m ->
  choose_varying rows terms p q = Some v ->
  predicate_run E sc (add_varying env (at_cell j)) scaled_id scale_args
    (h (add_varying env (at_cell j))) ->
  pure (scoped_product env (Some v) h) M j (product_post rows k terms m) only_allocation.
Proof.
  intros * B C A D Select Plan.
  destruct (scale_fresh _ _ _ _ _ _ _ _ _ _ _ (Some v) B C) as [B' [C' [Name Read]]].
  apply close_pure_cell.
  destruct (product_orders E sc _ _ _ _ _ _ _ _ _ _ _ v B' C'
    (ex_intro _ _ (conj Name Read)) Select A D) as [Source Orders].
  destruct Plan as [Eq|(order & run & Arr & Eq)];rewrite Eq;[exact Source|].
  apply NativeCxxOrderBridge.wp_begun.
  exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Arr)) run Arr).
Qed.
