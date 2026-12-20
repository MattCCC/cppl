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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition above_max w s := (max_int w s + 1)%Z.

Lemma above_fits : forall w s, machine_width w ->
  (0 < above_max w s <= 2 ^ 64)%Z /\ fits_wide (above_max w s).
Proof.
  intros * W. pose proof (machine_value_bounds w s W). unfold above_max,fits_wide. lia.
Qed.

Lemma above_add : forall w s, machine_width w ->
  arith BAdd (KI 128) (max_int w s) (KI 32) 1 =
    Some (KI 128,above_max w s).
Proof.
  intros * W. pose proof (machine_value_bounds w s W).
  unfold arith. replace (both (KI 128) (KI 32)) with (Some (KI 128)) by reflexivity.
  cbv beta iota zeta. rewrite !convert_in_kind by (apply wide_in_kind; unfold fits_wide;lia).
  change (represent (KI 128) (above_max w s) = Some (KI 128,above_max w s)).
  unfold represent. rewrite (proj2 (wide_in_kind _) (proj2 (above_fits w s W))). reflexivity.
Qed.

Lemma above_read : forall E sc env M j w s,
  below j M -> limit_at env M "type" w s ->
  ends (act (fact_arg E sc env above_expr)) (State M j)
    (Returned (State M j) (RVal (V_wide (above_max w s)))).
Proof.
  intros * B Slot.
  destruct (upper_normal E sc env M j "type" w s B ltac:(discriminate) Slot) as [d Upper].
  exists d. intros h H.
  change (chain (act (fact_arg E sc env (limit_call high_id "type"))) (fun a =>
    chain (read a) (fun x =>
    chain (NativeCxxMachine.ret (RVal (VInt (KI 32) 1))) (fun b =>
    chain (read b) (fun y =>
    chain (binary E BAdd x y) (fun v => NativeCxxMachine.ret (RVal v)))))) h (State M j) =
    Some (Returned (State M j) (RVal (V_wide (above_max w s))))).
  unfold chain at 1. rewrite Upper by assumption.
  cbv beta iota zeta delta [chain NativeCxxMachine.ret read binary integer].
  rewrite (above_add w s (proj1 Slot)). reflexivity.
Qed.
