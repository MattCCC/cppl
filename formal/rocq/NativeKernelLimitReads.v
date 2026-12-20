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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma limit_normal : forall E sc env M j x w s i z, below j M ->
  x <> "std::is_same_v" -> limit_at env M x w s ->
  (forall p, fetch M p = Some (enc_int w (sign_number s)) -> machine_width w ->
    wp (kernel E i [RLoc p]) (fun t r => t = State M j /\ r = RVal (V_wide z))
      (fun _ _ => False) (State M j)) ->
  ends (act (fact_arg E sc env (limit_call i x))) (State M j)
    (Returned (State M j) (RVal (V_wide z))).
Proof.
  intros * B Ne [W (p & Name & Value)] Call.
  destruct (Call p Value W) as [o [[d End] Post]].
  destruct o as [t r| | |];try contradiction. destruct Post as [-> ->].
  exists d. intros h H. rewrite (limit_invoked E sc env M x p Ne Name). exact (End h H).
Qed.

Lemma lower_normal : forall E sc env M j x w s, below j M ->
  x <> "std::is_same_v" -> limit_at env M x w s ->
  ends (act (fact_arg E sc env (limit_call low_id x))) (State M j)
    (Returned (State M j) (RVal (V_wide (min_int w s)))).
Proof.
  intros * B Ne Slot. eapply limit_normal;[exact B|exact Ne|exact Slot|].
  intros p. exact (lower_read E p w s M j B).
Qed.

Lemma upper_normal : forall E sc env M j x w s, below j M ->
  x <> "std::is_same_v" -> limit_at env M x w s ->
  ends (act (fact_arg E sc env (limit_call high_id x))) (State M j)
    (Returned (State M j) (RVal (V_wide (max_int w s)))).
Proof.
  intros * B Ne Slot. eapply limit_normal;[exact B|exact Ne|exact Slot|].
  intros p. exact (upper_read E p w s M j B).
Qed.

Lemma target_normal : forall E sc env M j w s, below j M ->
  limit_at env M "target" w s ->
  ends (act (fact_arg E sc env (limit_call mod_id "target"))) (State M j)
    (Returned (State M j) (RVal (V_wide (modulus w)))).
Proof.
  intros * B Slot. eapply limit_normal;[exact B|discriminate|exact Slot|].
  intros p. exact (modulus_read E p w (sign_number s) M j B).
Qed.
