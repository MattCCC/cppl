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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Both operands are calls with no spent subexpressions. If the machine
   requests a trial of the right argument, that trial also terminates in
   the same state. Keep the continuation arbitrary, including failures. *)
Definition clean_action u := kind u = Action /\ spent u = [].

Lemma try_second : forall u v, clean_action u -> clean_action v ->
  trials false [u;v] = [([],v)] /\ all_spent [u;v] = [] /\ interfere [u;v] = true.
Proof.
  intros * [X A] [Y B]. unfold trials,interfere.
  cbn [trials_after all_spent concerned changing]. rewrite X,Y,A,B. auto.
Qed.

(* The group moves the counter on first, then runs both operands. *)
Lemma clean_source : forall A E u v s a b,
  clean_action u -> clean_action v ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' a) -> ends (act v) s' (Returned s' b) ->
  forall (k : list rv -> exec A) o,
    ends (NativeCxxOperands.operands E false [u;v] k) s o <-> ends (k [a;b]) s' o.
Proof.
  intros * X Y s' U V k o.
  destruct (try_second u v X Y) as [_ [Spent Check]].
  destruct (NativeCxxOrderBridge.operands_arranged A E [u;v] k s Spent) as (order & run & Plan & Same).
  assert (Start : NativeCxxOrderBridge.begun [u;v] s = s')
    by (unfold NativeCxxOrderBridge.begun; rewrite Check; reflexivity).
  rewrite <- (read_then_act _ u v _ _ Plan s' s' a b U V U k o).
  split; intros [m H]; exists m; intros d D;
    [rewrite <- Start, <- Same | rewrite Same, Start]; exact (H d D).
Qed.

Theorem clean_orders : forall A E u v s a b,
  clean_action u -> clean_action v ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' a) -> ends (act v) s' (Returned s' b) ->
  forall (k : list rv -> exec A) o, ends (k [a;b]) s' o ->
  ends (NativeCxxOperands.operands E false [u;v] k) s o /\
  forall order run, arranged A [u;v] order run -> ends (run k) s' o.
Proof.
  intros * X Y s' U V k o R. split;[exact (proj2 (clean_source _ E _ _ _ _ _ X Y U V k o) R)|].
  intros order run Plan. exact (proj2 (read_then_act _ u v _ _ Plan s' s' a b U V U k o) R).
Qed.
