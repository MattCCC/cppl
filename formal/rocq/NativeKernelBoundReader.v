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
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma bound_tail : forall E sc env p, cell_named env "top" p ->
  one_action (fact_args E sc env (snd bound_input)).
Proof.
  intros * Name. destruct (named_cell E sc env [] "top" p ltac:(discriminate) Name) as [Keep _].
  unfold fact_args,call_roles. cbn [bound_input snd roles_in]. rewrite Keep.
  right. constructor.
  - exists (RVal (VInt (KI 32) (-1)%Z)). intros. reflexivity.
  - constructor;[|constructor]. exists (RLoc p). intros d [M j].
    exact (proj2 (named_cell E sc env M "top" p ltac:(discriminate) Name) d j).
Qed.

Lemma replay_sparse : forall E f env es,
  one_action (fact_args E (scope_of f) env es) -> forall s, call_replayed E f env es s.
Proof.
  intros * Sparse s i d t v Src us order Perm. split;[now apply every_order|].
  intros run Plan. rewrite (single_action_order _ _ _ _ Plan Sparse).
  unfold call_with_modes in Src. cbn [argument_units] in Src.
  pose proof (raw_return _ E us (passive_arguments kernel_names kernel_global kernel_layout E
    kernel_tables (kernel E) (scope_of f) env es) (kernel E i) d s t v Src) as R.
  revert R. destruct (free false us); intros R; [|exact R].
  destruct R as (order' & run' & Plan' & Run).
  rewrite <- (single_action_order _ _ _ _ Plan' Sparse). exact Run.
Qed.

Theorem bound_replay : forall E f env s p, cell_named env "top" p ->
  call_replayed E f env (snd bound_input) s.
Proof.
  intros * Cell. apply replay_sparse. exact (bound_tail E (scope_of f) env p Cell).
Qed.

Theorem replay_exits : forall E f env es s, call_replayed E f env es s ->
  forall i t v, ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) (scope_of f) env None i es) s (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us s else s) (Returned t v).
Proof.
  intros * R i t v [m Start] us order Perm. split;[now apply every_order|].
  intros run Plan. exists m. intros j Large.
  exact (proj2 (R i j t v (Start j Large) order Perm) run Plan).
Qed.
