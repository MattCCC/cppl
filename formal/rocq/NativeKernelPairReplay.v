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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelRecursiveExits.

(* A normal source execution fixes the actual intermediate state. This
   removes the need to know a bound on the action's allocation count. *)
Theorem pair_normal : forall E sc env i es u v,
  fact_args E sc env es = [u;v] ->
  forall s h x y t r,
  ends (act u) s (Returned s x) -> ends (act v) s (Returned h y) ->
  ends (act u) h (Returned h x) ->
  ends (recursive_source E sc env i es) s (Returned t r) ->
  let us := fact_args E sc env es in
  ends (kernel E i [x;y]) h (Returned t r) /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i)) s (Returned t r).
Proof.
  intros * Roles s h x y t r Before Action After [m Src] us.
  assert (Source : ends (in_turn false us (kernel E i)) s (Returned t r)).
  { exists m. intros j J.
    exact (raw_return _ E _ (passive_arguments kernel_names kernel_global kernel_layout E
      kernel_tables (kernel E) sc env es) (kernel E i) j s t r (Src j J)). }
  unfold us in *. rewrite Roles in Source |- *.
  pose proof (proj1 (read_then_act rv u v _ _ (source_order rv _) s h x y
    Before Action After (kernel E i) (Returned t r)) Source) as R.
  split;[exact R|]. intros order Perm. split;[now apply every_order|].
  intros run Plan. exact (proj2 (read_then_act rv u v order run Plan s h x y
    Before Action After (kernel E i) (Returned t r)) R).
Qed.

Lemma pair_to_outcome : forall A u v s h a b,
  ends (act u) s (Returned s a) -> ends (act v) s (Returned h b) ->
  ends (act u) h (Returned h a) ->
  forall (k : list rv -> exec A) o, ends (k [a;b]) h o ->
    forall order, Permutation order [u;v] ->
    (exists run, arranged A [u;v] order run) /\
    forall run, arranged A [u;v] order run -> ends (run k) s o.
Proof.
  intros * Before Action After k o Final order Perm. split;[now apply every_order|].
  intros run Plan. exact (proj2 (read_then_act A u v order run Plan s h a b
    Before Action After k o) Final).
Qed.
