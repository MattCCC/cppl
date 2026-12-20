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

(* When there are two operands, the read can be justified just in the
   states on either side of the action. Its result need not be constant
   in any other heap. The action may consume cells and change bindings. *)
Lemma singleton_run : forall A u order run, arranged A [u] order run ->
  run = (fun k => chain (act u) (fun x => k [x])).
Proof.
  intros * Step. remember [u] as args eqn:Eq in Step.
  destruct Step as [|l a r tail aux Next];[discriminate|].
  destruct l as [|b l].
  - cbn [app] in Eq,Next. injection Eq as -> ->. remember (@nil operand) as zero eqn:Empty in Next.
    destruct Next as [|l a r tail w More].
    + reflexivity.
    + destruct l;discriminate.
  - destruct l;discriminate.
Qed.

Lemma two_runs : forall A u v order run, arranged A [u;v] order run ->
  forall k, run k = chain (act u) (fun a => chain (act v) (fun b => k [a;b])) \/
    run k = chain (act v) (fun b => chain (act u) (fun a => k [a;b])).
Proof.
  intros * Step k. remember [u;v] as args eqn:Eq in Step.
  destruct Step as [|l a r tail aux Next];[discriminate|].
  destruct l as [|b [|c l]].
  - cbn [app] in Eq,Next. injection Eq as -> ->.
    left. rewrite (singleton_run _ _ _ _ Next). reflexivity.
  - cbn [app] in Eq,Next. injection Eq as -> -> ->.
    right. rewrite (singleton_run _ _ _ _ Next). reflexivity.
  - destruct l;discriminate.
Qed.

Theorem read_then_act : forall A u v order run, arranged A [u;v] order run ->
  forall s t a b, ends (act u) s (Returned s a) ->
    ends (act v) s (Returned t b) -> ends (act u) t (Returned t a) ->
    forall k (o : outcome state A), ends (run k) s o <-> ends (k [a;b]) t o.
Proof.
  intros * Step s t a b [i First] [j Action] [h Last] k o.
  destruct (two_runs _ _ _ _ _ Step k) as [-> | ->];
    split; intros [m H]; exists (i+j+h+m); intros d D;
    specialize (H d ltac:(lia)); unfold chain in *;
    repeat first [rewrite First in * by lia | rewrite Action in * by lia |
      rewrite Last in * by lia]; exact H.
Qed.
