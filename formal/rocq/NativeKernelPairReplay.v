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
From CppL Require Import NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeCxxOrderBridge.

Lemma pair_at_depth : forall A u v s t a b,
  ends (act u) s (Returned s a) -> ends (act v) s (Returned t b) -> ends (act u) t (Returned t a) ->
  exists n, forall order run, arranged A [u;v] order run ->
    forall (k : list rv -> exec A) d, n <= d -> run k d s = k [a;b] d t.
Proof.
  intros * [i First] [j Action] [h Last]. exists (i+j+h). intros order run Plan k d D.
  destruct (two_runs _ _ _ _ _ Plan k) as [-> | ->]; unfold chain; cbv beta.
  - rewrite (First d) by lia. cbv beta iota. rewrite (Action d) by lia. reflexivity.
  - rewrite (Action d) by lia. cbv beta iota. rewrite (Last d) by lia. reflexivity.
Qed.

Lemma integer_unit_end : forall E u k z s t, in_kind k z = true ->
  ends (act u) s (Returned t (RVal (VInt k z))) ->
  ends (act (value_unit E kernel_layout u (NativeCxxUnits.ByValue (RInt k))))
    s (Returned t (RVal (VInt k z))).
Proof.
  intros * Fit [n Action]. exists n. intros d Large.
  cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1.
  rewrite Action by assumption.
  change (Some (Returned t (RVal (VInt k (convert k z)))) = Some (Returned t (RVal (VInt k z)))).
  rewrite convert_in_kind by assumption. reflexivity.
Qed.

(* A normal raw execution fixes the actual intermediate state. This
   removes the need to know a bound on the action's allocation count. *)
Theorem pair_normal : forall E sc env i es u v,
  fact_args E sc env es = [u;v] ->
  forall s h x y t r,
  let s' := if free false [u;v] then begun [u;v] s else s in
  ends (act u) s' (Returned s' x) -> ends (act v) s' (Returned h y) ->
  ends (act u) h (Returned h x) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env None i es) s (Returned t r) ->
  let us := fact_args E sc env es in
  ends (kernel E i [x;y]) h (Returned t r) /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i)) s' (Returned t r).
Proof.
  intros * Roles s h x y t r s' Before Action After [m Src] us.
  destruct (pair_at_depth rv u v s' h x y Before Action After) as [n Pair].
  assert (Run : forall j, m <= j -> exists order run, arranged rv [u;v] order run /\
    run (kernel E i) j s' = Some (Returned t r)).
  { intros j J.
    assert (R : if free false (fact_args E sc env es)
      then exists order run, arranged rv (fact_args E sc env es) order run /\
        run (kernel E i) j (begun (fact_args E sc env es) s) = Some (Returned t r)
      else in_turn false (fact_args E sc env es) (kernel E i) j s = Some (Returned t r)).
    { exact (raw_return _ E _ (passive_arguments kernel_names kernel_global kernel_layout E
        kernel_tables (kernel E) sc env es) (kernel E i) j s t r (Src j J)). }
    rewrite Roles in R. unfold s'. revert R. destruct (free false [u;v]); intros R; [exact R|].
    exists [u;v], (in_turn false [u;v]). split; [apply source_order|exact R]. }
  assert (Final : ends (kernel E i [x;y]) h (Returned t r)).
  { exists (Nat.max m n). intros j J. destruct (Run j ltac:(lia)) as (order & run & Plan & R).
    rewrite (Pair _ _ Plan (kernel E i) j ltac:(lia)) in R. exact R. }
  split; [exact Final|]. unfold us. rewrite Roles. intros order Perm. split; [now apply every_order|].
  intros run Plan. destruct Final as [f F]. exists (Nat.max n f). intros j J.
  rewrite (Pair _ _ Plan (kernel E i) j ltac:(lia)). apply F. lia.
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
