(* Combine the direct call proofs on the actual inventory of
   occurrences. Preserve multiplicity through both partitions. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition covered_calls f := completed_sites f ++ observed_calls f.

Lemma split_observed : forall f, Permutation (compound_calls f) (observed_calls f ++ pending_calls f).
Proof.
  intros f. unfold observed_calls, pending_calls. generalize (compound_calls f).
  intros sites. induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (observed_site f p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem coverage_partition : Permutation direct_calls
    (sites_in covered_calls ++ sites_in pending_calls).
Proof.
  eapply Permutation_trans; [apply completed_partition|].
  unfold sites_in, covered_calls. generalize kernel_functions.
  intros funcs. induction funcs as [|[i f] fs IH]; [constructor|].
  cbn [flat_map snd]. rewrite <- !app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_swap_app|].
  eapply Permutation_trans; [apply Permutation_app; [apply split_observed|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Theorem covered_returns : forall f i es, In (i, es) (covered_calls f) -> completed_order f i es.
Proof.
  intros f i es Member. apply in_app_iff in Member as [Previous|Observed].
  - now apply completed_returns.
  - now apply observed_returns.
Qed.

Example coverage_count :
  (length direct_calls, length (sites_in covered_calls), length (sites_in observed_calls),
   length (sites_in pending_calls)) = (956, 719, 19, 237).
Proof. vm_compute. reflexivity. Qed.
