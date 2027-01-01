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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition moved_body id f := covered_body id f ++ extra_move_calls id f.

Lemma split_moved : forall id f,
  Permutation (body_sites f) (moved_body id f ++ after_move_calls id f).
Proof.
  intros. eapply Permutation_trans; [apply split_body|].
  unfold moved_body. rewrite <- app_assoc.
  apply Permutation_app_head. apply move_read_split.
Qed.

Theorem moved_partition : Permutation direct_calls
    (by_function moved_body ++ by_function after_move_calls).
Proof.
  unfold direct_calls, by_function. generalize kernel_functions.
  intros fs. induction fs as [|[id f] fs IH]; [constructor|].
  cbn [flat_map fst snd].
  eapply Permutation_trans; [apply Permutation_app; [apply split_moved|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Theorem moved_counts :
  (length direct_calls,length (by_function moved_body),length (by_function after_move_calls)) =
  (971,799,172).
Proof. vm_compute. reflexivity. Qed.

Definition move_ready id f p env s :=
  (In p (covered_body id f) /\ site_ready id f p env s) \/
  (In p (extra_move_calls id f) /\ assoc "std::move" env = None).

Lemma moved_ready : forall id f p env s, In p (moved_body id f) ->
  index_bindings env s id -> assoc "std::move" env = None ->
  move_ready id f p env s.
Proof.
  intros id f p env s Site Bind Clear. unfold moved_body in Site.
  apply in_app_iff in Site. unfold move_ready,site_ready. tauto.
Qed.

Theorem moved_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> move_ready id f (i,es) env (State M n) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros id f i es Fn E env M n t v B [[Site Ready]|[Extra Clear]].
  - exact (conditional_return id f i es Fn Site E env M n t v B Ready).
  - unfold extra_move_calls in Extra. apply filter_In in Extra as [_ Test].
    apply Bool.orb_true_iff in Test as [Read|Pair].
    + exact (move_return f i es E env M n t v Read Clear).
    + exact (paired_return f i es E env M n t v (proj2 ((proj1 (Bool.andb_true_iff _ _)) Pair)) Clear).
Qed.
