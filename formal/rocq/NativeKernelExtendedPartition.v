From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma separate_sites : forall (test : site -> bool) xs,
  Permutation xs (filter test xs ++ filter (fun p => negb (test p)) xs).
Proof.
  intros test xs. induction xs as [|p tail IH]; [constructor|].
  cbn [filter]. destruct (test p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Definition extended_body id f := moved_body id f ++ constant_sites id f.

Lemma split_extended : forall id f,
  Permutation (body_sites f) (extended_body id f ++ after_constant id f).
Proof.
  intros. eapply Permutation_trans; [apply split_moved|].
  unfold extended_body. rewrite <- app_assoc.
  apply Permutation_app_head. apply separate_sites.
Qed.

Lemma partition_by_function : forall left right,
  (forall id f, Permutation (body_sites f) (left id f ++ right id f)) ->
  Permutation direct_calls (by_function left ++ by_function right).
Proof.
  intros left right Each. unfold direct_calls, by_function. generalize kernel_functions.
  intros fs. induction fs as [|[id f] fs IH]; [constructor|].
  cbn [flat_map fst snd].
  eapply Permutation_trans; [apply Permutation_app; [apply Each|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Theorem extended_partition : Permutation direct_calls
    (by_function extended_body ++ by_function after_constant).
Proof. apply partition_by_function, split_extended. Qed.

Theorem extended_counts :
  (length direct_calls,length (by_function extended_body),length (by_function after_constant)) =
  (950,802,148).
Proof. vm_compute. reflexivity. Qed.

Definition extended_ready id f p env s :=
  move_ready id f p env s \/
  (In p (constant_sites id f) /\ exists q F, fmt_read env (memory s) q F).

Lemma extended_ready_covers : forall id f p env s,
  extended_ready id f p env s -> In p (extended_body id f).
Proof.
  intros id f p env s Ready. unfold extended_body,moved_body.
  rewrite !in_app_iff. unfold extended_ready,move_ready in Ready. tauto.
Qed.

Lemma prior_extended : forall id f p env s,
  In p (proved_calls f) -> extended_ready id f p env s.
Proof.
  intros id f p env s Site. left. left. split.
  - unfold covered_body. now apply in_or_app; left.
  - now apply prior_ready.
Qed.

Theorem extended_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> extended_ready id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros id f i es Fn E env M n t v B [Prior|[Site [p [F Read]]]].
  - exact (moved_result id f i es Fn E env M n t v B Prior).
  - exact (constant_return id f i es Site E env M n t v p F B Read).
Qed.
