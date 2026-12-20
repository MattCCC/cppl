From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A site counts only if both formats are accepted. Complexity of
   inference is bounded separately from evaluation of the interpreter. *)
Definition row_check d sc F es :=
  match infer_parts (infer_tree d sc F) es with Some _ => true | None => false end.

Definition row_site d f (p : site) :=
  row_check d (scope_of f) Binary32 (snd p) &&
  row_check d (scope_of f) Binary64 (snd p).

Definition row_sites d id f := filter (row_site d f) (after_constant id f).
Definition after_rows d id f := filter (fun p => negb (row_site d f p)) (after_constant id f).

Lemma row_checked : forall d f i es,
  row_site d f (i,es) = true ->
  forall F, exists args, infer_parts (infer_tree d (scope_of f) F) es = Some args.
Proof.
  intros * Test []. all: unfold row_site in Test; apply andb_true_iff in Test as [A B].
  - unfold row_check in A. cbn [snd] in A. destruct (infer_parts _ _) eqn:Parts in A;
      [eauto|discriminate].
  - unfold row_check in B. cbn [snd] in B. destruct (infer_parts _ _) eqn:Parts in B;
      [eauto|discriminate].
Qed.

Theorem row_arguments : forall d id f i es E env M n p F, In (i,es) (row_sites d id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  argument_guarantee (fact_args E (scope_of f) env es) E M n.
Proof.
  intros * Site B R C. apply filter_In in Site as [_ Test].
  destruct (row_checked d f i es Test F) as [args Check].
  destruct (inferred_parts_correct d E _ env M n p F es args B R C Check) as [_ Ready].
  exact (supplied_permutations _ _ _ _ _ _ _ Ready).
Qed.

Theorem row_partition : forall d,
  Permutation direct_calls
    (by_function (fun id f => extended_body id f ++ row_sites d id f)
     ++ by_function (after_rows d)).
Proof.
  intros d. apply partition_by_function. intros id f.
  eapply Permutation_trans; [apply split_extended|]. rewrite <- app_assoc.
  apply Permutation_app_head. apply separate_sites.
Qed.

Theorem row_counts :
  (length (by_function (row_sites 16)),length (by_function (after_rows 16))) = (42,106).
Proof. vm_compute. reflexivity. Qed.

Theorem row_site_stable : forall d j f p, d <= j ->
  row_site d f p = true -> row_site j f p = true.
Proof.
  intros d j f [i es] Le Site. unfold row_site,row_check. cbn [snd].
  destruct (row_checked d f i es Site Binary32) as [xs X].
  destruct (row_checked d f i es Site Binary64) as [ys Y].
  rewrite (infer_parts_mono _ (infer_tree j (scope_of f) Binary32) _ _
    (fun e a => infer_tree_stable d j _ _ e a Le) X).
  rewrite (infer_parts_mono _ (infer_tree j (scope_of f) Binary64) _ _
    (fun e a => infer_tree_stable d j _ _ e a Le) Y). reflexivity.
Qed.
