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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma partial_row_identity : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (partial_rows 16 id f) ->
  i = disjunction_id /\ es = disjunction_args.
Proof.
  intros * Member Site.
  assert (Listed : In (i,es) (by_function (partial_rows 16))).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite partial_row_exact in Listed. destruct Listed as [Eq|[]]. now injection Eq.
Qed.

Lemma branch_shape : forall sc F x y a,
  infer_tree 16 sc F (le_branch x y) = Some a -> exists P, a = PropPart P.
Proof.
  intros * H. unfold le_branch in H.
  change (match infer_parts (infer_tree 15 sc F)
      [ECall (EFunction (floats "f2" 0)) [EId "FloatOp::FLe" []; EId "f" [];
        variable_call (floats "var" 0) x; variable_call (floats "var" 0) y]] with
    | Some args => infer_build F (floats "is1" 0) args | None => None end = Some a) in H.
  destruct (infer_parts _ _) eqn:Args; [|discriminate].
  apply infer_build_sound in H. inversion H; eauto.
Qed.

Lemma disjunction_shape : forall sc F args,
  infer_parts (infer_tree 16 sc F) disjunction_args = Some args ->
  exists P Q, args = [PropPart P;PropPart Q].
Proof.
  intros * Check. unfold disjunction_args in Check. cbn [infer_parts] in Check.
  destruct (infer_tree _ _ _ (le_branch 1 0)) as [a|] eqn:A; [|discriminate].
  destruct (infer_tree _ _ _ (le_branch 0 1)) as [b|] eqn:B; [|discriminate].
  injection Check as <-. destruct (branch_shape _ _ _ _ _ A) as [P ->].
  destruct (branch_shape _ _ _ _ _ B) as [Q ->]. now exists P,Q.
Qed.

Theorem partial_scheduled : forall E sc env M n p F args,
  below n M -> fmt_read env M p F -> operator_clear env ->
  infer_parts (infer_tree 16 sc F) disjunction_args = Some args ->
  exists v, part_fits v /\ forall pick path, strategy_ok pick ->
    let e := ECall (EFunction disjunction_id) disjunction_args in
    scheduled_fact E sc env M n e (part_result p v) (row_run 17 E sc env F pick path e).
Proof.
  intros * B R C Check. destruct (disjunction_shape _ _ _ Check) as [P [Q ->]].
  destruct (inferred_parts_correct 16 E sc env M n p F _ _ B R C Check) as [Fits _].
  apply Forall_cons_iff in Fits as [HP Rest]. apply Forall_cons_iff in Rest as [HQ _].
  exists (PropPart (POr P Q)). split; [exact (conj HP HQ)|].
  intros pick path OK e.
  pose proof (children_scheduled E sc env M n p _ _ _ _
    (row_scheduled 16 E sc env M n p F pick B R C OK) Check path 0) as Children.
  destruct (OK path disjunction_id
    (row_children (row_run 16 E sc env F pick) path 0 disjunction_args)) as [order Plan].
  exact (OrderNode _ _ _ _ _ _ _ _ _ _ _ _ Children (disjunction_factory E M n P Q B HP HQ) Plan).
Qed.

Theorem all_rows_scheduled : forall id f i es E env M n p F,
  In (id,f) kernel_functions -> In (i,es) (row_sites 16 id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  let e := ECall (EFunction i) es in
  exists a, part_fits a /\ forall pick path, strategy_ok pick ->
    scheduled_fact E (scope_of f) env M n e (part_result p a)
      (row_run 17 E (scope_of f) env F pick path e).
Proof.
  intros * Member Site B R C.
  destruct (whole_row 16 f (i,es)) eqn:Full.
  - assert (Good : In (i,es) (whole_sites 16 id f)) by (apply filter_In; now split).
    exact (whole_correct 16 id f i es E env M n p F Good B R C).
  - assert (Extra : In (i,es) (partial_rows 16 id f)).
    { apply filter_In. split; [exact Site|]. now rewrite Full. }
    destruct (partial_row_identity _ _ _ _ Member Extra) as [-> ->].
    apply filter_In in Site as [_ Test]. destruct (row_checked _ _ _ _ Test F) as [args Check].
    exact (partial_scheduled E _ env M n p F _ B R C Check).
Qed.
