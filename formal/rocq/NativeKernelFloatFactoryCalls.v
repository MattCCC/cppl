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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition whole_row d f (p : site) :=
  let check F := match infer_tree (S d) (scope_of f) F (ECall (EFunction (fst p)) (snd p))
                 with Some _ => true | None => false end in
  check Binary32 && check Binary64.

Definition whole_sites d id f := filter (whole_row d f) (row_sites d id f).
Definition partial_rows d id f :=
  filter (fun p => negb (whole_row d f p)) (row_sites d id f).

Lemma whole_checked : forall d id f i es, In (i,es) (whole_sites d id f) ->
  forall F, exists a, infer_tree (S d) (scope_of f) F (ECall (EFunction i) es) = Some a.
Proof.
  intros * Site. apply filter_In in Site as [_ Test].
  unfold whole_row in Test. cbn [fst snd] in Test. apply andb_true_iff in Test as [A B].
  intros [].
  - destruct (infer_tree _ _ _ _) eqn:Checked in A; [eauto|discriminate].
  - destruct (infer_tree _ _ _ _) eqn:Checked in B; [eauto|discriminate].
Qed.

Theorem whole_correct : forall d id f i es E env M n p F, In (i,es) (whole_sites d id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  let e := ECall (EFunction i) es in
  exists a, part_fits a /\
  forall pick path, strategy_ok pick ->
    scheduled_fact E (scope_of f) env M n e (part_result p a)
      (row_run (S d) E (scope_of f) env F pick path e).
Proof.
  intros * Site B R C e. destruct (whole_checked _ _ _ _ _ Site F) as [a Test].
  exists a. split.
  - exact (proj1 (inferred_tree_correct (S d) E _ env M n p F B R C _ _ Test)).
  - intros pick path OK. exact (row_scheduled _ E _ env M n p F pick B R C OK _ _ Test path).
Qed.

Theorem whole_exits : forall d id f i es E env M n p F, In (i,es) (whole_sites d id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  let sc := scope_of f in
  let e := ECall (EFunction i) es in
  exists a, part_fits a /\ forall pick path, strategy_ok pick ->
    exists x y, ends (eval kernel_names kernel_global kernel_layout E kernel_tables
        (kernel E) sc env e) (State M n) x /\
      ends (row_run (S d) E sc env F pick path e) (State M n) y /\
      factory_exit M n (part_result p a) x /\ factory_exit M n (part_result p a) y.
Proof.
  intros * Site B R C sc e.
  destruct (whole_correct _ _ _ _ _ E _ _ _ _ _ Site B R C) as [a [Fit All]].
  exists a. split; [exact Fit|]. intros pick path OK.
  exact (schedules_complete _ _ _ _ _ _ _ _ (All pick path OK) n (le_n n)).
Qed.

Theorem whole_counts :
  (length (by_function (whole_sites 16)),length (by_function (partial_rows 16))) = (41,1).
Proof. vm_compute. reflexivity. Qed.

Theorem whole_agrees : forall d id f i es E env M n p F, In (i,es) (whole_sites d id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  let e := ECall (EFunction i) es in
  forall pick pick' j k u v x y, strategy_ok pick -> strategy_ok pick' ->
  n <= j -> n <= k ->
  ends (row_run (S d) E (scope_of f) env F pick [] e) (State M j) (Returned u x) ->
  ends (row_run (S d) E (scope_of f) env F pick' [] e) (State M k) (Returned v y) ->
  x = y /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * Site B R C e pick pick' j k u v x y A D J K Left Right.
  destruct (whole_correct _ _ _ _ _ E _ _ _ _ _ Site B R C) as [a [_ Good]].
  pose proof (schedules_agree _ _ _ _ _ _ _ _ _ (Good pick [] A) (Good pick' [] D)
    j k u v x y J K Left Right) as Result. tauto.
Qed.

Definition disjunction_id := prop_header "Proposition::disjunction" 0.

Definition le_branch (x y : Z) :=
  ECall (EFunction (floats "is1" 0))
    [ECall (EFunction (floats "f2" 0))
       [EId "FloatOp::FLe" []; EId "f" [];
        variable_call (floats "var" 0) x; variable_call (floats "var" 0) y]].

Definition disjunction_args := [le_branch 1 0; le_branch 0 1].

Theorem partial_row_exact : by_function (partial_rows 16) =
  [(disjunction_id,disjunction_args)].
Proof. vm_compute. reflexivity. Qed.
