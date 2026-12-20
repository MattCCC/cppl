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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition row_source E f env i es :=
  eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) (scope_of f) env (ECall (EFunction i) es).

Definition row_selected E f env i es F route :=
  row_run 17 E (scope_of f) env F (indexed_strategy route) [] (ECall (EFunction i) es).

Section Runs.
Context (id : positive) (f : func) (i : positive) (es : list expr)
  (E : platform) (env : environment) (M : heap) (n : nat) (p : place) (F : fmt).
Hypothesis Owner : In (id,f) kernel_functions.
Hypothesis Site : In (i,es) (row_sites 16 id f).
Hypothesis Fresh : below n M.
Hypothesis Read : fmt_read env M p F.
Hypothesis Clear : operator_clear env.

Theorem row_runs : exists a, part_fits a /\ forall route j, n <= j ->
  pure (row_source E f env i es) M j (eq (part_result p a)) only_allocation /\
  pure (row_selected E f env i es F route) M j (eq (part_result p a)) only_allocation.
Proof.
  destruct (all_rows_scheduled id f i es E env M n p F Owner Site Fresh Read Clear)
    as [a [Fit All]]. exists a. split; [exact Fit|].
  intros route j Le. exact (source_and_schedule _ _ _ _ _ _ _ _
    (All _ [] (indexed_strategy_ok route)) j Le).
Qed.

Theorem row_termination : forall route j, n <= j ->
  exists a x y, ends (row_source E f env i es) (State M j) x /\
    ends (row_selected E f env i es F route) (State M j) y /\
    factory_exit M j (part_result p a) x /\ factory_exit M j (part_result p a) y.
Proof.
  intros route j Le. destruct row_runs as [a [_ Good]]. destruct (Good route j Le) as [A B].
  destruct (pure_exit _ _ _ _ A) as [x [Left First]].
  destruct (pure_exit _ _ _ _ B) as [y [Right Second]]. now exists a,x,y.
Qed.

Theorem row_source_agreement : forall route j u x, n <= j ->
  ends (row_source E f env i es) (State M j) (Returned u x) ->
  memory u = M /\ j <= next u /\
  ((exists k, j <= k /\ ends (row_selected E f env i es F route)
     (State M j) (Returned (State M k) x)) \/
   (exists k ex, j <= k /\ storage_failure ex = true /\
     ends (row_selected E f env i es F route) (State M j) (Raised (State M k) ex))).
Proof.
  intros * Size Source. destruct row_runs as [a [_ Good]].
  destruct (Good route j Size) as [A B].
  pose proof (unique_factory_exit _ _ _ _ _ A Source) as First.
  inversion First; subst. split; [reflexivity|]. split; [assumption|].
  destruct (pure_exit _ _ _ _ B) as [y [End Exit]]. destruct Exit.
  - left. eauto.
  - right. unfold only_allocation in *. eauto.
Qed.

Theorem row_two_routes : forall left right j k u v x y, n <= j -> n <= k ->
  ends (row_selected E f env i es F left) (State M j) (Returned u x) ->
  ends (row_selected E f env i es F right) (State M k) (Returned v y) ->
  x = y /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * J K A B. destruct row_runs as [a [_ Good]].
  pose proof (unique_factory_exit _ _ _ _ _ (proj2 (Good left j J)) A) as X.
  pose proof (unique_factory_exit _ _ _ _ _ (proj2 (Good right k K)) B) as Y.
  inversion X; inversion Y; subst. repeat split; assumption.
Qed.

Theorem row_no_undefined : forall route j o, n <= j ->
  ends (row_selected E f env i es F route) (State M j) o ->
  o <> Undefined /\ o <> Terminated.
Proof.
  intros * Le End. destruct row_runs as [a [_ Good]].
  exact (factory_exit_safe _ _ _ _ (unique_factory_exit _ _ _ _ _ (proj2 (Good route j Le)) End)).
Qed.
End Runs.
