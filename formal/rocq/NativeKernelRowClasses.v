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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition selected_row f i es E env F route :=
  if row_site 16 f (i,es) then row_selected E f env i es F route
  else typed_run E (scope_of f) env F route (ECall (EFunction i) es).

Definition type_if_used f entry env M F :=
  row_site 16 f entry = false -> exists q, type_read env M q (TFloat F).

Lemma typed_extra : forall id f entry, In entry (typed_sites id f) ->
  row_site 16 f entry = false.
Proof.
  intros * Site. apply filter_In in Site as [Rest _].
  apply filter_In in Rest as [_ No]. now apply negb_true_iff.
Qed.

Lemma separate_row_classes : forall id f entry, In entry (row_sites 16 id f) ->
  ~ In entry (typed_sites id f).
Proof.
  intros * Site Extra. apply filter_In in Site as [_ Yes].
  pose proof (typed_extra _ _ _ Extra). congruence.
Qed.

Section Combined.
Context (id : positive) (f : func) (i : positive) (es : list expr)
  (E : platform) (env : environment) (M : heap) (n : nat) (p : place) (F : fmt).
Hypothesis Owner : In (id,f) kernel_functions.
Hypothesis Site : In (i,es) (row_and_typed id f).
Hypothesis Fresh : below n M.
Hypothesis Read : fmt_read env M p F.
Hypothesis Clear : operator_clear env.
Hypothesis LocalType : type_if_used f (i,es) env M F.

Theorem both_row_classes : exists r, forall route j, n <= j ->
  pure (row_source E f env i es) M j (eq r) only_allocation /\
  pure (selected_row f i es E env F route) M j (eq r) only_allocation.
Proof.
  unfold selected_row. unfold row_and_typed in Site. apply in_app_iff in Site as [First|Second].
  - assert (Yes : row_site 16 f (i,es) = true) by (apply filter_In in First; tauto).
    rewrite Yes. destruct (row_runs id f i es E env M n p F Owner First Fresh Read Clear)
      as [a [_ Good]]. now exists (part_result p a).
  - pose proof (typed_extra _ _ _ Second) as No. rewrite No.
    destruct (LocalType No) as [q Live].
    destruct (typed_runs id f i es E env M n p q F Second Fresh Read Clear Live)
      as [a [_ Good]]. now exists (typed_result p q a).
Qed.

Theorem classified_routes : exists r, forall route j, n <= j ->
  exists x y, ends (row_source E f env i es) (State M j) x /\
    ends (selected_row f i es E env F route) (State M j) y /\
    factory_exit M j r x /\ factory_exit M j r y.
Proof.
  destruct both_row_classes as [r Ready]. exists r. intros route j Le.
  destruct (Ready route j Le) as [A B].
  destruct (pure_exit _ _ _ _ A) as [x [Left First]].
  destruct (pure_exit _ _ _ _ B) as [y [Right Second]]. now exists x,y.
Qed.

Theorem row_agreement : forall route j k u v x y, n <= j -> n <= k ->
  ends (row_source E f env i es) (State M j) (Returned u x) ->
  ends (selected_row f i es E env F route) (State M k) (Returned v y) ->
  x = y /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * J K A B. destruct both_row_classes as [r Good].
  pose proof (unique_factory_exit _ _ _ _ _ (proj1 (Good route j J)) A) as X.
  pose proof (unique_factory_exit _ _ _ _ _ (proj2 (Good route k K)) B) as Y.
  inversion X; inversion Y; subst. repeat split; assumption.
Qed.

Theorem row_storage_cases : forall route j t ex, n <= j ->
  ends (selected_row f i es E env F route) (State M j) (Raised t ex) ->
  memory t = M /\ j <= next t /\
  (ex = AllocationFailure \/ (exists k, ex = StorageFailure k) \/ (exists k, ex = LengthFailure k) \/ (exists k, ex = ArrayLengthFailure k)).
Proof.
  intros * Le End. destruct both_row_classes as [r Good].
  pose proof (unique_factory_exit _ _ _ _ _ (proj2 (Good route j Le)) End) as H.
  inversion H; subst. split; [reflexivity|]. split; [assumption|].
  destruct ex; unfold only_allocation in *; try discriminate; eauto 6.
Qed.
End Combined.
