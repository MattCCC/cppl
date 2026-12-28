From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive check_case env M : positive -> list expr -> (rv -> Prop) -> (exception_kind -> Prop) -> Prop :=
| SelectCase : forall w s c t f, select_frame env M w s c t f ->
    check_case env M select_id select_args (yields (result_select w s c t f)) only_allocation
| GoalCase : forall pos obj c u P, case_frame env M pos obj c u P ->
    check_case env M (connect_id ImplicationCall) (condition_goal pos)
      (computes (condition_value c pos u P) enc_of_prop prop_fits)
      (overflows (condition_value c pos u P))
| MotiveCase : forall w s P, motive_frame env M w s P ->
    check_case env M motive_id motive_args (motive_post w s P) only_allocation.

Lemma check_site_orders : forall id f i es env M Q X, In (id,f) kernel_functions ->
  In (i,es) (last_checks id f) -> check_case env M i es Q X ->
  forall E n, below n M ->
  let us := entry_roles E (kernel E) f env es in
  pure (recursive_source E (scope_of f) env i es) M n Q X /\
  all_orders us (kernel E i) (returns M n Q) (returns M n X) (State M n).
Proof.
  intros * Owner Site Input E n B. pose proof (last_check_scope _ _ _ Owner Site) as Scope.
  destruct Input as [w s c t g Data|pos obj c u P Data|w s P Data].
  - split;[exact (select_unit_orders E (scope_of f) env M w s c t g n Data Scope B)|
      exact (proj2 (select_orders E (scope_of f) env M w s c t g n Data Scope B))].
  - split;[exact (condition_unit_goal E (scope_of f) env M pos obj c u P n Data B)|
      exact (proj2 (condition_goal_orders E (scope_of f) env M pos obj c u P n Data B))].
  - exact (motive_orders E (scope_of f) env M w s P n Data B).
Qed.

Lemma check_case_exception : forall env M i es Q X, check_case env M i es Q X ->
  forall e, X e -> substitution_fails e.
Proof.
  intros * Input. destruct Input; intros e Fail; [now left| |now left].
  destruct Fail as [A|[S _]]; [now left|now right].
Qed.

Definition last_ready id f i es env M :=
  In (i,es) (last_checks id f) /\ exists Q X, check_case env M i es Q X.

Theorem last_permuted : forall id f i es env M, In (id,f) kernel_functions ->
  last_ready id f i es env M ->
  exists (Q : rv -> Prop) (X : exception_kind -> Prop), (forall e, X e -> substitution_fails e) /\
  forall E n, below n M ->
  let us := entry_roles E (kernel E) f env es in
  pure (recursive_source E (scope_of f) env i es) M n Q X /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> pure (run (kernel E i)) M n Q X.
Proof.
  intros * Owner [Site [Q [X Case]]]. exists Q,X.
  split; [exact (check_case_exception _ _ _ _ _ _ Case)|].
  exact (check_site_orders _ _ _ _ _ _ _ _ Owner Site Case).
Qed.

Lemma pure_excludes_ub : forall A (m : exec A) M n Q X, pure m M n Q X ->
  ~ ends m (State M n) Undefined /\ ~ ends m (State M n) Terminated.
Proof.
  intros * [res [[d Done] Post]]. split; intros [h Bad];
    specialize (Done (d+h) ltac:(lia)); rewrite (Bad (d+h) ltac:(lia)) in Done;
    injection Done as <-; exact Post.
Qed.

Theorem last_defined : forall id f i es env M E n, In (id,f) kernel_functions ->
  last_ready id f i es env M -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run ->
    ~ ends (run (kernel E i)) (State M n) Undefined /\
    ~ ends (run (kernel E i)) (State M n) Terminated.
Proof.
  intros * Owner Ready B us order run Plan.
  destruct (last_permuted _ _ _ _ _ _ Owner Ready) as (Q & X & _ & All).
  exact (pure_excludes_ub _ _ _ _ _ _
    (proj2 (proj2 (All E n B) order (arrangement_permutation rv _ _ _ Plan)) run Plan)).
Qed.
