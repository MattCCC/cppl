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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition typed_quantified id f p env M :=
  (In p (under_sites id f) /\ forall k q, snd p = under_args k q -> quantified_frame env M k q) \/
  (In p (quantify_sites id f) /\ forall k q, snd p = quantify_args k q ->
     quantified_frame env M k q /\ exists t T, binder_type env M q t T).

Lemma typed_ready : forall id f p env M, typed_quantified id f p env M ->
  quantified_ready id f p env M.
Proof.
  intros * [[Site H]|[Site H]].
  - left; split;[exact Site|]. intros k q Eq. exact (quantified_setup _ _ _ _ (H k q Eq)).
  - right; split;[exact Site|]. intros k q Eq. exact (proj1 (H k q Eq)).
Qed.

Theorem typed_source : forall id f i es E env M,
  In (id,f) kernel_functions -> typed_quantified id f (i,es) env M ->
  exists result, forall n, below n M ->
    checked_run (recursive_source E (scope_of f) env i es) M n result enc_of_prop prop_fits.
Proof.
  intros * Owner [[Site Ready]|[Site Ready]].
  - destruct (under_shape id f i es Owner Site) as (k & q & -> & Eq).
    specialize (Ready k q Eq). subst es.
    destruct (nested_extract _ _ _ _ Ready) as (p & b & j & P & H).
    pose proof H as [_ [_ [_ [Input _]]]]. destruct (has_traversal_map _ _ _ Input) as [g G].
    exists (under_value g j P). intros n B.
    exact (under_checked E (scope_of f) env M k q p b j P g n H G B).
  - destruct (quantify_shape id f i es Owner Site) as (k & q & -> & Eq).
    destruct (Ready k q Eq) as [Frame [t [T Ty]]]. subst es.
    destruct (nested_extract _ _ _ _ Frame) as (p & b & j & P & H).
    pose proof H as [_ [_ [_ [Input _]]]]. destruct (has_traversal_map _ _ _ Input) as [g G].
    exists (quantified_value q T g j P). intros n B.
    exact (quantify_checked E (scope_of f) env M k q p b j P g t T n H G Ty B).
Qed.

(* The call and every order of its operands compute the same result. *)
Theorem typed_runs : forall id f i es E env M,
  In (id,f) kernel_functions -> typed_quantified id f (i,es) env M ->
  let us := entry_roles E (kernel E) f env es in
  exists result,
    (forall n, below n M ->
      checked_run (recursive_source E (scope_of f) env i es) M n result enc_of_prop prop_fits) /\
    forall order run, Permutation order us -> arranged rv us order run -> forall n, below n M ->
      checked_run (run (kernel E i)) M n result enc_of_prop prop_fits.
Proof.
  intros * Owner [[Site Ready]|[Site Ready]] us.
  - destruct (under_shape id f i es Owner Site) as (k & q & -> & Eq).
    specialize (Ready k q Eq). subst es.
    destruct (nested_extract _ _ _ _ Ready) as (p & b & j & P & H).
    pose proof H as [_ [_ [_ [Input _]]]]. destruct (has_traversal_map _ _ _ Input) as [g G].
    exists (under_value g j P). split; intros *.
    + intros B. exact (under_checked E (scope_of f) env M k q p b j P g n H G B).
    + intros Perm Plan n B. exact (under_permuted E (scope_of f) env M k q p b j P g n H G B order run Perm Plan).
  - destruct (quantify_shape id f i es Owner Site) as (k & q & -> & Eq).
    destruct (Ready k q Eq) as [Frame [t [T Ty]]]. subst es.
    destruct (nested_extract _ _ _ _ Frame) as (p & b & j & P & H).
    pose proof H as [_ [_ [_ [Input _]]]]. destruct (has_traversal_map _ _ _ Input) as [g G].
    exists (quantified_value q T g j P). split; intros *.
    + intros B. exact (quantify_checked E (scope_of f) env M k q p b j P g t T n H G Ty B).
    + intros Perm Plan n B.
      exact (quantify_permuted E (scope_of f) env M k q p b j P g t T n H G Ty B order run Perm Plan).
Qed.

Theorem typed_ordered : forall id f i es E env M,
  In (id,f) kernel_functions -> typed_quantified id f (i,es) env M ->
  let us := entry_roles E (kernel E) f env es in
  exists result, forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall n, below n M ->
      checked_run (run (kernel E i)) M n result enc_of_prop prop_fits.
Proof.
  intros * Owner Ready us.
  destruct (typed_runs id f i es E env M Owner Ready) as [result [_ Run]].
  exists result. intros order Perm. split;[now apply every_order|].
  intros run Plan n B. exact (Run order run Perm Plan n B).
Qed.

Theorem quantified_defined : forall id f i es E env M n,
  In (id,f) kernel_functions -> typed_quantified id f (i,es) env M -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, Permutation order us -> arranged rv us order run ->
    ~ ends (run (kernel E i)) (State M n) Undefined /\
    ~ ends (run (kernel E i)) (State M n) Terminated.
Proof.
  intros * Owner Ready B us order run Perm Plan.
  destruct (typed_ordered id f i es E env M Owner Ready) as [o All].
  exact (checked_defined _ _ _ _ _ _ _ (proj2 (All order Perm) run Plan n B)).
Qed.
