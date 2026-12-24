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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition ordered_groups id f := classified_sites id f ++ paired_sites id f.
Definition routed_body id f := binder_sites id f ++ ordered_groups id f.

Lemma split_pairs : forall id f, Permutation (body_sites f)
  (routed_body id f ++ after_pairs id f).
Proof.
  intros id f. transitivity (binder_sites id f ++ classified_sites id f ++ after_quantify id f).
  - exact (binder_split id f).
  - unfold routed_body,ordered_groups. rewrite <- !app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. rewrite (pairs_split id f). reflexivity.
Qed.

Theorem paired_partition : Permutation direct_calls
    (by_function routed_body ++ by_function after_pairs).
Proof. apply partition_by_function. exact split_pairs. Qed.

Theorem paired_total :
  (length direct_calls,length (by_function binder_sites),length (by_function classified_sites),
    length (by_function paired_sites),length (by_function after_pairs)) = (956,819,82,8,47).
Proof. vm_compute. reflexivity. Qed.

Lemma no_prop_remainder : forall k f, after_pairs (recursive_prop k) f = [].
Proof. intros [] f; reflexivity. Qed.

Theorem recursive_body_partition : forall k f,
  Permutation (body_sites f) (routed_body (recursive_prop k) f).
Proof.
  intros k f. pose proof (split_pairs (recursive_prop k) f) as H.
  rewrite no_prop_remainder,app_nil_r in H. exact H.
Qed.

Definition substitution_sites id f := quantified_sites id f ++ paired_sites id f.
Definition substitution_ready id f i es env M :=
  typed_quantified id f (i,es) env M \/ paired_ready id f i es env M.

Theorem substitution_counts : owner_sizes (fun _ => substitution_sites) =
  [("shift",8);("instantiate",8)].
Proof. vm_compute. reflexivity. Qed.

Lemma substitution_member : forall id f i es env M, substitution_ready id f i es env M ->
  In (i,es) (substitution_sites id f).
Proof.
  intros * [[[H _]|[H _]]|[H _]]; apply in_or_app.
  - left;apply in_or_app;now left.
  - left;apply in_or_app;now right.
  - now right.
Qed.

Theorem substitution_permuted : forall id f i es E env M,
  In (id,f) kernel_functions -> substitution_ready id f i es env M ->
  let us := entry_roles E (kernel E) f env es in
  exists o, forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall n, below n M ->
    checked_run (run (kernel E i)) M n o enc_of_prop prop_fits.
Proof.
  intros * Owner [H|H].
  - exact (typed_ordered id f i es E env M Owner H).
  - destruct (paired_site_result id f i es E env M H) as [o All].
    exists o. intros order Perm. split;[now apply every_order|].
    intros run Plan n B. exact (proj2 (proj2 (All n B) order Perm) run Plan).
Qed.

Theorem substitution_safe : forall id f i es E env M n,
  In (id,f) kernel_functions -> substitution_ready id f i es env M -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run ->
    ~ ends (run (kernel E i)) (State M n) Undefined /\
    ~ ends (run (kernel E i)) (State M n) Terminated.
Proof.
  intros * Owner H B us order run Plan.
  destruct (substitution_permuted id f i es E env M Owner H) as [o All].
  exact (checked_defined _ _ _ _ _ _ _
    (proj2 (All order (arrangement_permutation rv _ _ _ Plan)) run Plan n B)).
Qed.
