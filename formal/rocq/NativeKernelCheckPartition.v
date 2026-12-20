From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition through_check id f := routed_body id f ++ last_checks id f.

Lemma split_checks : forall id f, Permutation (body_sites f)
  (through_check id f ++ after_checks id f).
Proof.
  intros id f. unfold through_check. rewrite <- app_assoc.
  transitivity (routed_body id f ++ after_pairs id f).
  - exact (split_pairs id f).
  - rewrite (separate_checks id f). reflexivity.
Qed.

Theorem through_partition : Permutation direct_calls
    (by_function through_check ++ by_function after_checks).
Proof. apply partition_by_function. exact split_checks. Qed.

Theorem check_under_partition : forall f, Permutation (body_sites f) (through_check recursive_id f).
Proof.
  intros f. pose proof (split_checks recursive_id f) as H.
  rewrite no_check_remainder,app_nil_r in H. exact H.
Qed.

Definition typed_sites id f := substitution_sites id f ++ last_checks id f.
Definition fully_classified id f := classified_sites id f ++ typed_sites id f.

Theorem through_counts :
  (length direct_calls,length (by_function binder_sites),length (by_function classified_sites),
    length (by_function paired_sites),length (by_function last_checks),length (by_function after_checks)) =
     (950,813,82,8,4,43).
Proof. vm_compute. reflexivity. Qed.

Theorem typed_counts : (length (by_function typed_sites),length (by_function fully_classified)) = (20,102).
Proof. vm_compute. reflexivity. Qed.

Definition typed_call id f i es env M :=
  substitution_ready id f i es env M \/ last_ready id f i es env M.

Lemma typed_membership : forall id f i es env M, typed_call id f i es env M ->
  In (i,es) (typed_sites id f).
Proof.
  intros * [H|[H _]]; apply in_or_app; [left;exact (substitution_member _ _ _ _ _ _ H)|now right].
Qed.

Theorem typed_body : forall id f i es E env M,
  In (id,f) kernel_functions -> typed_call id f i es env M ->
  let us := entry_roles E (kernel E) f env es in
  exists (Q : rv -> Prop) (X : exception_kind -> Prop), (forall e, X e -> substitution_fails e) /\
  forall n, below n M ->
    pure (row_source E f env i es) M n Q X /\
    all_orders us (kernel E i) (returns M n Q) (returns M n X) (State M n).
Proof.
  intros * Owner [[H|H]|H] us.
  - destruct (typed_source id f i es E env M Owner H) as [o Checked].
    pose proof (quantified_orders id f i es E env M Owner (typed_ready _ _ _ _ _ H)) as Orders.
    exists (computes o enc_of_prop prop_fits),(overflows o).
    split; [intros e [Alloc|[Sub _]]; [now left|now right]|].
    intros n B. split;[exact (Checked n B)|]. intros order Perm.
    destruct (orders_all _ _ _ _ _ _ Orders n B order Perm) as [Ex Same].
    split;[exact Ex|]. intros run Plan.
    exact (checked_tail _ _ _ _ _ _ _ _ (Same run Plan) (Checked n B)).
  - destruct (paired_site_result id f i es E env M H) as [o Orders].
    exists (computes o enc_of_prop prop_fits),(overflows o).
    split;[intros e [Alloc|[Sub _]]; [now left|now right]|exact Orders].
  - destruct (last_permuted _ _ _ _ _ _ Owner H) as (Q & X & Fail & Orders).
    exists Q,X. split;[exact Fail|exact (Orders E)].
Qed.
