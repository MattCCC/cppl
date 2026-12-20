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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma under_success : forall f i P R, under_value f i P = Some R <->
  i + 1 < index_bound /\ f (i+1) P = Some R.
Proof.
  intros. unfold under_value,checked_bind,checked_index_add.
  destruct (Nat.ltb_spec (i+1) index_bound); [tauto|].
  split; [discriminate|intros [Below _];lia].
Qed.

Lemma under_failure : forall f i P, under_value f i P = None <->
  index_bound <= i + 1 \/ (i + 1 < index_bound /\ f (i+1) P = None).
Proof.
  intros. unfold under_value,checked_bind,checked_index_add.
  destruct (Nat.ltb_spec (i+1) index_bound); intuition lia.
Qed.

Lemma under_overflow : forall f i P e, overflows (under_value f i P) e <->
  only_allocation e \/ e = SubstitutionFailure /\
    (index_bound <= i + 1 \/ (i + 1 < index_bound /\ f (i+1) P = None)).
Proof. intros. unfold overflows. now rewrite under_failure. Qed.

Theorem shifted_body : forall h i P R, under_value (checked_pshift index_bound h) i P = Some R ->
  i + 1 < index_bound /\ R = pshift h (i+1) P.
Proof.
  intros * H. apply under_success in H as [B Run].
  exact (conj B (checked_pshift_refines _ _ _ _ _ Run)).
Qed.

Theorem instantiated_body : forall u i P R, under_value (checked_pinst index_bound u) i P = Some R ->
  i + 1 < index_bound /\ R = pinst u (i+1) P.
Proof.
  intros * H. apply under_success in H as [B Run].
  exact (conj B (checked_pinst_refines _ _ _ _ _ Run)).
Qed.

Theorem nested_defined : forall E sc env M k q n,
  quantified_frame env M k q -> below n M ->
  let us := fact_args E sc env (under_args k q) in
  forall order run, Permutation order us -> arranged rv us order run ->
  let m := run (kernel E (recursive_prop k)) in
  ~ ends m (State M n) Undefined /\ ~ ends m (State M n) Terminated.
Proof.
  intros * Frame B us order run Perm Plan.
  destruct (nested_extract _ _ _ _ Frame) as (p & b & i & P & Ready).
  pose proof Ready as [_ [_ [_ [Input _]]]].
  destruct (has_traversal_map _ _ _ Input) as [f Map].
  exact (checked_defined _ _ _ _ _ _ _
    (under_permuted E sc env M k q p b i P f n Ready Map B order run Perm Plan)).
Qed.
