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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition same_tail {A} (s : state) (p q : exec A) :=
  exists n, forall d, n <= d -> p d s = q d s.

Lemma same_tail_ends : forall A s (p q : exec A), same_tail s p q ->
  forall o, ends p s o <-> ends q s o.
Proof.
  intros * [n Eq] o. split; intros [m Run]; exists (n+m); intros d D.
  - rewrite <- Eq by lia. apply Run;lia.
  - rewrite Eq by lia. apply Run;lia.
Qed.

Lemma same_tail_wp : forall A s (p q : exec A), same_tail s p q ->
  forall Q X, wp p Q X s <-> wp q Q X s.
Proof.
  intros * H Q X. split; intros [o [Run Post]]; exists o; split; try exact Post.
  - exact (proj1 (same_tail_ends _ _ _ _ H o) Run).
  - exact (proj2 (same_tail_ends _ _ _ _ H o) Run).
Qed.

Definition recursive_source E sc env i es :=
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env (ECall (EFunction i) es).

Theorem recursive_orders : forall E sc env M n i k,
  below n M -> check_setup env M k ->
  let us := fact_args E sc env (premise_args k) in
  exists cutoff, forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall d, cutoff <= d ->
      recursive_source E sc env i (premise_args k) d (State M n) =
      run (kernel E i) d (NativeCxxOrderBridge.begun us (State M n)).
Proof.
  intros * B Ready us. destruct (check_arguments E sc env M k Ready) as [Keep [m One]].
  assert (Live : live_heap M (NativeCxxOrderBridge.begun us (State M n))).
  { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
    - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r n))).
    - exact (conj eq_refl B). }
  exists (2+m). intros order Perm. split; [now apply every_order|].
  intros run Plan d D. unfold recursive_source.
  pose proof (premise_source E sc env M n i k d Ready B ltac:(lia)) as Source.
  cbv zeta in Source. rewrite Source.
  symmetry. exact (relative_at_depth _ _ d _ _ _ Plan (One d ltac:(lia)) Keep
    (kernel E i) _ Live).
Qed.

Theorem premise_site_agreement : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (premise_sites id f) ->
  (forall k, es = premise_args k -> check_setup env M k) -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      same_tail (State M n) (recursive_source E (scope_of f) env i es)
        (fun d s => run (kernel E i) d (if free false us then NativeCxxOrderBridge.begun us s else s)).
Proof.
  intros * Owner Site Ready B.
  destruct (premise_shape id f i es Owner Site) as [_ [k Eq]]. subst es.
  destruct (recursive_orders E (scope_of f) env M n i k B (Ready k eq_refl)) as [d All].
  intros us order Perm. destruct (All order Perm) as [Plan Eq]. split;[exact Plan|].
  destruct (check_no_moves E (scope_of f) env M k (Ready k eq_refl)) as [Clean _].
  intros run R. exists d. intros j J. cbv beta.
  replace (free false us) with true by (symmetry; exact (proj2 (NativeCxxOrderBridge.free_unspent _) Clean)).
  exact (Eq run R j J).
Qed.

Theorem premise_site_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (premise_sites id f) ->
  (forall k, es = premise_args k -> check_setup env M k) -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run -> Permutation order us ->
  forall o, ends (recursive_source E (scope_of f) env i es) (State M n) o <->
    ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) o.
Proof.
  intros * Owner Site Ready B us order run Plan Perm o.
  exact (same_tail_ends _ _ _ _
    (proj2 (premise_site_agreement id f i es E env M n Owner Site Ready B order Perm) run Plan) o).
Qed.
