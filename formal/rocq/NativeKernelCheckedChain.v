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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition checked_bind {A B} (o : option A) (f : A -> option B) :=
  match o with Some a => f a | None => None end.

Definition checked_run {A} (m : exec rv) M n (o : option A) enc fit :=
  pure m M n (computes o enc fit) (overflows o).

Lemma checked_chain : forall A B (o : option A) (f : A -> option B) enc fit dec good m k M n,
  checked_run m M n o enc fit ->
  (forall a, o = Some a -> fit a -> forall j, n <= j ->
    checked_run (k (RVal (enc a))) M j (f a) dec good) ->
  checked_run (chain m k) M n (checked_bind o f) dec good.
Proof.
  intros * First Then. apply wp_chain.
  eapply wp_pure; [exact First| |].
  - intros j r Le [a [Eq [-> Fit]]]. unfold checked_bind. rewrite Eq.
    eapply wp_pure; [exact (Then a Eq Fit j Le)| |].
    + intros l b L Got. split;[reflexivity|]. split;[cbn;lia|exact Got].
    + intros l e L Err. split;[reflexivity|]. split;[cbn;lia|exact Err].
  - intros j e Le Err. split;[reflexivity|]. split;[exact Le|].
    exact (overflows_mono A B o (checked_bind o f) e Err ltac:(intros ->;reflexivity)).
Qed.

Lemma checked_tail : forall A M n m m' (o : option A) enc fit,
  same_tail (State M n) m m' -> checked_run m M n o enc fit -> checked_run m' M n o enc fit.
Proof.
  intros * Same Run. exact (proj1 (same_tail_wp _ _ _ _ Same _ _) Run).
Qed.

Lemma checked_terminal : forall A M n m (o : option A) enc fit,
  checked_run m M n o enc fit ->
  (exists j a, n <= j /\ o = Some a /\ fit a /\
    ends m (State M n) (Returned (State M j) (RVal (enc a)))) \/
  (exists j e, n <= j /\ overflows o e /\ ends m (State M n) (Raised (State M j) e)).
Proof.
  intros * [res [End Post]]. destruct res as [[N j] r|[N j] e| |]; try contradiction.
  - destruct Post as [Eq [Le [a [O [-> Good]]]]]. cbn in Eq. subst N.
    left. exists j,a. auto.
  - destruct Post as [Eq [Le Err]]. cbn in Eq. subst N.
    right. exists j,e. auto.
Qed.

Lemma checked_defined : forall A M n m (o : option A) enc fit,
  checked_run m M n o enc fit ->
  ~ ends m (State M n) Undefined /\ ~ ends m (State M n) Terminated.
Proof.
  intros * [res [[d Done] Post]]. split; intros [h Bad];
    specialize (Done (d+h) ltac:(lia)); rewrite (Bad (d+h) ltac:(lia)) in Done;
    injection Done as <-; exact Post.
Qed.
