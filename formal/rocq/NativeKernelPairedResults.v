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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive pair_frame env M : traversal_mode -> positive -> list expr -> prop -> Prop :=
| ConnectFrame : forall k c obj P Q, connective_frame env M c obj P Q ->
    pair_frame env M k (connect_id c) (connect_args k c) (connect_prop c P Q)
| EqualFrame : forall k p T x y, equality_frame env M p T x y ->
    pair_frame env M k equal_id (equal_args k) (PEq T x y).

Definition paired_ready id fn i es env M :=
  In (i,es) (paired_sites id fn) /\ exists k b z h g P, walk_scope env M k b z h g /\
    pair_frame env M k i es P.

Lemma paired_body : forall E sc env M k b z i g j es P,
  walk_scope env M k b z i g -> pair_frame env M k j es P ->
  forall n, below n M -> ordered_checked E M n j (fact_args E sc env es)
    (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * Scope Frame n B. destruct Frame as [k c obj P Q Input|k p T x y Input].
  - exact (connective_orders E sc env M k b z i g c obj P Q n Scope Input B).
  - exact (equality_orders E sc env M k b z i g p T x y n Scope Input B).
Qed.

Theorem paired_specification : forall E sc env M k b z i g j es P,
  walk_scope env M k b z i g -> pair_frame env M k j es P ->
  exists f, entered_body M b k f /\ forall n, below n M ->
    ordered_checked E M n j (fact_args E sc env es) (f i P) enc_of_prop prop_fits.
Proof.
  intros * Scope Frame. pose proof Scope as [_ [Input _]].
  destruct (walk_matches M b k g Input) as [f [Entry Eq]].
  exists f. split; [exact Entry|]. intros n B. rewrite Eq.
  exact (paired_body E sc env M k b z i g j es P Scope Frame n B).
Qed.

Theorem paired_site_result : forall id fn j es E env M,
  paired_ready id fn j es env M ->
  let us := entry_roles E (kernel E) fn env es in
  exists o, forall n, below n M ->
    checked_run (recursive_source E (scope_of fn) env j es) M n o enc_of_prop prop_fits /\
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run -> checked_run (run (kernel E j)) M n o enc_of_prop prop_fits.
Proof.
  intros * [_ (k & b & z & i & g & P & Scope & Frame)] us.
  exists (checked_pwalk index_bound g i P). intros n B.
  split;[|exact (proj2 (paired_body E (scope_of fn) env M k b z i g j es P Scope Frame n B))].
  destruct Frame as [k c obj P Q Input|k p T x y Input].
  - exact (connective_source E (scope_of fn) env M k b z i g c obj P Q n Scope Input B).
  - exact (equality_source E (scope_of fn) env M k b z i g p T x y n Scope Input B).
Qed.

Theorem paired_site_safety : forall id fn j es E env M n,
  paired_ready id fn j es env M -> below n M ->
  let us := entry_roles E (kernel E) fn env es in
  forall order run, arranged rv us order run ->
    ~ ends (run (kernel E j)) (State M n) Undefined /\
    ~ ends (run (kernel E j)) (State M n) Terminated.
Proof.
  intros * Ready B us order run Plan.
  destruct (paired_site_result id fn j es E env M Ready) as [o All].
  pose proof (proj2 (All n B)) as Orders.
  exact (checked_defined _ _ _ _ _ _ _ (proj2 (Orders order (arrangement_permutation rv _ _ _ Plan)) run Plan)).
Qed.

Theorem paired_site_return : forall id fn j es E env M n t r,
  paired_ready id fn j es env M -> below n M ->
  ends (recursive_source E (scope_of fn) env j es) (State M n) (Returned t r) ->
  let us := entry_roles E (kernel E) fn env es in
  forall order run, arranged rv us order run -> forall m, below m M ->
    (forall s a, ends (run (kernel E j)) (State M m) (Returned s a) -> memory t = memory s /\ r = a) /\
    (forall s e, ends (run (kernel E j)) (State M m) (Raised s e) -> only_allocation e).
Proof.
  intros * Ready B End us order run Plan m Bound.
  destruct (paired_site_result id fn j es E env M Ready) as [o All].
  pose proof (proj1 (All n B)) as Src.
  pose proof (proj2 (proj2 (All m Bound) order (arrangement_permutation rv _ _ _ Plan)) run Plan) as Dst.
  split.
  - intros s a Done. exact (common_checked_return _ _ _ _ _ _ _ _ _ Src Dst t r s a End Done).
  - intros s e Err. exact (cannot_mix_overflow _ _ _ _ _ _ _ _ _ Src Dst t r s e End Err).
Qed.
