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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition quantify_prefix E sc env q :=
  [fact_arg E sc env (EArrow (EId (quant_name q) []) "binder")].

Lemma binder_read : forall E sc env M k q, under_setup env M k q ->
  Forall (stable_read (live_heap M)) (quantify_prefix E sc env q).
Proof.
  intros * [[a [obj [v [Name [Ptr _]]]]] _].
  constructor;[|constructor]. exact (stable_named E sc env M _ _
    (quant_binder_field E sc env M q a obj Name Ptr)).
Qed.

Lemma quantify_last : forall E sc env k q,
  final_trial (quantify_prefix E sc env q) (fact_arg E sc env (under_call k q)).
Proof. intros. destruct k,q; repeat constructor. Qed.

Definition orders_agree E sc env M i es :=
  let us := fact_args E sc env es in
  exists cutoff, forall d, cutoff <= d -> forall order run, arranged rv us order run ->
  forall j, below j M ->
    recursive_source E sc env i es d (State M j) = run (kernel E i) d (begun us (State M j)).

Lemma live_begun : forall M us j, below j M -> live_heap M (begun us (State M j)).
Proof.
  intros * B. unfold live_heap, begun. destruct (interfere us); cbn [memory next];
    split; [reflexivity | eapply below_later; [exact B | lia] | reflexivity | exact B].
Qed.

Theorem quantify_orders : forall E sc env M k q, quantified_frame env M k q ->
  orders_agree E sc env M (quantify_id q) (quantify_args k q).
Proof.
  intros * Frame. destruct (final_order_from rv E (live_heap M) 2 _ _
    (quantify_last E sc env k q) (binder_read E sc env M k q (quantified_setup _ _ _ _ Frame))
    (under_preserves E sc env M k q Frame)) as [m Orders].
  exists m. intros d D order run Plan j B.
  exact (Orders d D order run Plan (kernel E (quantify_id q)) (State M j) (live_begun M _ j B)).
Qed.

Lemma orders_all : forall E sc env M i es, orders_agree E sc env M i es ->
  forall n, below n M -> let us := fact_args E sc env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      exists m, forall d, m <= d ->
        recursive_source E sc env i es d (State M n) = run (kernel E i) d (begun us (State M n)).
Proof.
  intros * [m Orders] n B us order Perm. split; [now apply every_order|].
  intros run Plan. exists m. intros d D. exact (Orders d D order run Plan n B).
Qed.

Lemma orders_wp : forall E sc env M i es, orders_agree E sc env M i es ->
  forall n, below n M -> let us := fact_args E sc env es in
  forall order run, Permutation order us -> arranged rv us order run ->
  forall Q X, wp (recursive_source E sc env i es) Q X (State M n) <->
              wp (run (kernel E i)) Q X (begun us (State M n)).
Proof.
  intros * H n B us order run Perm Plan Q X.
  destruct (proj2 (orders_all E sc env M i es H n B order Perm) run Plan) as [m Same].
  split; intros [o [[d Run] Post]]; exists o; split; try exact Post; exists (d + m); intros j J.
  - rewrite <- Same by lia. apply Run. lia.
  - rewrite Same by lia. apply Run. lia.
Qed.
