From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelRightReads NativeKernelMotiveOrders NativeKernelCleanActions NativeKernelSpendingOrders NativeKernelCheckOutcomes NativeKernelCheckPartition NativeKernelCheckPlans NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelAllSiteCases NativeKernelReturningSites NativeKernelComparisonExits NativeKernelComparisonRuns NativeKernelConversionSupply NativeKernelComparisonSites NativeKernelComparisonPlans NativeKernelCheckExits NativeKernelPredicateRuns NativeKernelClassifiedSites NativeKernelCondition NativeKernelPredicateDispatch NativeKernelPredicateSites NativeKernelNanPartition NativeKernelEqualityExits NativeKernelEqualitySchedules NativeKernelCheckedOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* Both operands compute references. Even a negative optional answer
   must be reproduced, although the usual motive post permits None. *)
Definition motive_type := int_type_method (EArrow (EId "quantified" []) "binder").
Definition motive_box := body_expr UniversalBody.

Theorem motive_same_depth : forall E sc env M n w s P,
  motive_frame env M w s P -> below n M ->
  @same_depth_orders rv E (fact_args E sc env motive_args) (State M n).
Proof.
  intros * (a & obj & Name & Ptr & TypeRead & Body & Fit & Ok) B.
  pose proof (quant_binder_field E sc env M UniversalBody a obj Name Ptr) as Binder.
  pose proof (quant_body_field E sc env M UniversalBody a obj Name Ptr) as Field.
  destruct (boxed_place E sc env M _ _ _ Field Body) as [_ [p [Fetch [_ Read]]]].
  pose proof (int_method_read E sc env M _ _ w (sign_number s) n Binder TypeRead B (S n)
    (Nat.le_succ_diag_r n)) as Call.
  refine (clean_right_orders rv E (fact_arg E sc env motive_type) (fact_arg E sc env motive_box)
    (State M n) (RLoc p) _ _ (conj eq_refl eq_refl) (conj eq_refl eq_refl) _ Call _).
  - exists 2. intros d Ge. exact (Read d (S n) Ge).
  - intros [N j] y [Mem _]. cbn in Mem. subst N.
    exists 2. intros d Ge. exact (Read d j Ge).
Qed.

Lemma motive_call : forall E sc env, recursive_source E sc env motive_id motive_args =
  operands E false (fact_args E sc env motive_args) (kernel E motive_id).
Proof. reflexivity. Qed.

Theorem motive_exact : forall E sc env M n w s P,
  motive_frame env M w s P -> below n M ->
  forall order run, arranged rv (fact_args E sc env motive_args) order run ->
  forall result, ends (recursive_source E sc env motive_id motive_args) (State M n) result <->
    ends (NativeCxxOrderBridge.begun_run (fact_args E sc env motive_args) run (kernel E motive_id))
      (State M n) result.
Proof.
  intros * Frame B order run Plan result. rewrite motive_call.
  exact (iff_trans (same_depth_exits _ _ _ _ (motive_same_depth E sc env M n w s P Frame B)
      order run Plan (kernel E motive_id) result)
    (iff_sym (NativeCxxOrderBridge.begun_ends rv (fact_args E sc env motive_args) run
      (kernel E motive_id) (State M n) result))).
Qed.

Theorem motive_unique : forall E sc env M n w s P,
  motive_frame env M w s P -> below n M ->
  exists result, valid_call_exit M n (motive_post w s P) result /\
    ends (recursive_source E sc env motive_id motive_args) (State M n) result /\
    forall order run, arranged rv (fact_args E sc env motive_args) order run ->
    forall value, ends (NativeCxxOrderBridge.begun_run (fact_args E sc env motive_args) run
      (kernel E motive_id)) (State M n) value <-> value = result.
Proof.
  intros * Frame B.
  pose proof (proj1 (motive_orders E sc env M w s P n Frame B)) as Original.
  destruct (pure_call_exit _ _ _ _ _ Original (fun _ H => or_introl H)) as [[o End] Good].
  exists o. split;[exact (Good _ End)|].
  assert (Source : ends (recursive_source E sc env motive_id motive_args) (State M n) o).
  { rewrite motive_call. exact End. }
  split;[exact Source|]. intros order run Plan value.
  rewrite <- (motive_exact E sc env M n w s P Frame B order run Plan value).
  split;[|intros ->;exact Source]. destruct Source as [d R]. intros [h V].
  specialize (R (h+d) ltac:(lia)). rewrite (V (h+d) ltac:(lia)) in R. now injection R.
Qed.
