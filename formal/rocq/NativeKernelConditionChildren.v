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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma checked_predicate : forall E M n p c pos,
  below n M -> fetch M p = Some (enc_of_term c) -> term_fits c ->
  checked_run (kernel E predicate_id [RLoc p;RVal (VBool pos)])
    M n (Some (pred c pos)) enc_of_prop prop_fits.
Proof.
  intros * B Get Fit.
  eapply wp_pure;[exact (predicate_spec E (RLoc p) (RVal (VBool pos)) c pos M n B Get eq_refl Fit)| |].
  - intros j r Le [Eq Good]. split;[reflexivity|]. split;[exact Le|]. exists (pred c pos). auto.
  - intros j e Le Fail. split;[reflexivity|]. split;[exact Le|now left].
Qed.

Theorem condition_orders : forall E sc env M obj c pos n,
  condition_pointer env M obj -> fetch M (member obj F_condition) = Some (enc_of_term c) ->
  term_fits c -> below n M ->
  ordered_checked E M n predicate_id (fact_args E sc env (condition_args pos))
    (Some (pred c pos)) enc_of_prop prop_fits.
Proof.
  intros * Ptr Get Fit B.
  destruct (case_field E sc env M obj "condition" F_condition Ptr eq_refl eq_refl) as [_ [_ Read]].
  apply (two_fixed_results _ E M n predicate_id (fact_arg E sc env (branch_member "condition"))
    (fact_arg E sc env (EBool pos)) (RLoc (member obj F_condition)) (RVal (VBool pos))).
  - reflexivity.
  - exact Read.
  - intros j. exists 0. intros. reflexivity.
  - intros j Le. exact (checked_predicate E M j _ c pos (below_later _ _ _ B Le) Get Fit).
Qed.

Theorem specialize_orders : forall E sc env M obj pos u P n,
  condition_pointer env M obj ->
  fetch M (member obj (selected_key pos)) = Some (enc_of_term u) ->
  fetch M (member obj F_motive) = Some (box (enc_of_prop P)) ->
  term_fits u -> prop_fits P -> below n M ->
  ordered_checked E M n (recursive_prop ReplaceBody) (fact_args E sc env (specialize_args pos))
    (checked_pinst index_bound u 0 P) enc_of_prop prop_fits.
Proof.
  intros * Ptr Get Box U Fit B.
  destruct (case_motive E sc env M obj P Ptr Box) as (p & Fetch & _ & _ & _ & Left).
  destruct (selected_field E sc env M obj pos Ptr) as [_ [_ Right]].
  apply (two_fixed_results _ E M n (recursive_prop ReplaceBody)
    (fact_arg E sc env (EUn UDeref (branch_member "motive")))
    (fact_arg E sc env (branch_member (selected_name pos)))
    (RLoc p) (RLoc (member obj (selected_key pos)))).
  - reflexivity.
  - exact Left.
  - exact Right.
  - intros j Le. exact (instantiate_outermost_spec E (RLoc p) (RLoc (member obj (selected_key pos)))
      P u M j (below_later _ _ _ B Le) Fetch Get Fit U).
Qed.

Lemma condition_unit : forall E sc env M obj c pos n,
  condition_pointer env M obj -> fetch M (member obj F_condition) = Some (enc_of_term c) ->
  term_fits c -> below n M ->
  checked_run (recursive_source E sc env predicate_id (condition_args pos))
    M n (Some (pred c pos)) enc_of_prop prop_fits.
Proof.
  intros * Ptr Get Fit B.
  destruct (case_field E sc env M obj "condition" F_condition Ptr eq_refl eq_refl) as [_ [_ Read]].
  set (u := value_unit E kernel_layout (fact_arg E sc env (branch_member "condition")) NativeCxxUnits.ByReference).
  set (v := value_unit E kernel_layout (fact_arg E sc env (EBool pos))
    (NativeCxxUnits.ByValue (RInt KBool))).
  refine (proj1 (two_fixed_results _ E M n predicate_id u v
    (RLoc (member obj F_condition)) (RVal (VBool pos)) _ _ _ eq_refl _ _ _)).
  - intros j. destruct (Read j) as [d R]. exists d. intros. unfold u. rewrite <- reference_action. now apply R.
  - intros j. exists 0. intros. destruct pos;reflexivity.
  - intros j Le. exact (checked_predicate E M j _ c pos (below_later _ _ _ B Le) Get Fit).
Qed.
