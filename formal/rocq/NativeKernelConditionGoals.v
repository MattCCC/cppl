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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition condition_value c pos u P :=
  lift2 PImp (Some (pred c pos)) (checked_pinst index_bound u 0 P).

Lemma goal_value : forall c pos u P R, condition_value c pos u P = Some R ->
  R = PImp (pred c pos) (pinst u 0 P).
Proof.
  intros * H. unfold condition_value,lift2 in H.
  destruct (checked_pinst index_bound u 0 P) as [Q|] eqn:Eq;[|discriminate].
  injection H as <-. now rewrite (checked_pinst_refines _ _ _ _ _ Eq).
Qed.

Lemma goal_failure : forall c pos u P,
  condition_value c pos u P = None <-> checked_pinst index_bound u 0 P = None.
Proof.
  intros. unfold condition_value,lift2. destruct (checked_pinst index_bound u 0 P);
    split; congruence.
Qed.

Definition condition_choices E sc env pos x y :=
  scheduled_child E sc env predicate_id (condition_args pos) x /\
  scheduled_child E sc env (recursive_prop ReplaceBody) (specialize_args pos) y.

Theorem condition_pair : forall E sc env M pos obj c u P n x y,
  case_frame env M pos obj c u P -> below n M -> condition_choices E sc env pos x y ->
  ordered_checked E M n (connect_id ImplicationCall) [x;y]
    (condition_value c pos u P) enc_of_prop prop_fits.
Proof.
  intros * (Ptr & Test & Selected & Box & C & U & Fit) B [Left Right].
  apply (connective_pair E M n ImplicationCall x y (Some (pred c pos)) (checked_pinst index_bound u 0 P)).
  - exact B.
  - eapply chosen_operand;[exact Left|]. intros j Le.
    split.
    + exact (condition_unit E sc env M obj c pos j Ptr Test C (below_later _ _ _ B Le)).
    + exact (proj2 (condition_orders E sc env M obj c pos j Ptr Test C (below_later _ _ _ B Le))).
  - eapply chosen_operand;[exact Right|]. intros j Le.
    exact (specialize_orders E sc env M obj pos u P j Ptr Selected Box U Fit (below_later _ _ _ B Le)).
  - cbn [all_spent]. now rewrite (child_spent _ _ _ _ _ _ Left eq_refl),
      (child_spent _ _ _ _ _ _ Right eq_refl).
Qed.

Theorem condition_goal_orders : forall E sc env M pos obj c u P n,
  case_frame env M pos obj c u P -> below n M ->
  ordered_checked E M n (connect_id ImplicationCall) (fact_args E sc env (condition_goal pos))
    (condition_value c pos u P) enc_of_prop prop_fits.
Proof.
  intros * Frame B.
  exact (condition_pair E sc env M pos obj c u P n
    (fact_arg E sc env (ECall (EFunction predicate_id) (condition_args pos)))
    (fact_arg E sc env (ECall (EFunction (recursive_prop ReplaceBody)) (specialize_args pos)))
    Frame B (conj (ChildSource _ _ _ _ _) (ChildSource _ _ _ _ _))).
Qed.

Theorem condition_pair_run : forall E sc env M pos obj c u P n x y m,
  case_frame env M pos obj c u P -> below n M -> condition_choices E sc env pos x y ->
  pair_execution E (connect_id ImplicationCall) [x;y] m ->
  checked_run m M n (condition_value c pos u P) enc_of_prop prop_fits.
Proof.
  intros * Frame B Pair Run.
  pose proof (condition_pair E sc env M pos obj c u P n x y Frame B Pair) as Orders.
  destruct Run as [|order run Plan]; [exact (proj1 Orders)|].
  exact (checked_permutation _ _ _ _ _ _ _ _ _ Orders order run Plan).
Qed.

Lemma condition_unit_goal : forall E sc env M pos obj c u P n,
  case_frame env M pos obj c u P -> below n M ->
  checked_run (recursive_source E sc env (connect_id ImplicationCall) (condition_goal pos))
    M n (condition_value c pos u P) enc_of_prop prop_fits.
Proof.
  intros * (Ptr & Test & Selected & Box & C & U & Fit) B.
  set (x := value_unit E kernel_layout (fact_arg E sc env (ECall (EFunction predicate_id)
    (condition_args pos))) (NativeCxxUnits.ByValue (RClass C_Proposition))).
  set (y := value_unit E kernel_layout (fact_arg E sc env (ECall (EFunction (recursive_prop ReplaceBody))
    (specialize_args pos))) (NativeCxxUnits.ByValue (RClass C_Proposition))).
  refine (proj1 (connective_pair E M n ImplicationCall x y (Some (pred c pos))
    (checked_pinst index_bound u 0 P) B _ _ eq_refl)).
  - apply checked_value_unit; [intros;reflexivity|intros;discriminate|]. intros j Le.
    exact (condition_unit E sc env M obj c pos j Ptr Test C (below_later _ _ _ B Le)).
  - apply checked_value_unit; [intros;reflexivity|intros;discriminate|]. intros j Le.
    exact (proj1 (specialize_orders E sc env M obj pos u P j Ptr Selected Box U Fit (below_later _ _ _ B Le))).
Qed.
