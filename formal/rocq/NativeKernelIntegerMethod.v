From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Lemma int_method_step : forall E sc env M e p T,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (enc_type T) ->
  forall d n, act (fact_arg E sc env (int_type_method e)) d (State M n) =
    kernel E (header "Type::integer_type" 0) [RLoc p] d (State M n).
Proof.
  intros * [_ Read] Get d n. unfold int_type_method,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_member_function. unfold chain at 1.
  rewrite Read. cbn [filter modes_for argument_units roles_in operands interfere concerned in_turn].
  unfold call_member. cbv beta iota zeta delta [peek chain memory].
  rewrite Get. reflexivity.
Qed.

Lemma int_method_read : forall E sc env M e p w s n,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (enc_type (RawInt w s)) ->
  below n M -> argument_contract M n only_allocation (fact_arg E sc env (int_type_method e))
    (refers M (enc_int w s)).
Proof.
  intros * Read Get B j Le. pose proof (integer_type_spec E p w s M M j Get
    (extends_refl _) (below_later _ _ _ B Le)) as Good.
  destruct Good as [o [[d End] Post]]. exists o. split;[|exact Post].
  exists d. intros h D. rewrite (int_method_step E sc env M e p _ Read Get). now apply End.
Qed.

Definition ordered_post E M n i us P :=
  pure (operands E false us (kernel E i)) M n P only_allocation /\
  all_orders us (kernel E i) (returns M n P) (returns M n only_allocation) (State M n).

Lemma orders_post : forall E M n i us P Ps,
  contracts M n only_allocation us Ps -> all_spent us = [] ->
  (forall j rs, n <= j -> NativeCxxPermutations.results Ps rs ->
    pure (kernel E i rs) M j P only_allocation) ->
  ordered_post E M n i us P.
Proof.
  intros * Args Clean Body.
  eapply argument_orders;[exact Args|exact Clean| |].
  - intros j rs Le Values. eapply wp_pure;[exact (Body j rs Le Values)| |].
    + intros m r L Got. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) Got)).
    + intros m e L Err. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) Err)).
  - intros j e Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.

Lemma permuted_post : forall E M n i us P, ordered_post E M n i us P ->
  forall order run, arranged rv us order run -> pure (run (kernel E i)) M n P only_allocation.
Proof.
  intros * [_ All] order run Plan.
  exact (proj2 (All order (arrangement_permutation rv _ _ _ Plan)) run Plan).
Qed.
