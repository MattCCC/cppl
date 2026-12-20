From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Theorem elimination_node : forall M p w s C L R Q a b c t f P,
  fetch M p = Some (enc_evid (NECond (RawInt w s) C L R Q a b)) ->
  term_of_native C = Some c -> term_of_native L = Some t -> term_of_native R = Some f ->
  prop_of_native Q = Some P -> fits_term C -> fits_term L -> fits_term R -> fits_prop Q ->
  exists cell, lookup (root p) M = Some cell /\
    forall env, condition_pointer env M (node_payload p (generation cell) 7) ->
    decoded_condition (RawInt w s) c t f P env M (node_payload p (generation cell) 7).
Proof.
  intros * Get EC EL ER EQ FC FL FR FQ.
  destruct (condition_payload _ _ _ _ _ _ _ _ _ Get) as [cell [Hit Obj]].
  exists cell. split;[exact Hit|]. intros env Ptr. split;[exact Ptr|].
  exists a,b,C,L,R,Q. auto 11.
Qed.

Theorem motive_node : forall M p w s P,
  fetch M p = Some (enc_of_prop (PAll (TInt w s) P)) -> fits_width w -> prop_fits P ->
  exists cell, lookup (root p) M = Some cell /\
    forall env, points_at env M "quantified" (node_payload p (generation cell) 1) ->
    forall E sc n, below n M ->
    ordered_post E M n motive_id (fact_args E sc env motive_args) (motive_post w s P).
Proof.
  intros * Get W Fit. destruct (quantified_payload _ _ _ _ _ Get) as [cell [Hit Obj]].
  exists cell. split;[exact Hit|]. intros env Ptr E sc n B.
  exact (motive_orders E sc env M w s P n (motive_from_object _ _ _ _ _ _ Ptr Obj W Fit) B).
Qed.

Theorem elimination_node_orders : forall M p w s C L R Q a b c t f P,
  fetch M p = Some (enc_evid (NECond (RawInt w s) C L R Q a b)) ->
  term_of_native C = Some c -> term_of_native L = Some t -> term_of_native R = Some f ->
  prop_of_native Q = Some P -> fits_term C -> fits_term L -> fits_term R -> fits_prop Q ->
  fits_type (RawInt w s) ->
  exists cell, lookup (root p) M = Some cell /\
    forall env, condition_pointer env M (node_payload p (generation cell) 7) ->
    assoc "PrimOp::Select" env = None -> forall E sc n, select_scope sc = true -> below n M ->
    ordered_post E M n select_id (fact_args E sc env select_args) (yields (result_select w s C L R)) /\
    forall pos, ordered_checked E M n (connect_id ImplicationCall) (fact_args E sc env (condition_goal pos))
      (condition_value c pos (chosen_term pos t f) P) enc_of_prop prop_fits.
Proof.
  intros * Get EC EL ER EQ FC FL FR FQ Ty.
  destruct (elimination_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get EC EL ER EQ FC FL FR FQ) as [cell [Hit All]].
  exists cell. split;[exact Hit|]. intros env Ptr Plain E sc n Scope B.
  pose proof (decoded_goals E sc w s c t f P env M _ n (All env Ptr) Plain Ty Scope B) as Orders.
  rewrite (encoded_term _ _ EC),(encoded_term _ _ EL),(encoded_term _ _ ER) in Orders. exact Orders.
Qed.
