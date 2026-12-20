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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive walk_result M b i P : traversal_mode -> prop -> Prop :=
| ShiftedResult : forall h, fetch M b = Some (V_index h) -> fits_index h -> h <> 0 ->
    walk_result M b i P LiftBody (pshift h i P)
| InstantiatedResult : forall u, fetch M b = Some (enc_of_term u) -> term_fits u ->
    walk_result M b i P ReplaceBody (pinst u i P).

Lemma checked_walk_result : forall M b i P k f R,
  entered_body M b k f -> f i P = Some R -> walk_result M b i P k R.
Proof.
  intros * Entry Value. destruct Entry as [h Read Fit NZ|u Read Fit].
  - rewrite (checked_pshift_refines _ _ _ _ _ Value). now constructor.
  - rewrite (checked_pinst_refines _ _ _ _ _ Value). now constructor.
Qed.

Theorem returned_pair : forall E sc env M k b z i g j P us n m s r,
  walk_scope env M k b z i g -> selected_pair E sc env M k j P us -> below n M ->
  pair_execution E j us m -> ends m (State M n) (Returned s r) ->
    memory s = M /\ n <= next s /\
    exists R, r = RVal (enc_of_prop R) /\ prop_fits R /\ walk_result M b i P k R.
Proof.
  intros * Scope Pair B Run End.
  pose proof (pair_executes E sc env M k b z i g j P us n m Scope Pair B Run) as X.
  destruct (checked_returned _ _ _ _ _ _ _ X s r End) as (Heap & Le & R & Eq & Value & Fit).
  pose proof Scope as [_ [Input _]]. destruct (walk_matches M b k g Input) as [f [Entry Same]].
  split;[exact Heap|]. split;[exact Le|]. exists R. split;[exact Value|]. split; [exact Fit|].
  exact (checked_walk_result M b i P k f R Entry (eq_trans (Same i P) Eq)).
Qed.

Theorem returned_quantified : forall E sc env M k q p b i P f t T n m s r,
  quantified_route E sc env M k q p b i P f t T n m ->
  ends m (State M n) (Returned s r) ->
    memory s = M /\ n <= next s /\
    exists R, r = RVal (enc_of_prop R) /\ prop_fits R /\ walk_result M b i (quantified_prop q T P) k R.
Proof.
  intros * Route End. pose proof (route_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Route) as X.
  destruct (checked_returned _ _ _ _ _ _ _ X s r End) as (Heap & Le & R & Eq & Value & Fit).
  destruct Route as [_ [Entry _]].
  split;[exact Heap|]. split;[exact Le|]. exists R. split;[exact Value|]. split; [exact Fit|].
  exact (checked_walk_result M b i _ k f R Entry Eq).
Qed.
