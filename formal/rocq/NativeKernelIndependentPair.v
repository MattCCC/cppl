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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive selected_pair E sc env M k : positive -> prop -> list operand -> Prop :=
| SelectedConnective : forall c obj P Q u v,
    connective_frame env M c obj P Q ->
    branch_child E sc env k c false u -> branch_child E sc env k c true v ->
    selected_pair E sc env M k (connect_id c) (connect_prop c P Q) [u;v]
| SelectedEquality : forall p T x y u v,
    equality_frame env M p T x y ->
    term_child E sc env k "lhs" u -> term_child E sc env k "rhs" v ->
    selected_pair E sc env M k equal_id (PEq T x y) (equality_arguments E sc env u v).

Lemma original_pair : forall E sc env M k j es P,
  pair_frame env M k j es P -> selected_pair E sc env M k j P (fact_args E sc env es).
Proof.
  intros * Frame. destruct Frame as [k c obj P Q H|k p T x y H].
  - exact (SelectedConnective E sc env M k c obj P Q _ _ H (ChildSource _ _ _ _ _) (ChildSource _ _ _ _ _)).
  - exact (SelectedEquality E sc env M k p T x y _ _ H (ChildSource _ _ _ _ _) (ChildSource _ _ _ _ _)).
Qed.

Theorem selected_pair_orders : forall E sc env M k b z i g j P us n,
  walk_scope env M k b z i g -> selected_pair E sc env M k j P us -> below n M ->
  ordered_checked E M n j us (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * Scope Pair B. destruct Pair as [c obj P Q u v H L R|p T x y u v H L R].
  - exact (connective_choices E sc env M k b z i g c obj P Q n u v Scope H B L R).
  - exact (equality_choices E sc env M k b z i g p T x y n u v Scope H B L R).
Qed.

Inductive pair_execution E j (us : list operand) : exec rv -> Prop :=
| PairSource : pair_execution E j us (operands E false us (kernel E j))
| PairOrder : forall order run, arranged rv us order run -> pair_execution E j us (run (kernel E j)).

Lemma pair_executes : forall E sc env M k b z i g j P us n m,
  walk_scope env M k b z i g -> selected_pair E sc env M k j P us -> below n M ->
  pair_execution E j us m ->
  checked_run m M n (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * Scope Pair B Run. pose proof (selected_pair_orders _ _ _ _ _ _ _ _ _ _ _ _ _ Scope Pair B) as Orders.
  destruct Run as [|order run Plan]; [exact (proj1 Orders)|].
  exact (checked_permutation _ _ _ _ _ _ _ _ _ Orders order run Plan).
Qed.

Theorem pair_agreement : forall E D sc env M k b z i g j P us vs n h m r,
  walk_scope env M k b z i g -> selected_pair E sc env M k j P us ->
  selected_pair D sc env M k j P vs -> below n M -> below h M ->
  pair_execution E j us m -> pair_execution D j vs r ->
  forall s a, ends m (State M n) (Returned s a) ->
    (forall t v, ends r (State M h) (Returned t v) -> memory s = memory t /\ a = v) /\
    (forall t e, ends r (State M h) (Raised t e) -> only_allocation e) /\
    ~ ends r (State M h) Undefined /\ ~ ends r (State M h) Terminated.
Proof.
  intros * Scope L R B C X Y s a End.
  pose proof (pair_executes E sc env M k b z i g j P us n m Scope L B X) as First.
  pose proof (pair_executes D sc env M k b z i g j P vs h r Scope R C Y) as Second.
  split.
  - intros t v Done. exact (common_checked_return _ _ _ _ _ _ _ _ _ First Second s a t v End Done).
  - split;[|exact (checked_defined _ _ _ _ _ _ _ Second)].
    intros t e Err. exact (cannot_mix_overflow _ _ _ _ _ _ _ _ _ First Second s a t e End Err).
Qed.
