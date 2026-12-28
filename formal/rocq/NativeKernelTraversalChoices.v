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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive scheduled_child E sc env id es : operand -> Prop :=
| ChildSource : scheduled_child E sc env id es (fact_arg E sc env (ECall (EFunction id) es))
| ChildOrdered : forall order run, arranged rv (fact_args E sc env es) order run ->
    scheduled_child E sc env id es (Operand Action (run (kernel E id)) []).

Lemma child_exists : forall E sc env id es order, Permutation order (fact_args E sc env es) ->
  exists run, arranged rv (fact_args E sc env es) order run /\
    scheduled_child E sc env id es (Operand Action (run (kernel E id)) []).
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [run Plan].
  exists run. split;[exact Plan|now apply (ChildOrdered E sc env id es order)].
Qed.

Lemma child_spent : forall E sc env id es u, scheduled_child E sc env id es u ->
  moved_names (ECall (EFunction id) es) = [] -> spent u = [].
Proof.
  intros * H Moves. destruct H;[|reflexivity].
  unfold fact_arg,argument_role. cbn [operand_of spent]. now rewrite Moves.
Qed.

Lemma chosen_operand : forall A E sc env M n id es u (o : option A) enc fit,
  scheduled_child E sc env id es u ->
  (forall j, n <= j ->
    checked_run (recursive_source E sc env id es) M j o enc fit /\
    all_orders (fact_args E sc env es) (kernel E id)
      (returns M j (computes o enc fit)) (returns M j (overflows o)) (State M j)) ->
  checked_operand M n u o enc fit.
Proof.
  intros * Child Orders j Le. destruct Child as [|order run Plan].
  - exact (proj1 (Orders j Le)).
  - exact (proj2 (proj2 (Orders j Le) order (arrangement_permutation _ _ _ _ Plan)) run Plan).
Qed.

Definition branch_child E sc env k c rhs :=
  scheduled_child E sc env (recursive_prop k) (unchanged_args k (branch_expr c rhs)).
Definition term_child E sc env k name :=
  scheduled_child E sc env (recursive_term k) (unchanged_args k (eq_field name)).

Lemma branch_unspent : forall E sc env k c rhs u,
  branch_child E sc env k c rhs u -> spent u = [].
Proof. intros * Child. exact (child_spent _ _ _ _ _ _ Child eq_refl). Qed.

Lemma term_unspent : forall E sc env k name u,
  term_child E sc env k name u -> spent u = [].
Proof. intros * Child. exact (child_spent _ _ _ _ _ _ Child eq_refl). Qed.
