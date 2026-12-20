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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma traversal_roles : forall E sc env M k e p b c i,
  field_read E sc env M e p -> cell_named env (param_name k) b -> binder_cell env M k c i ->
  fact_args E sc env (unchanged_args k e) =
    [fact_arg E sc env e;fact_arg E sc env (EId (param_name k) []);
     fact_arg E sc env (EId (under_name k) [])].
Proof.
  intros * [One _] B C.
  destruct (quant_parameter E sc env M k b B) as [Two _].
  destruct (increment_parameter E sc env M k c i C) as [Three _].
  unfold fact_args,call_roles,unchanged_args. cbn [roles_in]. rewrite One,Two,Three. reflexivity.
Qed.

Lemma traversal_clean : forall E sc env M k e p b c i,
  field_read E sc env M e p -> cell_named env (param_name k) b -> binder_cell env M k c i ->
  all_spent (fact_args E sc env (unchanged_args k e)) = [].
Proof.
  intros * H B C. rewrite (traversal_roles E sc env M k e p b c i H B C).
  destruct H as [_ [Clean _]]. unfold fact_arg,argument_role.
  cbn [all_spent spent operand_of]. now rewrite Clean.
Qed.

Theorem unchanged_order : forall A E sc env M k e p b c i id n (o : option A) enc fit,
  field_read E sc env M e p -> cell_named env (param_name k) b -> binder_cell env M k c i ->
  (forall j, n <= j -> checked_run (kernel E id [RLoc p;RLoc b;RLoc c]) M j o enc fit) ->
  ordered_checked E M n id (fact_args E sc env (unchanged_args k e)) o enc fit.
Proof.
  intros * First B C Body.
  eapply (checked_operands A E M n id _ o enc fit [eq (RLoc p);eq (RLoc b);eq (RLoc c)]).
  - rewrite (traversal_roles E sc env M k e p b c i First B C).
    constructor; [exact (field_fixed _ _ _ _ _ _ First n _)|].
    constructor; [|constructor;[|constructor]].
    + apply (field_fixed E sc env M). apply plain_field_read; [reflexivity|].
      exact (quant_parameter E sc env M k b B).
    + apply (field_fixed E sc env M). apply plain_field_read; [reflexivity|].
      exact (increment_parameter E sc env M k c i C).
  - exact (traversal_clean E sc env M k e p b c i First B C).
  - intros j rs Le Values.
    destruct (checked_values_three _ _ _ _ Values) as (x & y & z & -> & <- & <- & <-).
    exact (Body j Le).
Qed.
