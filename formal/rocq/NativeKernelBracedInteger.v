From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition type_expr e := EBraced (TyName "Type" []) [e].
Definition type_resolves sc := resolved kernel_names sc (TyName "Type" []) = Some (RClass C_Type).

Lemma obtain_integer : forall E M n r w s, gives M r (enc_int w s) ->
  forall d, obtain E r d (State M n) = Some (Returned (State M n) (enc_int w s)).
Proof.
  intros E M n [v|p|p] w s Get d.
  - cbn [gives] in Get. now subst v.
  - cbn [gives] in Get. cbv beta iota zeta delta [obtain load memory chain].
    rewrite Get. reflexivity.
  - contradiction.
Qed.

Lemma braced_integer_step : forall E M n r w s d, gives M r (enc_int w s) ->
  constructed kernel_layout E kernel_tables (RClass C_Type) true [r] d (State M n) =
    Some (Returned (State M n) (enc_type (RawInt w s))).
Proof.
  intros * Get. unfold constructed.
  assert (Agg : aggregate kernel_tables (RClass C_Type) 1 = true) by reflexivity.
  cbn [length]. rewrite Agg. cbn [construct]. unfold chain at 1.
  rewrite (obtain_integer E M n r w s Get d). reflexivity.
Qed.

Theorem braced_integer_read : forall E sc env M e r w s,
  type_resolves sc -> named_argument E sc env M e r -> gives M r (enc_int w s) ->
  named_argument E sc env M (type_expr e) (RVal (enc_type (RawInt w s))).
Proof.
  intros * Resolve [Keep Read] Get. split;[reflexivity|]. intros d n.
  unfold type_resolves in Resolve. unfold type_expr,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_braced,Resolve. cbn [roles_in]. rewrite Keep.
  assert (No : interfere [fact_arg E sc env e] = false).
  { unfold interfere,concerned. destruct (kind (fact_arg E sc env e));reflexivity. }
  unfold fact_arg,argument_role in No. unfold operands. rewrite No.
  cbn [in_turn operand_of act]. unfold chain at 1. rewrite Read.
  cbv beta iota zeta. unfold chain at 1. rewrite (braced_integer_step E M n r w s d Get).
  reflexivity.
Qed.
