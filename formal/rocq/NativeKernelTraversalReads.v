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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition field_read E sc env M e a :=
  drops_self env e = false /\ moved_names e = [] /\
  forall j, ends (act (fact_arg E sc env e)) (State M j) (Returned (State M j) (RLoc a)).

Lemma plain_field_read : forall E sc env M e a, moved_names e = [] ->
  named_argument E sc env M e (RLoc a) -> field_read E sc env M e a.
Proof.
  intros * NoMove [Keep Read]. split;[exact Keep|]. split;[exact NoMove|].
  intros j. exists 0. intros. apply Read.
Qed.

Definition branch_symbol c (rhs : bool) := match c with
  | ImplicationCall => if rhs then F_conclusion else F_premise
  | _ => if rhs then F_right else F_left end.

Lemma branch_key : forall c rhs,
  intern kernel_names (branch_name c rhs) = Some (branch_symbol c rhs) /\
  member_of (branch_name c rhs) (reference_fields kernel_tables) = false.
Proof. intros [] []; split; reflexivity. Qed.

Lemma branch_field_read : forall E sc env M c rhs a obj P,
  cell_named env (connect_name c) a -> fetch M a = Some (VPtr (Some obj)) ->
  fetch M (member obj (branch_symbol c rhs)) = Some (box (enc_of_prop P)) ->
  exists p, fetch M p = Some (enc_of_prop P) /\ root p = root obj /\
    field_read E sc env M (branch_expr c rhs) p.
Proof.
  intros * Cell Ptr Box.
  destruct (branch_key c rhs) as [Field Ref].
  pose proof (named_arrow_cell E sc env M (connect_name c) (branch_name c rhs) _ a obj
    ltac:(destruct c;discriminate) Field Ref Cell Ptr) as Name.
  destruct (boxed_place E sc env M _ _ _ Name Box) as [_ [p [Fetch [Root Read]]]].
  exists p. split;[exact Fetch|]. split;[exact Root|]. split;[reflexivity|]. split;[reflexivity|].
  intros j. exists 2. intros d D. exact (Read d j D).
Qed.

Lemma equality_field_read : forall E sc env M p x key, cell_named env "equality" p ->
  intern kernel_names x = Some key -> member_of x (reference_fields kernel_tables) = false ->
  field_read E sc env M (eq_field x) (member p key).
Proof.
  intros * Name Field Ref. apply plain_field_read; [reflexivity|].
  destruct (named_cell E sc env M "equality" p ltac:(discriminate) Name) as [_ Read].
  split;[reflexivity|]. intros d j. unfold eq_field,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_member. unfold chain at 1.
  now rewrite Read,Field,Ref.
Qed.

Lemma field_fixed : forall E sc env M e p, field_read E sc env M e p ->
  forall n X, argument_contract M n X (fact_arg E sc env e) (eq (RLoc p)).
Proof.
  intros * [_ [_ Read]] n X. apply fixed_argument. intros j Le. exact (Read j).
Qed.
