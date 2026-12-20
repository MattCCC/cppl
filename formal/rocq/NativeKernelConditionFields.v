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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition condition_pointer env M obj :=
  exists a, cell_named env "branch" a /\ fetch M a = Some (VPtr (Some obj)).
Definition selected_key (pos : bool) := if pos then F_when_true else F_when_false.
Definition case_frame env M pos obj c u P :=
  condition_pointer env M obj /\ fetch M (member obj F_condition) = Some (enc_of_term c) /\
  fetch M (member obj (selected_key pos)) = Some (enc_of_term u) /\
  fetch M (member obj F_motive) = Some (box (enc_of_prop P)) /\
  term_fits c /\ term_fits u /\ prop_fits P.

Lemma case_field : forall E sc env M obj x key,
  condition_pointer env M obj -> intern kernel_names x = Some key ->
  member_of x (reference_fields kernel_tables) = false ->
  field_read E sc env M (branch_member x) (member obj key).
Proof.
  intros * [a [Name Read]] Field Ref. apply plain_field_read; [reflexivity|].
  exact (named_arrow_cell E sc env M "branch" x key a obj ltac:(discriminate) Field Ref Name Read).
Qed.

Lemma selected_field : forall E sc env M obj pos,
  condition_pointer env M obj ->
  field_read E sc env M (branch_member (selected_name pos)) (member obj (selected_key pos)).
Proof.
  intros * Ptr. apply case_field; [exact Ptr|destruct pos;reflexivity|destruct pos;reflexivity].
Qed.

Lemma case_motive : forall E sc env M obj P, condition_pointer env M obj ->
  fetch M (member obj F_motive) = Some (box (enc_of_prop P)) ->
  exists p, fetch M p = Some (enc_of_prop P) /\ root p = root obj /\
    field_read E sc env M (EUn UDeref (branch_member "motive")) p.
Proof.
  intros * [a [Name Read]] Box.
  pose proof (named_arrow_cell E sc env M "branch" "motive" F_motive a obj ltac:(discriminate)
    eq_refl eq_refl Name Read) as Arg.
  destruct (boxed_place E sc env M _ _ _ Arg Box) as [_ [p [Fetch [Root Get]]]].
  exists p. split;[exact Fetch|]. split;[exact Root|]. split;[reflexivity|]. split;[reflexivity|].
  intros j. exists 2. intros d D. exact (Get d j D).
Qed.

Lemma two_fixed_results : forall A E M n id u v x y (o : option A) enc fit,
  all_spent [u;v] = [] ->
  (forall j, ends (act u) (State M j) (Returned (State M j) x)) ->
  (forall j, ends (act v) (State M j) (Returned (State M j) y)) ->
  (forall j, n <= j -> checked_run (kernel E id [x;y]) M j o enc fit) ->
  ordered_checked E M n id [u;v] o enc fit.
Proof.
  intros * Clean X Y Body. eapply (checked_operands A E M n id [u;v] o enc fit [eq x;eq y]).
  - constructor;[apply fixed_argument;intros;apply X|].
    constructor; [apply fixed_argument;intros;apply Y|constructor].
  - exact Clean.
  - intros j rs Le Values. destruct (checked_values_two _ _ _ Values) as (a & b & -> & <- & <-).
    exact (Body j Le).
Qed.
