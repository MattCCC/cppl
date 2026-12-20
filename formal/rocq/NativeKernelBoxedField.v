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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma named_arrow_cell : forall E sc env M x field key a p,
  x <> "std::is_same_v" -> intern kernel_names field = Some key ->
  member_of field (reference_fields kernel_tables) = false ->
  cell_named env x a -> fetch M a = Some (VPtr (Some p)) ->
  named_argument E sc env M (EArrow (EId x []) field) (RLoc (member p key)).
Proof.
  intros * Ne F Ref Name Ptr.
  destruct (named_cell E sc env M x a Ne Name) as [_ Eval].
  split; [reflexivity|]. intros d n.
  unfold fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_arrow.
  unfold chain at 1. rewrite Eval,F,Ref.
  cbv beta iota zeta delta [arrow read load memory chain pointee NativeCxxMachine.ret].
  rewrite Ptr. cbv beta iota zeta. now rewrite Ptr.
Qed.

Lemma boxed_place : forall E sc env M e p v,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (box v) ->
  let u := fact_arg E sc env (EUn UDeref e) in
  maintains (live_heap M) u /\
  exists q, fetch M q = Some v /\ root q = root p /\
    forall d n, 2 <= d -> act u d (State M n) = Some (Returned (State M n) (RLoc q)).
Proof.
  intros * [_ Field] Box u.
  destruct (live_box_location E M _ _ Box) as [q [Val [Root Read]]].
  assert (Equation : forall d n, act u d (State M n) =
    dereference (kernel E) (stars kernel_tables) (RLoc p) d (State M n)).
  { intros d n. unfold u,fact_arg,argument_role. cbn [operand_of act].
    rewrite eval_unary. unfold chain at 1.
    unfold fact_arg,argument_role in Field. cbn [operand_of act] in Field. now rewrite Field. }
  split.
  - intros d [N j] t a [Eq Bound] Step. cbn in Eq. subst N. rewrite Equation in Step.
    assert (Stable : forall p, observes (kernel E (box_member "Box::operator*") [RLoc p])).
    { intros loc h s t' r Run. exact (proj1 (box_reads E h) loc h s t' r Run). }
    rewrite (dereference_location (kernel E) Stable _ d _ _ _ Step). now split.
  - exists q. split;[exact Val|]. split;[exact Root|].
    intros d n D. rewrite Equation. exact (Read d n D).
Qed.

Lemma stable_boxed_place : forall E sc env M e p v,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (box v) ->
  stable_read (live_heap M) (fact_arg E sc env (EUn UDeref e)).
Proof.
  intros * A Get. destruct (boxed_place E sc env M e p v A Get) as [H [q [_ [_ Read]]]].
  split; [exact H|]. exists 2. intros d D. exists (RLoc q).
  intros j [N n] [Eq _]. cbn in Eq. subst N. exact (Read d n D).
Qed.
