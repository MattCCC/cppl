From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Lemma select_from_object : forall env M obj w s c t f P a b,
  assoc "PrimOp::Select" env = None -> condition_pointer env M obj ->
  fetch M obj = Some (condition_object (RawInt w s) c t f P a b) ->
  fits_type (RawInt w s) -> fits_term c -> fits_term t -> fits_term f ->
  select_frame env M w s c t f.
Proof.
  intros * Plain Ptr Get Ty C T F. split;[exact Plain|]. exists obj. split;[exact Ptr|].
  do 4 (split;[eapply fetch_member; [exact Get|reflexivity]|]). auto.
Qed.

Definition chosen_term (pos : bool) (t f : term) := if pos then t else f.

Lemma case_from_object : forall env M obj T c t f P a b pos,
  condition_pointer env M obj ->
  fetch M obj = Some (condition_object T (native_of_term c) (native_of_term t)
    (native_of_term f) (native_of_prop P) a b) ->
  term_fits c -> term_fits t -> term_fits f -> prop_fits P ->
  case_frame env M pos obj c (chosen_term pos t f) P.
Proof.
  intros * Ptr Get C L R Fit. split;[exact Ptr|].
  split;[eapply fetch_member; [exact Get|reflexivity]|].
  split;[eapply fetch_member; [exact Get|destruct pos;reflexivity]|].
  split;[eapply fetch_member; [exact Get|reflexivity]|].
  split;[exact C|]. split;[destruct pos;assumption|exact Fit].
Qed.

Definition decoded_condition T c t f P env M obj :=
  condition_pointer env M obj /\ exists a b C L R Q,
    fetch M obj = Some (condition_object T C L R Q a b) /\
    term_of_native C = Some c /\ term_of_native L = Some t /\ term_of_native R = Some f /\
    prop_of_native Q = Some P /\ fits_term C /\ fits_term L /\ fits_term R /\ fits_prop Q.

Lemma decoded_branch : forall T c t f P env M obj, decoded_condition T c t f P env M obj ->
  forall pos, case_frame env M pos obj c (chosen_term pos t f) P.
Proof.
  intros * (Ptr & a & b & C & L & R & Q & Get & EC & EL & ER & EQ & FC & FL & FR & FQ) pos.
  rewrite <- (encoded_term _ _ EC), <- (encoded_term _ _ EL), <- (encoded_term _ _ ER),
    <- (encoded_prop _ _ EQ) in Get.
  eapply case_from_object;[exact Ptr|exact Get| | | |].
  - apply term_fits_iff. now rewrite (encoded_term _ _ EC).
  - apply term_fits_iff. now rewrite (encoded_term _ _ EL).
  - apply term_fits_iff. now rewrite (encoded_term _ _ ER).
  - apply prop_fits_iff. now rewrite (encoded_prop _ _ EQ).
Qed.

Lemma decoded_select : forall w s c t f P env M obj, decoded_condition (RawInt w s) c t f P env M obj ->
  assoc "PrimOp::Select" env = None -> fits_type (RawInt w s) ->
  select_frame env M w s (native_of_term c) (native_of_term t) (native_of_term f).
Proof.
  intros * (Ptr & a & b & C & L & R & Q & Get & EC & EL & ER & EQ & FC & FL & FR & FQ) Name Ty.
  rewrite (encoded_term _ _ EC),(encoded_term _ _ EL),(encoded_term _ _ ER).
  exact (select_from_object env M obj w s C L R Q a b Name Ptr Get Ty FC FL FR).
Qed.

Theorem decoded_goals : forall E sc w s c t f P env M obj n,
  decoded_condition (RawInt w s) c t f P env M obj ->
  assoc "PrimOp::Select" env = None -> fits_type (RawInt w s) -> select_scope sc = true -> below n M ->
  ordered_post E M n select_id (fact_args E sc env select_args)
    (yields (result_select w s (native_of_term c) (native_of_term t) (native_of_term f))) /\
  forall pos, ordered_checked E M n (connect_id ImplicationCall) (fact_args E sc env (condition_goal pos))
    (condition_value c pos (chosen_term pos t f) P) enc_of_prop prop_fits.
Proof.
  intros * D Name Ty Scope B. split.
  - exact (select_orders E sc env M _ _ _ _ _ n (decoded_select _ _ _ _ _ _ _ _ _ D Name Ty) Scope B).
  - intros pos. exact (condition_goal_orders E sc env M pos obj c _ P n
      (decoded_branch _ _ _ _ _ _ _ _ D pos) B).
Qed.
