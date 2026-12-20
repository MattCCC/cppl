From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


(* Aggregate elements that designate lvalues require actual copies. *)
Definition copied_field E sc env M e v :=
  exists p, field_read E sc env M e p /\ fetch M p = Some v /\ proper v = true /\ copying v = CopyOk.

Lemma obtain_field : forall E M n p v, fetch M p = Some v ->
  proper v = true -> copying v = CopyOk ->
  pure (obtain E (RLoc p)) M n (eq v) only_allocation.
Proof.
  intros * Get Valid Ok. cbn [obtain]. apply wp_chain.
  eapply wp_load; [exact Get|exact Valid|].
  apply wp_copy_once;[exact Ok| |].
  - intros m Le. exact (conj eq_refl (conj Le eq_refl)).
  - intros m e Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.

Definition argument_eval E sc env := eval kernel_names kernel_global kernel_layout E kernel_tables
  (kernel E) sc env.

Lemma copied_argument_list : forall E sc env M es vs,
  Forall2 (copied_field E sc env M) es vs ->
  forall n, pure (argument_list E (argument_eval E sc env) es) M n (eq vs) only_allocation.
Proof.
  intros * Ready. induction Ready as [|e v es vs [p [Field [Get [Valid Ok]]]] Rest IH]; intros n.
  - apply wp_ret. exact (conj eq_refl (conj (le_n _) eq_refl)).
  - cbn [argument_list]. apply wp_chain.
    eapply wp_pure;[exact (field_fixed _ _ _ _ _ _ Field n only_allocation n (Nat.le_refl n))| |].
    + intros j r Le <-. apply wp_chain.
      eapply wp_pure;[exact (obtain_field E M j p v Get Valid Ok)| |].
      * intros m a L <-. apply wp_chain. eapply wp_pure;[exact (IH m)| |].
        -- intros h xs K <-. apply wp_ret. split;[reflexivity|]. split;[cbn;lia|reflexivity].
        -- intros h err K Err. split;[reflexivity|]. split;[cbn;lia|exact Err].
      * intros m err L Err. split;[reflexivity|]. split;[cbn;lia|exact Err].
    + intros j err Le Err. exact (conj eq_refl (conj Le Err)).
Qed.

Theorem copied_list : forall E sc env M es vs,
  Forall2 (copied_field E sc env M) es vs -> forall n,
  argument_contract M n only_allocation (fact_arg E sc env (EList es)) (eq (RVal (VInit vs))).
Proof.
  intros * Fields n j Le. unfold fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_list. apply wp_chain. eapply wp_pure;[exact (copied_argument_list _ _ _ _ _ _ Fields j)| |].
  - intros m xs Bound <-. apply wp_ret. exact (conj eq_refl (conj Bound eq_refl)).
  - intros m err Bound Err. exact (conj eq_refl (conj Bound Err)).
Qed.

Lemma copied_term_field : forall E sc env M obj x key t,
  condition_pointer env M obj -> intern kernel_names x = Some key ->
  member_of x (reference_fields kernel_tables) = false ->
  fetch M (member obj key) = Some (enc_term t) -> fits_term t ->
  copied_field E sc env M (branch_member x) (enc_term t).
Proof.
  intros * Ptr Name Ref Get Fit. exists (member obj key).
  split; [exact (case_field E sc env M obj x key Ptr Name Ref)|]. split;[exact Get|].
  split;[reflexivity|now apply term_copies].
Qed.
