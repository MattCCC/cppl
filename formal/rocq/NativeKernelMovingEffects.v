From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
From CppL Require Import NativeKernelFloatingReplay.
From CppL Require Import NativeKernelMovingFrames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma term_object : forall x, exists fs, enc_of_term x = VObj C_Term fs.
Proof. intros [];eexists;reflexivity. Qed.

Theorem pull_term : forall a M N x,
  fetch M a = Some (enc_of_term x) -> assign false M a VMoved = Some N ->
  pull a M N (enc_of_term x).
Proof.
  intros * Get Write E j d.
  destruct (term_object x) as [fs Eq]. rewrite Eq in *.
  cbv beta iota zeta delta [obtain load chain memory next store NativeCxxMachine.ret].
  rewrite Get. cbn [is_scalar].
  change (moved_from (VObj C_Term fs)) with VMoved.
  now rewrite Write.
Qed.

Lemma pull_at_head : forall a M x,
  pull (at_cell a) ((a,Cell 0 (enc_of_term x))::M) ((a,Cell 0 VMoved)::M) (enc_of_term x).
Proof.
  intros a M x. apply pull_term.
  - unfold at_cell. rewrite fetch_here. reflexivity.
  - exact (assign_cell_here a 0 (enc_of_term x) VMoved M).
Qed.

Lemma pull_under_head : forall a M x b c, a <> b ->
  pull (at_cell a) ((b,c)::(a,Cell 0 (enc_of_term x))::M)
    ((b,c)::(a,Cell 0 VMoved)::M) (enc_of_term x).
Proof.
  intros * Apart. apply pull_term.
  - rewrite fetch_there by exact Apart. unfold at_cell. rewrite fetch_here. reflexivity.
  - exact (assign_there false b c _ _ (at_cell a) VMoved Apart (assign_cell_here a 0 (enc_of_term x) VMoved M)).
Qed.

(* The first term lies under the second term and under the type. *)
Lemma pull_under_two : forall a M x b c b' c', a <> b -> a <> b' ->
  pull (at_cell a) ((b',c')::(b,c)::(a,Cell 0 (enc_of_term x))::M)
    ((b',c')::(b,c)::(a,Cell 0 VMoved)::M) (enc_of_term x).
Proof.
  intros * Apart Apart'. apply pull_term.
  - rewrite fetch_there by exact Apart'. rewrite fetch_there by exact Apart.
    unfold at_cell. rewrite fetch_here. reflexivity.
  - exact (assign_there false b' c' _ _ (at_cell a) VMoved Apart'
      (assign_there false b c _ _ (at_cell a) VMoved Apart
        (assign_cell_here a 0 (enc_of_term x) VMoved M))).
Qed.

Theorem helper_pulls : forall M two n o F x y,
  pulls (helper_live M two n o F x y) (helper_places two n)
    (helper_spent M two n o F) (helper_values two x y).
Proof.
  intros M [] n o F x y;cbn [helper_live helper_spent helper_values helper_heap helper_places app].
  - econstructor;[apply pull_under_head;lia|].
    econstructor;[apply pull_at_head|constructor].
  - econstructor;[apply pull_at_head|constructor].
Qed.

(* The same with the object of `type` above the parameters: taking the terms
   leaves it as it is. *)
Theorem typed_pulls : forall M two n o F x y t,
  pulls (typed_heap (helper_live M two n o F x y) two n t) (helper_places two n)
    (typed_heap (helper_spent M two n o F) two n t) (helper_values two x y).
Proof.
  intros M [] n o F x y t;unfold typed_heap,type_cell,helper_live,helper_spent;
    cbn [helper_values helper_heap helper_places helper_next app].
  - econstructor;[apply pull_under_two;lia|].
    econstructor;[apply pull_under_head;lia|constructor].
  - econstructor;[apply pull_under_head;lia|constructor].
Qed.

Theorem helper_transfer : forall E sc M two n o F x y j d,
  act (fact_arg E sc (typed_locals two n) (term_list two)) d (State (typed_live M two n o F x y) j) =
    Some (Returned (State (typed_taken M two n o F) j) (RVal (VInit (helper_values two x y)))).
Proof.
  intros E sc M two n o F x y j d.
  exact (list_move_replay E sc _ _ _ (moving_operands E sc _ two _ (helper_move_names two n))
    _ _ _ (typed_pulls M two n o F x y (enc_ty (TFloat F))) j d).
Qed.

(* Every order of the three operands reaches the call with the operator named,
   the type named and still whole, and the terms taken. *)
Theorem helper_arranged : forall A E sc M two n o F x y,
  let env := typed_locals two n in
  let j := typed_next two n in
  forall order run, arranged A (fact_args E sc env (floating_arguments two)) order run ->
  forall k result, ends (run k) (State (typed_live M two n o F x y) j) result <->
    ends (k (floating_values (at_cell n) (at_cell (type_cell two n)) (helper_values two x y)))
      (State (typed_taken M two n o F) j) result.
Proof.
  intros A E sc M two n o F x y env j order run Plan k result.
  exact (floating_replay A E sc env _ j two _ _ _ _ _
    (helper_input two n) (typed_pulls M two n o F x y (enc_ty (TFloat F))) order run Plan k result).
Qed.
