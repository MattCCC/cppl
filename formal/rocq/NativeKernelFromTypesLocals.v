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
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesSpan.
From CppL Require Import NativeTypeAdmission.
From CppL Require Import NativeKernelFromTypesInputs.
From CppL Require Import NativeKernelFromTypesOrders NativeKernelScheduledTruth.
From CppL Require Import NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelIntegerFactoryFrame NativeKernelPredicateRuns NativeKernelFromTypesVerified NativeKernelExistentialPartition.
From CppL Require Import NativeCxxParameterCell.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition convert_storage M base before after F w s :=
  fetch M base = Some (VVec (RClass C_Type)
    (window before [enc_ty (TFloat F);enc_ty (TInt w s)] after)).
Definition format_projection M p base (before : list value) F :=
  exists first, root first = root base /\
    fetch M first = Some (enc_ty (TFloat F)) /\
    (forall d j, part base (PIdx (List.length before + 0)) d (State M j) =
       Some (Returned (State M j) first)) /\
    forall d j, part (member first F_node) (PAlt 3) d (State M j) =
       Some (Returned (State M j) p).

Lemma convert_format_place : forall M base before after F w s,
  convert_storage M base before after F w s ->
  exists p, root p = root base /\ fetch M p = Some (floating_object F) /\
    format_projection M p base before F.
Proof.
  intros * Get.
  pose proof (window_nth before [enc_ty (TFloat F);enc_ty (TInt w s)] after 0
    (enc_ty (TFloat F)) eq_refl) as At.
  destruct (part_place M base (PIdx (List.length before + 0)) _ (enc_ty (TFloat F)) Get At)
    as (first & Cell & Root & Part).
  pose proof (fetch_member M first F_node _ (VAlt 3 (floating_object F)) Cell eq_refl) as Node.
  destruct (part_place M (member first F_node) (PAlt 3) _ (floating_object F) Node eq_refl)
    as (p & Value & Obj & Alt).
  exists p. split;[exact (eq_trans Obj Root)|]. split;[exact Value|].
  exists first. exact (conj Root (conj Cell (conj Part Alt))).
Qed.

Definition convert_env r t z : environment :=
  [("floating",BObj RPtr z);("types",BObj RSpan t);("row",BObj (RInt (KU 32)) r)].
Definition convert_locals n := convert_env (at_cell n) (at_cell (S n)) (at_cell (S (S n))).
Definition convert_cells M n k base (before : list value) p :=
  extended (extended (extended (State M n) (V_index k)) (VSpan base (List.length before) 2))
    (VPtr (Some p)).

Lemma convert_extend : forall M n k base before p, below n M ->
  let N := memory (convert_cells M n k base before p) in
  extends M N /\ below (S (S (S n))) N.
Proof.
  intros * B N. pose proof (below_extended (State M n) (V_index k) B) as A.
  pose proof (below_extended _ (VSpan base (List.length before) 2) A) as T.
  split;[|exact (below_extended _ (VPtr (Some p)) T)].
  eapply extends_trans;[exact (parameter_extends _ _ (V_index k) B)|].
  eapply extends_trans;[exact (parameter_extends _ _ (VSpan base (List.length before) 2) A)|].
  exact (parameter_extends _ _ (VPtr (Some p)) T).
Qed.

Theorem convert_local_inputs : forall M n k base before after p F w s,
  below n M -> convert_storage M base before after F w s ->
  fetch M p = Some (floating_object F) -> fits_index k -> fits_width w ->
  convert_input (convert_locals n) (memory (convert_cells M n k base before p))
    (at_cell n) (at_cell (S (S n))) p (at_cell (S n)) k F w s.
Proof.
  intros * B Get Obj K W.
  pose proof (below_extended (State M n) (V_index k) B) as A.
  pose proof (below_extended _ (VSpan base (List.length before) 2) A) as T.
  pose proof (parameter_extends _ _ (VPtr (Some p)) T) as Last.
  pose proof (proj1 (convert_extend M n k base before p B)) as Ext.
  split;[exists (RInt (KU 32));now left|]. split.
  - eapply fetch_extends;[|exact Last].
    eapply fetch_extends;[|exact (parameter_extends _ _ (VSpan base (List.length before) 2) A)].
    apply fetch_here.
  - split;[exists RPtr;now left|]. split;[apply fetch_here|].
    split;[exact (fetch_extends _ _ _ _ Obj Ext)|]. split;[exists RSpan;now left|].
    split;[|now split]. exists base,before,after. split.
    + eapply fetch_extends;[|exact Last]. apply fetch_here.
    + exact (fetch_extends _ _ _ _ Get Ext).
Qed.
