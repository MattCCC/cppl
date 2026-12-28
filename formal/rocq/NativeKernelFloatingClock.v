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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma floating_clock : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel refuse (type_header "Type::floating" 0) [a])
    (fun s r => s = State M (1+n) /\ yields (enc_ty (TFloat F)) r)
    (fun _ _ => False) (State M n).
Proof.
  intros refuse a F M n B A. enter. fact_run.
  all: split;[reflexivity|unfold yields;reflexivity].
Qed.

Theorem floating_type_time : forall E sc env M n p F, below n M -> fmt_read env M p F ->
  ends (act (fact_arg E sc env float_type_expr)) (State M n)
    (Returned (State M (S n)) (RVal (enc_ty (TFloat F)))).
Proof.
  intros E sc env M n p F B Read.
  destruct (format_operand E sc env M p F Read) as [Keep Eval].
  unfold fact_arg,float_type_expr,argument_role. cbn [operand_of act]. rewrite eval_function.
  cbn [filter roles_in]. rewrite Keep.
  cbn [negb modes_for argument_units operand_of role_of names_object moved_names map operands interfere concerned kind].
  cbn [in_turn act]. unfold fact_arg,argument_role in Eval. cbn [operand_of act] in Eval.
  rewrite Eval.
  pose proof (floating_clock E (RLoc p) F M n B (proj2 Read)) as Steps.
  destruct Steps as [[s r| | |] [End H]];try contradiction.
  destruct H as [-> ->]. exact End.
Qed.

Lemma operator_name_inert : forall E sc env p, cell_named env "op" p ->
  forall d, inert_at d (fact_arg E sc env (EId "op" [])) (RLoc p).
Proof.
  intros * Name d [M j].
  exact (proj2 (named_cell E sc env M "op" p ltac:(discriminate) Name) d j).
Qed.

Lemma moving_name : forall E sc env x a, x <> "std::is_same_v" ->
  cell_named env x a -> assoc "std::move" env = None ->
  forall M j d, NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env (move_name_expr x) d (State M j) =
    Some (Returned (State M j) (RMove a)).
Proof.
  intros * Different Name Clear M j d.
  destruct (named_cell E sc env M x a Different Name) as [Keep Read].
  unfold move_name_expr. rewrite eval_call,Clear.
  change (operands E false (fact_args E sc env [EId x []])
    (library_function kernel_layout E "std::move" []) d (State M j) =
    Some (Returned (State M j) (RMove a))).
  unfold fact_args,call_roles. cbn [roles_in]. rewrite Keep.
  change (chain (NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env (EId x [])) (fun r => library_function kernel_layout E "std::move" [] [r])
    d (State M j) = Some (Returned (State M j) (RMove a))).
  unfold fact_arg,argument_role in Read. cbn [operand_of act] in Read.
  unfold chain at 1. rewrite Read. reflexivity.
Qed.
