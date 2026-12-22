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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floating_name := EId "op" [].
Definition term_list two := EList (moving_terms two).
Definition move_names env (two : bool) ps :=
  assoc "std::move" env = None /\
  if two then exists a b, ps = [a;b] /\ cell_named env "a" a /\ cell_named env "b" b
  else exists a, ps = [a] /\ cell_named env "a" a.

Definition moving_input env M two o p F ps :=
  cell_named env "op" o /\ fmt_read env M p F /\ move_names env two ps /\ avoids_root p ps.

Lemma moving_operands : forall E sc env two ps, move_names env two ps ->
  Forall2 (move_operand (kernel_eval E sc env)) (moving_terms two) ps.
Proof.
  intros * [Clear Names]. destruct two.
  - destruct Names as (a & b & -> & A & B).
    constructor;[exact (moving_name E sc env "a" a ltac:(discriminate) A Clear)|].
    constructor;[exact (moving_name E sc env "b" b ltac:(discriminate) B Clear)|constructor].
  - destruct Names as (a & -> & A).
    constructor;[exact (moving_name E sc env "a" a ltac:(discriminate) A Clear)|constructor].
Qed.

Definition floating_roles E sc env two :=
  [fact_arg E sc env floating_name;fact_arg E sc env float_type_expr;fact_arg E sc env (term_list two)].
Definition floating_values o F vs := [RLoc o;RVal (enc_ty (TFloat F));RVal (VInit vs)].

Lemma floating_roles_exact : forall E sc env two o, cell_named env "op" o ->
  fact_args E sc env (floating_arguments two) = floating_roles E sc env two.
Proof.
  intros * Name.
  pose proof (proj1 (named_cell E sc env [] "op" o ltac:(discriminate) Name)) as Keep.
  unfold fact_args,call_roles,floating_arguments. cbn [roles_in]. rewrite Keep. reflexivity.
Qed.

Lemma floating_operands_passive : forall E sc env two o, cell_named env "op" o ->
  Forall passive_names (floating_roles E sc env two).
Proof.
  intros * Name. rewrite <- (floating_roles_exact E sc env two o Name).
  apply passive_arguments.
Qed.

Lemma floating_moves : forall E sc env two, free false (floating_roles E sc env two) = false.
Proof. intros. destruct two; reflexivity. Qed.

Lemma pull_format : forall env M p F ps N vs,
  fmt_read env M p F -> avoids_root p ps -> pulls M ps N vs -> fmt_read env N p F.
Proof.
  intros * [Name Read] Other Steps. split;[exact Name|].
  change (fetch N p = Some (V_fmt F)). rewrite (pulls_preserve _ _ _ _ Steps p Other). exact Read.
Qed.

Theorem floating_source_step : forall A E sc env M j two o p F ps,
  below j M -> moving_input env M two o p F ps ->
  forall (k : list rv -> exec A) t y,
    ends (operands E false (fact_args E sc env (floating_arguments two)) k)
      (State M j) (Returned t y) ->
    exists N vs, pulls M ps N vs /\
      ends (k (floating_values o F vs)) (State N (S j)) (Returned t y).
Proof.
  intros * B (Name & Read & Names & Apart) k t y [h Src].
  rewrite (floating_roles_exact E sc env two o Name) in Src.
  destruct (floating_type_time E sc env M j p F B Read) as [l TypeStep].
  pose proof (moving_operands E sc env two ps Names) as Moves.
  assert (Runs : forall d, h+l <= d ->
      chain (act (fact_arg E sc env (term_list two)))
        (fun v => k [RLoc o;RVal (enc_ty (TFloat F));v]) d (State M (S j)) = Some (Returned t y)).
  { intros d H.
    pose proof (raw_return A E _ (floating_operands_passive E sc env two o Name)
      k d _ _ _ (Src d ltac:(lia))) as R. rewrite floating_moves in R.
    unfold floating_roles,floating_name in R. cbn [in_turn] in R.
    unfold chain at 1 in R. rewrite (operator_name_inert E sc env o Name d (State M j)) in R.
    cbv beta iota zeta in R. unfold chain at 1 in R.
    rewrite (TypeStep d ltac:(lia)) in R. exact R. }
  pose proof (Runs (h+l) (le_n _)) as R. unfold chain at 1 in R. unfold term_list in *.
  destruct (act (fact_arg E sc env (EList (moving_terms two))) (h+l) (State M (S j)))
    as [[s r| | |]|] eqn:Step;try discriminate.
  destruct (list_move_effect E sc env _ _ Moves _ _ _ _ _ Step) as (N & vs & -> & -> & Seq).
  exists N,vs. split;[exact Seq|].
  exists (h+l). intros d Ge. specialize (Runs d Ge). unfold chain at 1 in Runs.
  rewrite (list_move_replay E sc env _ _ Moves _ _ _ Seq (S j) d) in Runs. exact Runs.
Qed.
