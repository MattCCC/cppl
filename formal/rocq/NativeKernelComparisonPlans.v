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
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_scope sc := comparison_signature sc = comparison_names.
Lemma comparison_operations : forall sc, comparison_scope sc ->
  recognize_op sc "FloatOp::FOfInt" = Some FOfInt /\
  recognize_op sc "FloatOp::FLe" = Some FLe /\
  recognize_op sc "FloatOp::FTrunc" = Some FTrunc /\
  recognize_primitive sc "PrimOp::LessEqual" = Some OLe.
Proof.
  intros sc. unfold comparison_scope,comparison_signature,comparison_names.
  generalize (recognize_op sc "FloatOp::FOfInt"), (recognize_op sc "FloatOp::FLe"),
    (recognize_op sc "FloatOp::FTrunc"), (recognize_primitive sc "PrimOp::LessEqual").
  intros a b c d Eq. injection Eq as A B C D. repeat split;assumption.
Qed.

Definition monotone_input env M p a F w s :=
  fmt_read env M p F /\ operator_clear env /\ fits_width w /\
  cell_named env "n" a /\ fetch M a = Some (V_int w s) /\ primitive_clear env.
Definition trunc_input env M p a F w s :=
  fmt_read env M p F /\ operator_clear env /\ fits_width w /\
  cell_named env "t" a /\ fetch M a = Some (enc_ty (TInt w s)).

Theorem monotone_schedule : forall E sc env M n p a F w s d,
  below n M -> comparison_scope sc -> monotone_input env M p a F w s ->
  planned_prop E sc env M n F (S (S (S (S d)))) (nan_call monotone_arguments)
    (monotone_prop F w s).
Proof.
  intros * B Scope (Read & Clear & W & Name & Get & Clean).
  destruct (comparison_operations _ Scope) as (Cast & Le & _ & Less).
  pose proof (less_plan E sc env M n p F B (S d) a w s W Name Get Clean Less) as L.
  pose proof (compare_plan E sc env M n p F B Read Clear Cast d Le) as R.
  assert (Left : dynamic_part E sc env M n p F (S (S (S d))) (true_expr less_expr)
    (PropPart (FloatFacts.is1 (less_term w s)))).
  { refine (dynamic_build E sc env M n p F (S (S d)) _ [less_expr] _ _ B Read eq_refl
      (BuildTrue F (less_term w s)) _). constructor;[exact L|constructor]. }
  assert (Right : dynamic_part E sc env M n p F (S (S (S d))) (true_expr compare_expr)
    (PropPart (FloatFacts.is1 (compare_term F)))).
  { refine (dynamic_build E sc env M n p F (S (S d)) _ [compare_expr] _ _ B Read eq_refl
      (BuildTrue F (compare_term F)) _). constructor;[exact R|constructor]. }
  exact (planned_implication E sc env M n p F B Read _ _ _ _ _ Left Right).
Qed.

Theorem round_trip_schedule : forall E sc env M n p a F w s d,
  below n M -> comparison_scope sc -> trunc_input env M p a F w s ->
  planned_prop E sc env M n F (S (S d)) (equation_call round_trip_arguments)
    (round_trip_prop F w s).
Proof.
  intros * B Scope (Read & Clear & W & Name & Get).
  destruct (comparison_operations _ Scope) as (Cast & _ & Trunc & _).
  destruct (trunc_plan E sc env M n p F B Read Clear Cast d a w s W Name Get Trunc) as [Fit T].
  destruct (dynamic_index E sc env M n p F (S d) 0%Z B eq_refl) as [Size V].
  split;[exact (conj W (conj Fit Size))|].
  refine (planned_call E sc env M n F (S d) _ round_trip_arguments _ _ eq_refl _
    (equality_factory E M n a (TInt w s) (trunc_term F w s) (Var 0) B Get W Fit Size)).
  constructor;[apply planned_name;exact (cell_supplies E sc env M n "t" a ltac:(discriminate) Name)|].
  constructor;[exact T|]. constructor;[exact V|constructor].
Qed.
