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
From CppL Require Import NativeKernelConversionSupply.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition compare_term F := FloatFacts.f2 FLe F (cast_term F 1) (cast_term F 0).
Definition monotone_prop F w s := PImp (FloatFacts.is1 (less_term w s)) (FloatFacts.is1 (compare_term F)).
Definition round_trip_prop F w s := PEq (TInt w s) (trunc_term F w s) (Var 0).
Definition compare_expr := ECall (EFunction (floats "f2" 0)) compare_arguments.
Definition less_expr := ECall (EFunction ordinary_term_id) less_arguments.
Definition trunc_expr := ECall (EFunction floating_term_id) trunc_arguments.

Section Cast.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat) (p : place) (F : fmt).
Hypothesis B : below n M.
Hypothesis Read : fmt_read env M p F.
Hypothesis Clear : operator_clear env.
Hypothesis Cast : recognize_op sc "FloatOp::FOfInt" = Some FOfInt.

Lemma cast_plan : forall d z, variable_index (floats "var" 0) z = true ->
  dynamic_part E sc env M n p F (S d) (cast_operand z) (TermPart (cast_term F (Z.to_nat z))).
Proof.
  intros * Size.
  exact (planned_unary E sc env M n p F B Read Clear d _ FOfInt _ _ Cast
    (dynamic_index E sc env M n p F d z B Size)).
Qed.

Lemma compare_plan : forall d, recognize_op sc "FloatOp::FLe" = Some FLe ->
  dynamic_part E sc env M n p F (S (S d)) compare_expr (TermPart (compare_term F)).
Proof.
  intros d Op.
  refine (dynamic_build E sc env M n p F (S d) _ compare_arguments _ _ B Read eq_refl
    (BuildBinary F FLe (cast_term F 1) (cast_term F 0)) _).
  constructor;[exact (dynamic_operator E sc env M n p F (S d) "FloatOp::FLe" FLe Clear Op)|].
  constructor;[exact (dynamic_format E sc env M n p F (S d) Read)|].
  constructor;[exact (cast_plan d 1%Z eq_refl)|].
  constructor;[exact (cast_plan d 0%Z eq_refl)|constructor].
Qed.

Lemma less_plan : forall d a w s, fits_width w -> cell_named env "n" a ->
  fetch M a = Some (V_int w s) -> primitive_clear env ->
  recognize_primitive sc "PrimOp::LessEqual" = Some OLe ->
  dynamic_part E sc env M n p F (S d) less_expr (TermPart (less_term w s)).
Proof.
  intros * W Name Get Clean Op. split.
  - cbn [part_fits less_term term_fits every List.length].
    repeat split;try assumption;unfold fits_size,fits_index;lia.
  - refine (planned_call E sc env M n F d _ less_arguments _ _ eq_refl _
      (less_factory E M n a w s B W Get)).
    constructor.
    + apply planned_name. exact (recognize_primitive_sound E sc env M n a a w s
        "PrimOp::LessEqual" OLe Clean Op).
    + constructor.
      * apply planned_name. exact (cell_supplies E sc env M n "n" a ltac:(discriminate) Name).
      * constructor;[|constructor].
        exact (planned_initializer E sc env M n F d _ _ (indices_supply E sc env M n p F B)).
Qed.

Lemma trunc_plan : forall d a w s, fits_width w -> cell_named env "t" a ->
  fetch M a = Some (enc_ty (TInt w s)) -> recognize_op sc "FloatOp::FTrunc" = Some FTrunc ->
  dynamic_part E sc env M n p F (S d) trunc_expr (TermPart (trunc_term F w s)).
Proof.
  intros * W Name Get Op.
  destruct (cast_plan 0 0%Z eq_refl) as [Fit Plan]. split.
  - change (fits_width w /\ fits_size 1 /\ term_fits (cast_term F 0) /\ True).
    repeat split;try assumption;unfold fits_size;lia.
  - refine (planned_call E sc env M n F d _ trunc_arguments _ _ eq_refl _
      (trunc_factory E M n a F w s B W Get Fit)).
    constructor.
    + exact (proj2 (dynamic_operator E sc env M n p F d "FloatOp::FTrunc" FTrunc Clear Op)).
    + constructor.
      * apply planned_name. exact (cell_supplies E sc env M n "t" a ltac:(discriminate) Name).
      * constructor;[|constructor].
        apply planned_initializer. constructor;[|constructor].
        exact (planned_supply E sc env M n F 1 _ _ Plan).
Qed.
End Cast.
