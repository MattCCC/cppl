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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma planned_initializer : forall E sc env M n F d es vs,
  supplies E sc env M n es (map RVal vs) ->
  planned E sc env M n F d (EList es) (RVal (VInit vs)).
Proof.
  intros * Inputs pick path OK.
  destruct d;cbn [row_run infer_leaf];apply UseSource;
    exact (list_supply E sc env M n es vs Inputs).
Qed.

Definition less_term w s := Prim OLe w s [Var 1;Var 0].
Definition cast_term F j := FloatFacts.f1 FOfInt F (Var j).
Definition trunc_term F w s := FPrim FTrunc (TInt w s) [cast_term F 0].
Definition less_enum := RVal (VEnum E_PrimOp (Z.of_nat (op_number OLe))).
Definition trunc_enum := RVal (VEnum E_FloatOp (Z.of_nat (fop_number FTrunc))).

Lemma less_factory : forall E M n a w s, below n M -> fits_width w ->
  fetch M a = Some (V_int w s) ->
  factory_units E M n ordinary_term_id
    [less_enum;RLoc a;RVal (VInit [enc_of_term (Var 1);enc_of_term (Var 0)])]
    (RVal (enc_of_term (less_term w s))).
Proof.
  intros * B W Get. factory_body.
  all: apply yields_factory;[exact B|]; intros j Fresh;
    first [apply (less_parameter true) | apply (less_parameter false)]; try assumption; reflexivity.
Qed.

Lemma trunc_factory : forall E M n a F w s, below n M -> fits_width w ->
  fetch M a = Some (enc_ty (TInt w s)) -> term_fits (cast_term F 0) ->
  factory_units E M n floating_term_id
    [trunc_enum;RLoc a;RVal (VInit [enc_of_term (cast_term F 0)])]
    (RVal (enc_of_term (trunc_term F w s))).
Proof.
  intros * B W Get X. factory_body.
  all: apply yields_factory;[exact B|]; intros j Fresh;
    first [apply (trunc_parameter true) | apply (trunc_parameter false)]; try assumption; reflexivity.
Qed.

Theorem indices_supply : forall E sc env M n (p : place) (F : fmt), below n M ->
  supplies E sc env M n [row_index 1;row_index 0]
    (map RVal [enc_of_term (Var 1);enc_of_term (Var 0)]).
Proof.
  intros E sc env M n p F B.
  pose proof (dynamic_index E sc env M n p F 0) as VarAt.
  constructor.
  - exact (planned_supply E sc env M n F 0 _ _ (proj2 (VarAt 1%Z B eq_refl))).
  - constructor;[|constructor].
    exact (planned_supply E sc env M n F 0 _ _ (proj2 (VarAt 0%Z B eq_refl))).
Qed.
