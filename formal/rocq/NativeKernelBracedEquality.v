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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition equation_call es := ECall (EFunction equation_id) es.
Definition planned_term E sc env M n F d e x :=
  term_fits x /\ planned E sc env M n F d e (RVal (enc_of_term x)).
Definition planned_prop E sc env M n F d e P :=
  prop_fits P /\ planned E sc env M n F d e (RVal (enc_of_prop P)).

Lemma planned_brace : forall E sc env M n F d x r w s,
  type_resolves sc -> named_argument E sc env M (EId x []) r -> gives M r (V_int w s) ->
  planned E sc env M n F d (type_expr (EId x [])) (RVal (enc_ty (TInt w s))).
Proof.
  intros * Resolve Name Read pick path OK.
  pose proof (braced_integer_read E sc env M _ r w (sign_number s) Resolve Name Read) as Value.
  destruct d;cbn [row_run type_expr infer_leaf];apply UseSource;
    exact (named_value_supply E sc env M n _ _ Value eq_refl).
Qed.

Lemma braced_equality_factory : forall E M n T x y,
  below n M -> ty_fits T -> term_fits x -> term_fits y ->
  factory_units E M n equation_id
    [RVal (enc_ty T);RVal (enc_of_term x);RVal (enc_of_term y)] (RVal (enc_of_prop (PEq T x y))).
Proof.
  intros * B Ty X Y. factory_body.
  all: apply yields_factory;[exact B|]; intros j Fresh;
    exact (proposition_equality_spec E (RVal (enc_ty T)) (RVal (enc_of_term x))
    (RVal (enc_of_term y)) T x y M j Fresh eq_refl eq_refl eq_refl Ty X Y).
Qed.

Theorem braced_equality : forall E sc env M n F d x r w s e f a b,
  below n M -> type_resolves sc -> named_argument E sc env M (EId x []) r ->
  gives M r (V_int w s) -> fits_width w ->
  planned_term E sc env M n F d e a -> planned_term E sc env M n F d f b ->
  planned_prop E sc env M n F (S d) (equation_call [type_expr (EId x []);e;f]) (PEq (TInt w s) a b).
Proof.
  intros * Fresh Scope Name Get W [X Left] [Y Right]. split.
  - exact (conj W (conj X Y)).
  - eapply planned_call;[reflexivity| |exact (braced_equality_factory E M n (TInt w s) a b Fresh W X Y)].
    constructor;[exact (planned_brace E sc env M n F d x r w s Scope Name Get)|].
    constructor;[exact Left|]. constructor;[exact Right|constructor].
Qed.
