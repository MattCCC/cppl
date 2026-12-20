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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition predicate_local env M a o :=
  cell_named env "predicate" a /\ fetch M a = Some (VEnum E_FloatOp (Z.of_nat (fop_number o))).
Definition negation_input env M a p o F :=
  predicate_local env M a o /\ fmt_read env M p F /\ operator_clear env /\ assoc "kBit" env = None.

Lemma predicate_factory : forall E M n a p F o t,
  below n M -> fetch M a = Some (VEnum E_FloatOp (Z.of_nat (fop_number o))) ->
  gives M (RLoc p) (V_fmt F) -> term_fits t ->
  factory E M n (floats "f1" 0) [RLoc a;RLoc p;RVal (enc_of_term t)]
    (RVal (enc_of_term (FloatFacts.f1 o F t))).
Proof.
  intros * B Get Read Fit. apply yields_factory;[exact B|]. intros j Fresh.
  exact (float_f1_spec E (RLoc a) (RLoc p) (RVal (enc_of_term t)) o F t M j Fresh Get Read eq_refl Fit).
Qed.

Lemma planned_predicate : forall E sc env M n p F a o d e t,
  below n M -> negation_input env M a p o F -> planned_term E sc env M n F d e t ->
  planned_term E sc env M n F (S d) (predicate_call e) (FloatFacts.f1 o F t).
Proof.
  intros * B [[Name Get] [Read _]] [Fit Child]. split.
  - refine (float_build_fits F _ _ _ (BuildUnary F o t) _). constructor;[exact I|].
    constructor;[exact I|]. constructor;[exact Fit|constructor].
  - eapply planned_call;[reflexivity| |exact (predicate_factory E M n a p F o t B Get (proj2 Read) Fit)].
    constructor;[apply planned_cell;[discriminate|exact Name]|].
    constructor;[exact (proj2 (dynamic_format E sc env M n p F d Read))|].
    constructor;[exact Child|constructor].
Qed.

Definition negation_equation o F :=
  PEq (TInt 1 false) (FloatFacts.f1 o F (FloatFacts.f1 FNeg F (Var 0))) (FloatFacts.f1 o F (Var 0)).

Theorem negation_schedule : forall E sc env M n p F a o d,
  below n M -> negation_input env M a p o F -> negation_scope sc ->
  planned_prop E sc env M n F (S (S (S d))) (equation_call negation_args) (negation_equation o F).
Proof.
  intros * B Input [Scope Name].
  destruct Input as [Op [Read [C Plain]]].
  pose proof (conj Op (conj Read (conj C Plain)) : negation_input env M a p o F) as Frame.
  pose proof (planned_unary E sc env M n p F B Read C d "FloatOp::FNeg" FNeg
    (row_index 0) (Var 0) Name (dynamic_index E sc env M n p F d 0 B eq_refl)) as Neg.
  pose proof (planned_predicate E sc env M n p F a o (S d) negated_input
    (FloatFacts.f1 FNeg F (Var 0)) B Frame Neg) as L.
  pose proof (planned_predicate E sc env M n p F a o (S d) (row_index 0) (Var 0)
    B Frame (dynamic_index E sc env M n p F (S d) 0 B eq_refl)) as R.
  exact (braced_equality E sc env M n F (S (S d)) "kBit" (RVal (enc_int 1 1)) 1 false
    _ _ _ _ B (proj1 (bit_scope_sound sc Scope)) (bit_fixed E sc env M Scope Plain) eq_refl
    ltac:(unfold fits_width;lia) L R).
Qed.
