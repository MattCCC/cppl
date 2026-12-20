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
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition nan_result o F := FloatFacts.f1 IsNan F (binary_term o F).
Definition nan_conclusion o F j := PImp (FloatFacts.is1 (FloatFacts.f1 IsNan F (Var j)))
  (FloatFacts.is1 (nan_result o F)).
Definition finite_input_prop F j := FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var j)).
Definition finite_consequent o F := PImp (finite_input_prop F 0) (FloatFacts.is0 (nan_result o F)).
Definition finite_conclusion o F := PImp (finite_input_prop F 1) (finite_consequent o F).
Definition nan_call es := ECall (EFunction nan_id) es.

Section Plans.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat) (p : place)
  (F : fmt) (a : place) (o : fop).
Hypothesis B : below n M.
Hypothesis Read : fmt_read env M p F.
Hypothesis Clear : operator_clear env.
Hypothesis Names : nan_scope sc.
Hypothesis Op : local_operator env M a o.

Lemma tested_binary : forall d b,
  dynamic_part E sc env M n p F (S (S (S d))) (tested_value b "FloatOp::IsNan" nan_binary)
    (PropPart (truth_of b (nan_result o F))).
Proof.
  intros d b.
  exact (planned_test E sc env M n p F B Read Clear (S d) b "FloatOp::IsNan" IsNan
    nan_binary (binary_term o F) (proj1 Names) (dynamic_binary E sc env M n p F a o d B Read Op)).
Qed.

Lemma finite_variable : forall d z, variable_index (floats "var" 0) z = true ->
  dynamic_part E sc env M n p F (S (S d)) (finite_input z)
    (PropPart (finite_input_prop F (Z.to_nat z))).
Proof.
  intros d z Size.
  exact (planned_test E sc env M n p F B Read Clear d true "FloatOp::IsFinite" IsFinite
    (row_index z) (Var (Z.to_nat z)) (proj2 Names) (dynamic_index E sc env M n p F d z B Size)).
Qed.

Theorem propagation_plan : forall d b j, local_operand env M b j ->
  dynamic_part E sc env M n p F (S (S (S (S d)))) (nan_call nan_args)
    (PropPart (nan_conclusion o F j)).
Proof.
  intros * Get.
  pose proof (planned_test E sc env M n p F B Read Clear (S d) true "FloatOp::IsNan" IsNan
    nan_index (Var j) (proj1 Names) (dynamic_operand E sc env M n p F b j d B Get)) as L.
  exact (planned_implication E sc env M n p F B Read _ _ _ _ _ L (tested_binary d true)).
Qed.

Theorem consequent_plan : forall d,
  dynamic_part E sc env M n p F (S (S (S (S d)))) (nan_call finite_inner)
    (PropPart (finite_consequent o F)).
Proof.
  intros d.
  exact (planned_implication E sc env M n p F B Read _ _ _ _ _
    (finite_variable (S d) 0 eq_refl) (tested_binary d false)).
Qed.

Theorem finiteness_plan : forall d,
  dynamic_part E sc env M n p F (S (S (S (S (S d))))) (nan_call finite_args)
    (PropPart (finite_conclusion o F)).
Proof.
  intros d.
  exact (planned_implication E sc env M n p F B Read _ _ _ _ _
    (finite_variable (S (S d)) 1 eq_refl) (consequent_plan d)).
Qed.
End Plans.
