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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition nan_index := ECall (EFunction (floats "var" 0)) [EId "operand" []].
Definition row_index z := variable_call (floats "var" 0) z.
Definition nan_binary_args := [EId "op" []; EId "f" []; row_index 1; row_index 0].
Definition nan_binary := ECall (EFunction (floats "f2" 0)) nan_binary_args.
Definition binary_term o F := FloatFacts.f2 o F (Var 1) (Var 0).
Definition local_operator env M a o :=
  cell_named env "op" a /\ fetch M a = Some (VEnum E_FloatOp (Z.of_nat (fop_number o))).
Definition local_operand env M b j :=
  cell_named env "operand" b /\ fetch M b = Some (V_index j) /\ fits_index j.

Lemma variable_at : forall E M n b j,
  below n M -> fetch M b = Some (V_index j) -> fits_index j ->
  factory E M n (floats "var" 0) [RLoc b] (RVal (enc_of_term (Var j))).
Proof.
  intros * B Get Size. apply yields_factory;[exact B|]. intros m Bound.
  exact (float_var_spec E (RLoc b) (KU 32) j M m Bound Get Size).
Qed.

Lemma dynamic_operand : forall E sc env M n p F b j d,
  below n M -> local_operand env M b j ->
  dynamic_part E sc env M n p F (S d) nan_index (TermPart (Var j)).
Proof.
  intros * B [Name [Get Size]]. split;[exact Size|].
  eapply planned_call;[reflexivity| |exact (variable_at E M n b j B Get Size)].
  constructor;[|constructor]. apply planned_cell;[discriminate|exact Name].
Qed.

Lemma binary_at : forall E M n a p F o,
  below n M -> gives M (RLoc p) (V_fmt F) ->
  fetch M a = Some (VEnum E_FloatOp (Z.of_nat (fop_number o))) ->
  factory E M n (floats "f2" 0) [RLoc a;RLoc p;
    RVal (enc_of_term (Var 1));RVal (enc_of_term (Var 0))]
    (RVal (enc_of_term (binary_term o F))).
Proof.
  intros * B Read Get. apply yields_factory;[exact B|]. intros m Bound.
  refine (float_f2_spec E (RLoc a) (RLoc p) (RVal (enc_of_term (Var 1)))
    (RVal (enc_of_term (Var 0))) o F (Var 1) (Var 0) M m Bound Get Read eq_refl eq_refl _ _);
    cbn [term_fits];unfold fits_index;lia.
Qed.

Lemma dynamic_binary : forall E sc env M n p F a o d,
  below n M -> fmt_read env M p F -> local_operator env M a o ->
  dynamic_part E sc env M n p F (S d) nan_binary (TermPart (binary_term o F)).
Proof.
  intros * B Read [Name Get].
  destruct (dynamic_index E sc env M n p F d 1 B eq_refl) as [X L].
  destruct (dynamic_index E sc env M n p F d 0 B eq_refl) as [Y R].
  split.
  - eapply float_build_fits;[exact (BuildBinary F o (Var 1) (Var 0))|].
    repeat constructor;assumption.
  - eapply planned_call;[reflexivity| |exact (binary_at E M n a p F o B (proj2 Read) Get)].
    constructor;[apply planned_cell;[discriminate|exact Name]|].
    constructor;[exact (proj2 (dynamic_format E sc env M n p F d Read))|].
    constructor;[exact L|]. constructor;[exact R|constructor].
Qed.
