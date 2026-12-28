From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
From CppL Require Import NativeKernelConversionSites NativeKernelTwoEvaluations.
From CppL Require Import NativeKernelLimitClocks.
From CppL Require Import NativeKernelLimitReads NativeKernelSpanArithmetic NativeKernelCleanActions.
From CppL Require Import NativeKernelSpanOrders NativeKernelFloorTotal NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelFloorPlans.
From CppL Require Import NativeKernelLinearState NativeKernelPremiseHeap NativeKernelFloorReplay.
From CppL Require Import NativeKernelOutsideCall.
From CppL Require Import NativeKernelAboveLimit.
From CppL Require Import NativeKernelPairReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition opposite_value env M v :=
  exists a ty err, cell_named env "opposite" a /\ fetch M a = Some (VExp ty err true v).

Definition above_inputs env M w s v :=
  limit_at env M "type" w s /\ opposite_value env M v.

Definition finish_args p w s := [RLoc p;RVal (V_wide (above_max w s))].

Lemma above_operands : forall E sc env M j w s v,
  below j M -> above_inputs env M w s v ->
  exists p, fetch M p = Some v /\
    ends (act (fact_arg E sc env opposite_expr)) (State M j) (Returned (State M j) (RLoc p)) /\
    ends (act (fact_arg E sc env above_expr)) (State M j)
      (Returned (State M j) (RVal (V_wide (above_max w s)))).
Proof.
  intros * B [Slot (a & ty & err & Name & Value)].
  destruct (named_expected E sc env M "opposite" a ty err v ltac:(discriminate) Name Value)
    as [p [Fetch [_ R]]]. exists p. split;[exact Fetch|]. split.
  - exists 0. intros. apply R.
  - exact (above_read E sc env M j w s B Slot).
Qed.

Theorem above_orders : forall E sc env M j w s v,
  below j M -> above_inputs env M w s v ->
  exists p, fetch M p = Some v /\
  forall o, let st := State M j in let st' := State M (S j) in
    (ends (recursive_source E sc env finish_id above_args) st o <->
      ends (kernel E finish_id (finish_args p w s)) st' o) /\
    forall order run, arranged rv (fact_args E sc env above_args) order run ->
      (ends (run (kernel E finish_id)) st' o <->
       ends (kernel E finish_id (finish_args p w s)) st' o).
Proof.
  intros * B Inputs.
  destruct (above_operands E sc env M (S j) w s v (below_later j (S j) M B ltac:(lia)) Inputs)
    as (p & Fetch & U & V).
  exists p. split;[exact Fetch|]. intros o st st'. split.
  - refine (clean_source rv E
      (value_unit E kernel_layout (fact_arg E sc env opposite_expr) NativeCxxUnits.ByReference)
      (value_unit E kernel_layout (fact_arg E sc env above_expr) (NativeCxxUnits.ByValue (RInt (KI 128))))
      st (RLoc p) (RVal (V_wide (above_max w s))) (conj eq_refl eq_refl) (conj eq_refl eq_refl)
      _ _ (kernel E finish_id) o).
    + destruct U as [l Read]. exists l. intros. rewrite <- reference_action. now apply Read.
    + apply integer_unit_end; [apply wide_in_kind;exact (proj2 (above_fits w s (proj1 (proj1 Inputs))))|exact V].
  - intros order run Plan. exact (read_then_act rv (fact_arg E sc env opposite_expr)
      (fact_arg E sc env above_expr) order run Plan st' st' (RLoc p)
      (RVal (V_wide (above_max w s))) U V U (kernel E finish_id) o).
Qed.

Theorem above_replay : forall E sc env M j w s v,
  below j M -> above_inputs env M w s v ->
  forall o, ends (recursive_source E sc env finish_id above_args) (State M j) o ->
  let us := fact_args E sc env above_args in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E finish_id)) (State M (S j)) o.
Proof.
  intros * B Inputs o End us order Perm. split;[now apply every_order|].
  intros run Plan. destruct (above_orders E sc env M j w s v B Inputs) as [p [_ All]].
  exact (proj2 (proj2 (All o) order run Plan) (proj1 (proj1 (All o)) End)).
Qed.
