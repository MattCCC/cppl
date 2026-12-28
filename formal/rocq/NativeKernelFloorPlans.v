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
From CppL Require Import NativeKernelPairReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floor_rv w s t u d :=
  RVal (V_wide (limit_span w s t u / modulus d)%Z).

Definition floor_operands E sc env m :=
  [Operand Action m []; fact_arg E sc env (limit_call mod_id "target")].
Definition floor_units E sc env m :=
  [value_unit E kernel_layout (Operand Action m []) (NativeCxxUnits.ByValue (RInt (KI 128)));
   value_unit E kernel_layout (fact_arg E sc env (limit_call mod_id "target"))
     (NativeCxxUnits.ByValue (RInt (KI 128)))].
Definition floor_plan E sc env x y p :=
  exists m, span_choice E sc env x y m /\
    (p = NativeCxxOperands.operands E false (floor_units E sc env m) (kernel E floor_id) \/
     p = NativeCxxOperands.operands E false (floor_operands E sc env m) (kernel E floor_id) \/
     exists order run, arranged rv (floor_operands E sc env m) order run /\
       p = (fun d s => run (kernel E floor_id) d (State (memory s) (S (next s))))).

Lemma original_floor : forall E sc env x y,
  floor_plan E sc env x y (recursive_source E sc env floor_id (floor_args x y)).
Proof.
  intros. exists (act (fact_arg E sc env (span_expr x y))). split;[now left|].
  left. reflexivity.
Qed.

Lemma raw_floor : forall E sc env x y,
  floor_plan E sc env x y (call_with_modes kernel_names kernel_global kernel_layout
    E kernel_tables (kernel E) sc env None floor_id (floor_args x y)).
Proof.
  intros. exists (act (fact_arg E sc env (span_expr x y))). split;[now left|].
  right. left. reflexivity.
Qed.

Lemma permuted_floor : forall E sc env x y order run,
  arranged rv (fact_args E sc env (floor_args x y)) order run ->
  floor_plan E sc env x y (fun d s => run (kernel E floor_id) d (State (memory s) (S (next s)))).
Proof.
  intros * Plan. exists (act (fact_arg E sc env (span_expr x y))). split;[now left|].
  right. right. exists order,run. now split.
Qed.

Lemma floor_machine : forall E M j w s t u d,
  below j M -> machine_width w -> machine_width t -> machine_width d ->
  exists h, j <= h /\
    ends (kernel E floor_id [RVal (V_wide (limit_span w s t u)); RVal (V_wide (modulus d))])
      (State M j) (Returned (State M h) (floor_rv w s t u d)).
Proof.
  intros * B W T D. pose proof (span_bounds w s t u W T).
  pose proof (conversion_modulus d D). apply floor_normal;[exact B|unfold fits_wide;lia|unfold fits_wide;lia|lia].
Qed.

Theorem floor_exact : forall E sc env M j x y w s t u d b,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u -> limit_at env M "target" d b ->
  exists h, j <= h /\ forall p, floor_plan E sc env x y p ->
    ends p (State M j) (Returned (State M h) (floor_rv w s t u d)).
Proof.
  intros * B X Y High Low Target.
  assert (B1 : below (S j) M) by (eapply below_later;[exact B|lia]).
  assert (B2 : below (S (S j)) M) by (eapply below_later;[exact B|lia]).
  destruct (floor_machine E M (S (S j)) w s t u d B2 (proj1 High) (proj1 Low) (proj1 Target))
    as [h [Le [i3 Done]]].
  exists h. split;[lia|]. intros p (m & Choice & Plan).
  destruct (span_choice_exact E sc env M (S j) x y w s t u B1 X Y High Low m Choice) as [i Span].
  destruct (target_normal E sc env M (S j) d b B1 Target) as [i1 Early].
  destruct (target_normal E sc env M (S (S j)) d b B2 Target) as [i2 Late].
  assert (Runs : forall order run, arranged rv (floor_operands E sc env m) order run ->
    ends (run (kernel E floor_id)) (State M (S j)) (Returned (State M h) (floor_rv w s t u d))).
  { intros order run Run. exists (i+i1+i2+i3). intros e D.
    destruct (two_runs _ _ _ _ _ Run (kernel E floor_id)) as [-> | ->];unfold chain;cbn [act].
    - rewrite (Span e ltac:(lia)),(Late e ltac:(lia)). exact (Done e ltac:(lia)).
    - rewrite (Early e ltac:(lia)),(Span e ltac:(lia)). exact (Done e ltac:(lia)). }
  destruct Plan as [-> | [-> | (order & run & Run & ->)]].
  - pose proof (span_bounds w s t u (proj1 High) (proj1 Low)).
    pose proof (conversion_modulus d (proj1 Target)).
    assert (Sp : ends (act (value_unit E kernel_layout (Operand Action m [])
      (NativeCxxUnits.ByValue (RInt (KI 128))))) (State M (S j))
      (Returned (State M (S (S j))) (RVal (V_wide (limit_span w s t u))))).
    { apply integer_unit_end; [apply wide_in_kind; unfold fits_wide; lia|]. exists i. exact Span. }
    assert (Tg : forall l, below l M ->
      ends (act (value_unit E kernel_layout (fact_arg E sc env (limit_call mod_id "target"))
        (NativeCxxUnits.ByValue (RInt (KI 128))))) (State M l)
        (Returned (State M l) (RVal (V_wide (modulus d))))).
    { intros l Fresh. apply integer_unit_end; [apply wide_in_kind; unfold fits_wide; lia|].
      exact (target_normal E sc env M l d b Fresh Target). }
    destruct Sp as [is' S']. destruct (Tg (S j) B1) as [ie' E']. destruct (Tg (S (S j)) B2) as [il' L'].
    destruct (NativeCxxOrderBridge.operands_arranged rv E (floor_units E sc env m) (kernel E floor_id)
      (State M j) eq_refl) as (order & run & Run & Same).
    exists (is'+ie'+il'+i3). intros e D. rewrite Same.
    change (run (kernel E floor_id) e (State M (S j)) = Some (Returned (State M h) (floor_rv w s t u d))).
    destruct (two_runs _ _ _ _ _ Run (kernel E floor_id)) as [-> | ->];unfold chain.
    + rewrite (S' e ltac:(lia)),(L' e ltac:(lia)). exact (Done e ltac:(lia)).
    + rewrite (E' e ltac:(lia)),(S' e ltac:(lia)). exact (Done e ltac:(lia)).
  - destruct (NativeCxxOrderBridge.operands_arranged rv E (floor_operands E sc env m) (kernel E floor_id)
      (State M j) eq_refl) as (order & run & Run & Same).
    destruct (Runs order run Run) as [n R]. exists n. intros e D. rewrite Same. exact (R e D).
  - destruct (Runs order run Run) as [n R]. exists n. exact R.
Qed.
