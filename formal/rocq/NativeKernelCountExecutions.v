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
From CppL Require Import NativeKernelCountExtremes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition negate_bound (m : exec rv) : exec rv :=
  r <- m ; v <- read r ; w <- prefix_unary UNeg v ; NativeCxxMachine.ret (RVal w).

Definition count_pair (m p : exec rv) :=
  chain (negate_bound m) (fun l => chain p (fun h => NativeCxxMachine.ret (l,h))).

Definition count_values w s t u :=
  (RVal (V_wide (least_count w s t u)),RVal (V_wide (greatest_count w s t u))).

Lemma least_source : forall E sc env,
  NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (EUn UNeg (ECall (EFunction floor_id) (floor_args "target" "from"))) =
  negate_bound (recursive_source E sc env floor_id (floor_args "target" "from")).
Proof. reflexivity. Qed.

Lemma negate_result : forall w s t u, machine_width w -> machine_width t ->
  forall m a b, ends m a (Returned b (floor_rv t u w s t)) ->
    ends (negate_bound m) a (Returned b (RVal (V_wide (least_count w s t u)))).
Proof.
  intros * W T m a b [d End]. exists d. intros h H.
  unfold negate_bound. unfold chain at 1. rewrite End by assumption.
  cbv beta iota zeta delta [chain floor_rv NativeCxxMachine.ret read prefix_unary integer].
  rewrite (least_negation w s t u W T). reflexivity.
Qed.

Theorem count_executions : forall E sc env M j w s t u,
  below j M -> conversion_types env M w s t u ->
  exists h, j <= h /\
  forall m p, floor_plan E sc env "target" "from" m -> floor_plan E sc env "from" "target" p ->
    ends (count_pair m p) (State M j) (Returned (State M h) (count_values w s t u)).
Proof.
  intros * B [From Target].
  destruct (floor_exact E sc env M j "target" "from" t u w s t u B
    ltac:(discriminate) ltac:(discriminate) Target From Target) as [k [First L]].
  destruct (floor_exact E sc env M k "from" "target" w s t u t u (below_later _ _ _ B First)
    ltac:(discriminate) ltac:(discriminate) From Target Target) as [h [Last H]].
  exists h. split;[lia|]. intros m p Left Right.
  destruct (negate_result w s t u (proj1 From) (proj1 Target) m _ _ (L m Left)) as [d Low].
  destruct (H p Right) as [l High].
  exists (d+l). intros n N. unfold count_pair,chain.
  rewrite Low,High by lia. reflexivity.
Qed.

Theorem counts_exact : forall E sc env M j w s t u,
  below j M -> conversion_types env M w s t u ->
  forall m p, floor_plan E sc env "target" "from" m -> floor_plan E sc env "from" "target" p ->
  forall st l h, ends (count_pair m p) (State M j)
    (Returned st (RVal (V_wide l),RVal (V_wide h))) ->
  memory st = M /\ j <= next st /\ fits_wide l /\ fits_wide h /\
  (forall q, (l <= q <= h)%Z <-> possible_wrap w s t u q) /\
  possible_wrap w s t u l /\ possible_wrap w s t u h.
Proof.
  intros * B Types m p Left Right st l h End.
  destruct (count_executions E sc env M j w s t u B Types) as [k [Le All]].
  pose proof (same_end _ _ _ _ _ End (All m p Left Right)) as Eq. injection Eq as -> -> ->.
  destruct Types as [[W _] [T _]]. destruct (count_fits w s t u W T) as [L H].
  exact (conj eq_refl (conj Le (conj L (conj H
    (conj (count_realized w s t u W T) (count_extremes w s t u W T)))))).
Qed.
