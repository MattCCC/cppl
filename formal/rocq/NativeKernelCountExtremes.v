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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition least_count w s t u := (- (limit_span t u w s / modulus t))%Z.
Definition greatest_count w s t u := (limit_span w s t u / modulus t)%Z.

Lemma count_fits : forall w s t u, machine_width w -> machine_width t ->
  fits_wide (least_count w s t u) /\ fits_wide (greatest_count w s t u).
Proof.
  intros * W T. pose proof (conversion_modulus t T) as D.
  pose proof (span_bounds w s t u W T). pose proof (span_bounds t u w s T W).
  pose proof (quotient_small (limit_span w s t u) (modulus t) ltac:(unfold fits_wide;lia) ltac:(lia)).
  pose proof (quotient_small (limit_span t u w s) (modulus t) ltac:(unfold fits_wide;lia) ltac:(lia)).
  unfold fits_wide,least_count,greatest_count;lia.
Qed.

Lemma least_negation : forall w s t u, machine_width w -> machine_width t ->
  negate (KI 128) (limit_span t u w s / modulus t)%Z =
    Some (KI 128,least_count w s t u).
Proof.
  intros * W T.
  change (represent (KI 128) (least_count w s t u) = Some (KI 128,least_count w s t u)).
  unfold represent. rewrite (proj2 (wide_in_kind _) (proj1 (count_fits w s t u W T))). reflexivity.
Qed.

Theorem count_realized : forall w s t u, machine_width w -> machine_width t ->
  forall q, (least_count w s t u <= q <= greatest_count w s t u)%Z <-> possible_wrap w s t u q.
Proof. intros * W T q. symmetry. exact (possible_iff w s t u q W T). Qed.

Theorem count_extremes : forall w s t u, machine_width w -> machine_width t ->
  possible_wrap w s t u (least_count w s t u) /\
  possible_wrap w s t u (greatest_count w s t u).
Proof.
  intros * W T. pose proof (machine_value_bounds w s W).
  destruct (unique_wrap_count w s t u 0%Z W T ltac:(unfold Semantics.in_range;lia)) as [q [[Range _] _]].
  change (least_count w s t u <= q <= greatest_count w s t u)%Z in Range.
  split;apply (count_realized w s t u W T);lia.
Qed.
