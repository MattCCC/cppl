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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition limit_span w s t u := (max_int w s - min_int t u)%Z.

Lemma span_bounds : forall w s t u, machine_width w -> machine_width t ->
  (0 <= limit_span w s t u < 2 ^ 65)%Z.
Proof.
  intros * W T. unfold limit_span.
  pose proof (machine_value_bounds w s W). pose proof (machine_value_bounds t u T). lia.
Qed.

Lemma span_subtract : forall w s t u, machine_width w -> machine_width t ->
  arith BSub (KI 128) (max_int w s) (KI 128) (min_int t u) =
    Some (KI 128,limit_span w s t u).
Proof.
  intros * W T. pose proof (machine_value_bounds w s W). pose proof (machine_value_bounds t u T).
  pose proof (span_bounds w s t u W T).
  unfold arith. replace (both (KI 128) (KI 128)) with (Some (KI 128)) by reflexivity.
  cbv beta iota zeta. rewrite !convert_in_kind by (apply wide_in_kind; unfold fits_wide;lia).
  change (represent (KI 128) (limit_span w s t u) = Some (KI 128,limit_span w s t u)).
  unfold represent. rewrite (proj2 (wide_in_kind (limit_span w s t u)) ltac:(unfold fits_wide;lia)).
  reflexivity.
Qed.

Definition span_continuation E (rs : list rv) : exec rv :=
  match rs with
  | [r;q] => x <- read r ; y <- read q ; v <- binary E BSub x y ;
      NativeCxxMachine.ret (RVal v)
  | _ => undefined end.

Lemma span_calculated : forall E st w s t u, machine_width w -> machine_width t ->
  ends (span_continuation E [RVal (V_wide (max_int w s));RVal (V_wide (min_int t u))])
    st (Returned st (RVal (V_wide (limit_span w s t u)))).
Proof.
  intros * W T. exists 0. intros.
  cbv beta iota zeta delta [span_continuation chain NativeCxxMachine.ret read binary integer].
  rewrite (span_subtract w s t u W T). reflexivity.
Qed.
