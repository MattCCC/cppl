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
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations
  NativeKernelHalfSpacing NativeKernelStickyBit NativeKernelRecursiveExits.
From CppL Require Import NativeKernelRneOrders NativeKernelPairReplay
  NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelRneExact NativeKernelRneDecode FloatRound.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition qr_frame env M f n e s :=
  fine f (n,e,s) /\
  local_value env M "n" (VInt (KU 128) n) /\
  local_value env M "k" (VInt (KI 64) (gap_shift f n e)) /\
  local_value env M "s" (VBool s).

Lemma qr_locals : forall env M f n e s, qr_frame env M f n e s ->
  rounding_locals env M n (gap_shift f n e) s.
Proof. intros * [F L]. exact (conj (proj1 F) (conj (gap_valid f n e s F) L)). Qed.

Theorem qr_site_value : forall id fn i es,
  In (id,fn) kernel_functions -> In (i,es) (rounding_site id fn) ->
  forall E env M j f n e s N D, below j M -> qr_frame env M f n e s ->
  0 < N -> 0 < D -> FloatCell.cell N D n e s ->
  exists h q, (j <= h)%nat /\ qr_units f (cell_gap f n e) q = round_pos f N D /\
    let final := Returned (State M h) (RVal (VInt (KU 128) q)) in
    ends (recursive_source E (scope_of fn) env i es) (State M j) final /\
    let us := entry_roles E (kernel E) fn env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        ends (fun d s => run (kernel E i) d (NativeCxxOrderBridge.begun us s)) (State M j) final.
Proof.
  intros * Owner Site E env M j f n e s N D B F Num Den Cell.
  destruct (rounding_match id fn i es Owner Site) as [-> [-> Scope]].
  destruct (rne_exact E (scope_of fn) env M j n (gap_shift f n e) s B Scope
    (qr_locals _ _ _ _ _ _ F)) as [h [Le All]].
  exists h,(qr_value n (gap_shift f n e) s). split;[exact Le|].
  split;[exact (decoded_significand f n e s N D Num Den (proj1 F) Cell)|].
  intros final. split;[apply All;now left|].
  intros us order Perm. split;[now apply every_order|].
  intros run Plan. apply All. right. exists order,run. now split.
Qed.

Theorem qr_observation : forall E sc env M j f n e s N D,
  below j M -> shift_resolves sc -> qr_frame env M f n e s ->
  0 < N -> 0 < D -> FloatCell.cell N D n e s ->
  forall m t q, rne_run E sc env m ->
    ends m (State M j) (Returned t (RVal (VInt (KU 128) q))) ->
    memory t = M /\ (j <= next t)%nat /\ qr_units f (cell_gap f n e) q = round_pos f N D.
Proof.
  intros * B Scope F Num Den Cell m t q Run End.
  destruct (rne_no_other_exit E sc env M j n (gap_shift f n e) s B Scope
    (qr_locals _ _ _ _ _ _ F) m _ Run End) as [h [Le Eq]].
  injection Eq as -> ->. split;[reflexivity|]. split;[exact Le|].
  exact (decoded_significand f n e s N D Num Den (proj1 F) Cell).
Qed.

Definition qr_law f N D u :=
  (u = None <-> threshold f * D <= 2 * N) /\
  forall w, u = Some w ->
    0 <= w /\ nearest f N D w /\ ties_even f N D w /\
    forall v, nearest f N D v -> ties_even f N D v -> v = w.

Theorem qr_correct : forall E sc env M j f n e s N D,
  below j M -> shift_resolves sc -> qr_frame env M f n e s ->
  0 < N -> 0 < D -> FloatCell.cell N D n e s ->
  forall m t q, rne_run E sc env m ->
    ends m (State M j) (Returned t (RVal (VInt (KU 128) q))) ->
    qr_law f N D (qr_units f (cell_gap f n e) q).
Proof.
  intros * B Scope F Num Den Cell m t q Run End.
  destruct (qr_observation E sc env M j f n e s N D B Scope F Num Den Cell m t q Run End)
    as [_ [_ Eq]]. rewrite Eq. split;[exact (round_pos_none f N D Num Den)|].
  intros w W. destruct (round_pos_correct f N D w Num Den W) as [Pos [Near Even]].
  split;[exact Pos|]. split;[exact Near|]. split;[exact Even|].
  intros v. exact (round_pos_unique f N D w v Num Den W).
Qed.
