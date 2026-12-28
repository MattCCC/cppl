From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeUnrTableIndexGuard NativeKernelTypes NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildWrapDiv.
Import MagnitudeSteps.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Lemma low_cast : forall x, (0 <= x < 2 ^ 128)%Z ->
  NativeCxxInteger.convert (KU 128) (Z.shiftr x 64) = 0%Z ->
  NativeCxxInteger.in_kind (KU 64) x = true.
Proof.
  intros * Range Flag. rewrite Z.shiftr_div_pow2 in Flag by lia.
  pose proof (NativeCxxLogic.quotient_bounds x (2^64) (proj1 Range) ltac:(lia)) as Bounds.
  rewrite NativeCxxInteger.convert_in_kind in Flag by
    (apply NativeCxxLogic.in_range; change (0 <= x / 2^64 <= 2^128 - 1)%Z; lia).
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as Mod.
  pose proof (Z.div_mod x (2^64) ltac:(lia)) as Eq.
  apply NativeCxxLogic.in_range. change (0 <= x <= 2^64 - 1)%Z. lia.
Qed.

Definition mag_args x y q :=
  [RVal (unsigned_wide x);RVal (unsigned_wide y);RLoc (at_cell q);RLoc (at_cell (S q))].
Definition mag_terminal M q a b d := Stopped (Returned (State (mag_pair q a b M) d) (RVal VUnit)).
Local Opaque Z.shiftr.
Lemma mag_run : forall E M n q x y,
  S q < n -> (0 <= x < 2 ^ 128)%Z -> (0 < y <= 2 ^ 127)%Z ->
  exists a b d, n <= d /\ passage E []
    (Running (run_entry 497 (mag_args x y q)) [] (State (mag_pair q 0 0 M) n))
    (mag_terminal M q a b d).
Proof.
  intros * Before X Y.
  assert (Fx : NativeCxxInteger.in_kind (KU 128) x = true)
    by (apply NativeCxxLogic.in_range; change (0 <= x <= 2^128 - 1)%Z; lia).
  assert (Fy : NativeCxxInteger.in_kind (KU 128) y = true)
    by (apply NativeCxxLogic.in_range; change (0 <= y <= 2^128 - 1)%Z; lia).
  eapply scalar_segment.
  { unfold mag_args. source_body. expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ Fx). apply pass_begin. expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ Fy). apply pass_begin.
    mag_peek. mag_peek. mag_read. expose_source. apply resting. }
  change (if (32 <=? 128)%Z then KU 128 else KI 32) with (KU 128).
  rewrite (NativeCxxInteger.convert_in_kind (KU 128) 0 eq_refl).
  destruct (Z.eqb_spec (NativeCxxInteger.convert (KU 128) (Z.shiftr x 64)) 0) as [LX|_].
  1: eapply scalar_segment; [mag_read; expose_source; apply resting|].
  1: change (if (32 <=? 128)%Z then KU 128 else KI 32) with (KU 128).
  1: rewrite (NativeCxxInteger.convert_in_kind (KU 128) 0 eq_refl).
  1: destruct (Z.eqb_spec (NativeCxxInteger.convert (KU 128) (Z.shiftr y 64)) 0) as [LY|_].
  { pose proof (low_cast x X LX) as X64. pose proof (low_cast y ltac:(lia) LY) as Y64.
    eexists _, _, (S (S (S (S n)))). split; [lia|].
    mag_read. expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ X64). apply pass_begin.
    mag_read. expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Y64). apply pass_begin.
    mag_read. mag_read. expose_source.
    rewrite (NativeCxxLogic.arith_divides BDiv (KU 64) x (KU 64) y 64 eq_refl X64 Y64 ltac:(lia) I).
    mag_store. mag_read. mag_read. expose_source.
    rewrite (NativeCxxLogic.arith_divides BRem (KU 64) x (KU 64) y 64 eq_refl X64 Y64 ltac:(lia) I).
    mag_store. do 4 (expose_source; apply pass_leave). expose_source. step_control. apply resting. }
  all: eapply scalar_segment.
  1,3: mag_store; mag_store; expose_source; apply pass_begin; expose_source; step_control; apply resting.
  all: lazymatch goal with |- context [Running ?code (Turns _ ?k :: ?K) _] =>
    destruct (mag_digits E M n q x y k K Before 128 0%Z 0%Z (S (S (S n))) (le_n _)) as (a & b & d & Time & Run)
  end.
  all: exists a,b,d; split; [lia|]; eapply (passage_join E [] _ _ [] _ Run);
    unfold bit_memory, mag_pair; do 3 (expose_source; apply pass_leave); expose_source; step_control; apply resting.
Qed.

(* Obtain the exact values from the original proof of long division. *)
Lemma unsigned_divided : forall E M n q x y,
  S q < n -> (0 <= x < 2 ^ 128)%Z -> (0 < y <= 2 ^ 127)%Z ->
  exists d, n <= d /\ table_path E 497 (mag_args x y q) (State (mag_pair q 0 0 M) n) []
    (State (mag_pair q (x/y) (x mod y) M) d) (Normal (RVal VUnit)).
Proof.
  intros * Before X Y.
  destruct (mag_run E M n q x y Before X Y) as (a & b & d & Later & Run).
  assert (Path : table_path E 497 (mag_args x y q) (State (mag_pair q 0 0 M) n) []
      (State (mag_pair q a b M) d) (Normal (RVal VUnit))).
  { intros k K. apply passage_call; [intros; apply outside_number; reflexivity|exact Run]. }
  destruct (NativeKernelTypes.divide_magnitudes_spec (NativeUnrRun.choosing_as E)
    _ _ x y M n q (S q)
    (fun s r => exists f, s = State (mag_pair q (x/y) (x mod y) M) f /\ r = RVal VUnit)
    (fun _ _ => False) 0 0 0%Z 0%Z X Y (Nat.lt_succ_diag_r _) Before eq_refl eq_refl
    (fun f _ => ex_intro _ f (conj eq_refl eq_refl))) as ([s v| | |] & (depth & Exec) & Fact); try contradiction.
  destruct (checked_answer E 497 (mag_args x y q) depth _ s (Normal v) _ _ (Exec depth (le_n _)) Path)
    as [Same Eq].
  destruct Fact as (f & -> & _). injection Same as <- <- <-. exists f. now split.
Qed.

Lemma pure_path : forall E j args M n P X s v,
  NativeCxxLogic.pure (kernel (NativeUnrRun.choosing_as E) j args) M n P X ->
  table_path E j args (State M n) [] s (Normal v) -> P v.
Proof.
  intros * ([u r|u e| |] & (depth & Exec) & Fact) Path; try contradiction.
  - destruct (checked_answer E j args depth _ u (Normal r) _ _ (Exec depth (le_n _)) Path) as [_ Eq].
    injection Eq as <-. exact (proj2 (proj2 Fact)).
  - destruct (checked_answer E j args depth _ u (Thrown e) _ _ (Exec depth (le_n _)) Path) as [_ Eq].
    discriminate Eq.
Qed.

Lemma absolute_given : forall E M n x a,
  NativeCxxLogic.below n M -> NativeCxxLogic.gives M a (V_wide x) -> fits_wide x ->
  table_path E 496 [a] (State M n) []
    (State M (S (S n))) (Normal (RVal (unsigned_wide (Z.abs x)))).
Proof.
  intros * Below Arg Fit.
  assert (Shape : exists v, table_path E 496 [a] (State M n) []
       (State M (S (S n))) (Normal v)).
  { destruct (Z.ltb x 0) eqn:Neg.
    all: destruct a as [v|p|p]; cbn [NativeCxxLogic.gives] in Arg; try contradiction; try subst v.
    all: eexists; intros k K; nested_call; expose_source;
      try (eapply pass_load; [exact Arg|reflexivity|reflexivity|expose_source]);
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Fit));
      apply pass_begin; mag_read; expose_source; apply pass_begin; mag_read; expose_source;
      change (Z.max 128 32) with 128%Z;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Fit)),
        (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl), Neg;
      mag_read; expose_source; apply pass_leave; expose_source; apply pass_leave; expose_source; step_control; apply resting. }
  destruct Shape as [v Path]. pose proof (NativeKernelTypes.magnitude_spec (NativeUnrRun.choosing_as E)
       a x M n Below Arg Fit) as Spec.
  pose proof (pure_path E 496 _ _ _ _ _ _ _ Spec Path) as Eq.
  change (v = RVal (unsigned_wide (Z.abs x))) in Eq. now subst v.
Qed.

Lemma absolute_path : forall E M n x,
  NativeCxxLogic.below n M -> fits_wide x ->
  table_path E 496 [RVal (V_wide x)] (State M n) []
    (State M (S (S n))) (Normal (RVal (unsigned_wide (Z.abs x)))).
Proof. intros. eapply absolute_given; [assumption|reflexivity|assumption]. Qed.
