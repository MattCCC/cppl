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
From CppL Require Import NativeUnrTableBuildWrapMagnitude.
From CppL Require Import NativeUnrTableBuildWrapSigned.
Import SignedSteps MagnitudeSteps.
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
Local Opaque Z.quot Z.rem Z.div.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Module DivisionSteps.
Ltac prepare_division left right x y X Y :=
  expose_source; eapply two_inputs with (v:=RVal (V_wide x)) (w:=RVal (V_wide y));
    [eapply (wide_input _ _ _ (at_cell left)); [intro;reflexivity|scalar_reads|exact X]
    |eapply (wide_input _ _ _ (at_cell right)); [intro;reflexivity|scalar_reads|exact Y]|].
Ltac take_division Run :=
  eapply (passage_join _ [] _ _ [] _ (Run _ _)); cbn [ends].
End DivisionSteps.
Import DivisionSteps.

Local Ltac read_quotient Mark :=
  expose_source;
  lazymatch goal with |- context [NativeUnrMarks.given_here _ ?sc ?name] =>
    change (NativeUnrMarks.given_here kernel_marks sc name)
      with (NativeUnrMarks.given_here kernel_marks division_scope "quotient")
  end; rewrite Mark; scalar_load; expose_source.

Lemma divide_floor : forall E M n x y,
  NativeCxxLogic.below n M -> fits_wide x -> fits_wide y -> (2 <= y)%Z ->
  exists f, n <= f /\ table_path E 442 (signed_args x y)
      (State M n) [] (State M f) (Normal (RVal (V_wide (x / y)))).
Proof.
  intros * Below X Y Pos.
  pose proof (NativeKernelLinearWrap.quotient_small x y X Pos) as [Range Bound].
  assert (Q : fits (Z.quot x y) = true) by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  assert (R : fits (Z.rem x y) = true).
  { apply NativeKernelLinear.wide_in_kind. pose proof (Z.rem_bound_abs x y ltac:(lia)).
    unfold fits_wide in *; lia. }
  assert (Fit : fits (Z.quot x y-1) = true) by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  assert (Dec : NativeCxxInteger.arith BSub (KI 128) (Z.quot x y) (KI 32) 1 =
    Some (KI 128,(Z.quot x y-1)%Z)).
  { eapply NativeCxxLogic.arith_exact; [reflexivity|exact Q|reflexivity|reflexivity|exact Fit|discriminate]. }
  set (N := wide_pair n x y M).
  assert (Early : NativeCxxLogic.below (S (S (S n))) N).
  { unfold N,wide_pair. apply NativeCxxLogic.below_cons; [|lia]. apply NativeCxxLogic.below_cons; [|lia].
    eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  destruct (signed_division false E N (S (S (S n))) x y Early X Y Pos) as (d & L & Div).
  set (P := (d,Cell 0 (V_wide (Z.quot x y))) :: N).
  assert (Ready : NativeCxxLogic.below (S (S d)) P).
  { apply NativeCxxLogic.below_cons; [|lia]. eapply NativeCxxLogic.below_later; [exact Early|lia]. }
  destruct (signed_division true E P (S (S d)) x y Ready X Y Pos) as (f & F & Rem).
  exists (if Z.eqb (Z.rem x y) 0 then f else S f). split; [destruct (Z.eqb _ _); lia|]. intros k K.
  rewrite (NativeKernelLinear.floor_of_quot x y ltac:(lia)).
  unfold signed_args. nested_call. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
  apply pass_begin. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)).
  apply pass_begin. prepare_division n (S n) x y X Y. take_division Div.
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Q). apply pass_begin.
  unfold P,N in *. prepare_division n (S n) x y X Y. take_division Rem.
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind _ _ R), (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "quotient" = false)
      by (vm_compute; reflexivity).
  destruct (Z.eqb (Z.rem x y) 0).
  - read_quotient Mark. rewrite (NativeCxxInteger.convert_in_kind _ _ Q).
    do 3 (apply pass_leave; expose_source). step_control. apply resting.
  - expose_source. eapply two_inputs; [sign_operand X|sign_operand Y|].
    rewrite (proj2 (Z.ltb_ge y 0) ltac:(lia)).
    destruct (Z.ltb x 0).
    + scalar_load. expose_source. rewrite Dec. mag_peek. expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _ Fit).
      eapply pass_write; [bit_get|reflexivity|bit_put|].
      read_quotient Mark. rewrite (NativeCxxInteger.convert_in_kind _ _ Fit).
      do 3 (apply pass_leave; expose_source). step_control. apply resting.
    + read_quotient Mark. rewrite (NativeCxxInteger.convert_in_kind _ _ Q).
      do 3 (apply pass_leave; expose_source). step_control. apply resting.
Qed.
