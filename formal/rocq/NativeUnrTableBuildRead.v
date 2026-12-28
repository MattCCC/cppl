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
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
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
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


(* Both integer calls have one reference followed by a Wide by value.
   The receiver of the later assignment is the freshly declared expression. *)
Definition scalar_member (center : bool) := if center then 432%positive else 308%positive.
Definition scalar_value (center : bool) w s z :=
  if center then Linear.centered w z else Semantics.twrap w s z.
Definition scalar_reply center w s z (result : ending rv) :=
  match result with
  | Normal v => v = RVal (V_wide (scalar_value center w s z))
  | Thrown e => NativeCxxLogic.only_allocation e
  end.

Lemma scalar_report : forall E center M c ty w s z,
  NativeCxxLogic.below c M -> fetch M ty = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> fits_wide z ->
  exists d result, c <= d /\ scalar_reply center w s z result /\
    reports E (Invoke (scalar_member center) (centered_args ty z)) (State M c)
      (charged E result) (State M d) result.
Proof.
  intros * Below Ty OK Wide.
  assert (Call : NativeCxxLogic.pure
    (kernel (NativeUnrRun.choosing_as E) (scalar_member center) (centered_args ty z))
    M c (NativeKernelLogic.yields (V_wide (scalar_value center w s z))) NativeCxxLogic.only_allocation).
  { destruct center.
    - exact (NativeKernelLinear.centered_spec _ (RLoc ty) (RVal (V_wide z)) w s z M c
        Below Ty eq_refl OK Wide).
    - exact (NativeKernelRing.value_of_spec _ (RLoc ty) (RVal (V_wide z)) w s z M c
        Below Ty eq_refl OK (NativeKernelLinearValues.int_ty_ok_width _ _ OK) Wide). }
  destruct Call as ([[L d] y|[L d] e| |] & (depth & Stop) & Post); try contradiction.
  all: destruct Post as (Eq & Later & Good); change (L = M) in Eq; subst L.
  1: exists d,(Normal y). 2: exists d,(Thrown e).
  all: split; [exact Later|]. all: split; [exact Good|].
  all: eapply evaluated_report; exact (Stop depth (le_n depth)).
Qed.

Definition after_read env ret d :=
  run_statement subtract_kind None (expression_names env d) value_store (fun _ => done CNext)
    (fun u => Leave (Leave (ret u))).
Definition literal_store env ret d v :=
  NativeUnrLibrary.assign_from kernel_layout (constant_field (at_cell (S d))) v
    (fun _ => after_read env ret d).

Lemma begin_literal : forall E M n a term ty f key d K w s z c ret,
  let N := expression_cells M d w s ([],z) 0 [] 0 in let env := prepared_env a term ty n f key in
  fits_wide z ->
  passage E [] (Running (expression_body env ret d) K (State N c))
    (Running (Invoke 308 (centered_args ty z) (literal_store env ret d)) K (State N (S c))).
Proof.
  intros * Wide.
  assert (Read : lookup d N = Some (Cell 0 (NativeUnrTablePathValue.read_object w s ([],z)))).
  { unfold N,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  pose proof (NativeUnrTablePathValue.read_items _ _ _ _ _ _ Read) as Items.
  assert (Const : fetch N (constant_at d) = Some (V_wide z)).
  { unfold fetch. change (root _) with d. rewrite Read. reflexivity. }
  assert (Arrow : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "read" []) = false)
    by (vm_compute; reflexivity).
  expose_source. rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EArrow (EId "read" []) "monomials") = false) by (vm_compute; reflexivity).
  rewrite Mark. expose_source.
  eapply pass_inside_load; [exact Items|reflexivity|discriminate|expose_source].
  apply pass_order. intro u.
  eapply NativeUnrTablePathConvertScope.arguments_in_order with (rs:=centered_args ty z).
  constructor; [intro h; apply resting|]. constructor; [|constructor]. intro h.
  expose_source. rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  eapply pass_load; [exact Const|reflexivity|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide)).
  apply resting.
Qed.

Lemma literal_stored : forall E M n a term ty f key d K w s z v c ret,
  let N := expression_cells M d w s ([],z) 0 [] 0 in let env := prepared_env a term ty n f key in
  fits_wide v ->
  passage E [] (Running (literal_store env ret d (RVal (V_wide v))) K (State N c))
    (Running (after_read env ret d) K (State (expression_cells M d w s ([],z) 0 [] v) c)).
Proof.
  intros * Wide.
  assert (Root : fetch N (at_cell (S d)) = Some (enc_expression [] 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Root eq_refl) as Old.
  expose_source. eapply pass_peek; [exact Old|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide)).
  eapply pass_write; [exact Root|reflexivity|apply NativeCxxLogic.assign_here; reflexivity|apply resting].
Qed.
