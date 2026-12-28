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
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey.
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
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).

Lemma release_inactive : forall E a M n f k K,
  passage E [] (Running (close_frame n k) K (State (sleeping a M n) f))
    (Running (k (RVal VUnit)) K (State (sleeping a M n) f)).
Proof.
  intros. unfold close_frame. apply pass_invoke; [reflexivity|].
  pose proof (NativeUnrBufferFuel.fuel_body (at_cell (S n))) as Enter.
  rewrite NativeUnrCalls.same_entered in Enter. rewrite Enter. clear Enter. step_control.
  expose_source. eapply pass_inside_load.
  { unfold fetch. cbn [frame_at born memory next root NativeUnrBufferFuel.entered_flag at_cell member lookup].
    rewrite Nat.eqb_refl. reflexivity. }
  { reflexivity. }
  { discriminate. }
  expose_source. step_control. step_control. apply resting.
Qed.

Definition exhausted_answer E c : ending rv :=
  match serve E c 0 [Text (String.length exhausted)] with
  | Some err => Thrown err
  | None => Normal (diagnostic_value exhausted)
  end.

Lemma exhausted_exit : forall E a M term ty n k K,
  let c := S (S n) in let f := diagnostic_clock E c exhausted in
  passage E (diagnostic_cost c exhausted)
    (Running (report_limit (limit_after a term ty n)) (division_stack n k K) (frame_at a M n false))
    (ends k K (State M f) (exhausted_answer E c)).
Proof.
  intros.
  refine (passage_join E _ _ _ [] _
    (NativeUnrTablePathRepeat.report_passage E exhausted (sleeping a M n) c
      (division_stack n k K) (limit_after a term ty n)) _).
  unfold f, diagnostic_clock, NativeUnrTablePathRepeat.diagnostic_result, exhausted_answer, division_stack.
  destruct (serve E c 0 _); cbn [ends].
  - refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros; reflexivity.
    + unfold frame_at. cbn [born memory next]. apply pass_drop.
      refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|apply resting].
  - expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Definition normalization_error err := RVal (VExp (RClass C_Term) (RClass C_CoreError) false err).
Definition rejected_answer E f err : ending rv :=
  match refusal E err (S f) with
  | Some e => Thrown e
  | None => Normal (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))
  end.
Ltac error_member name :=
  let Plain := fresh "Plain" in let No := fresh "No" in
  assert (Plain : NativeUnrMarks.declared_class kernel_marks division_scope name = None)
    by (vm_compute; reflexivity);
  assert (No : NativeUnrMarks.table_here kernel_marks division_scope (EId name []) = false)
    by (vm_compute; reflexivity);
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    lazymatch cmd with context [NativeUnrSource.object_class _ _ ?env ?e] =>
      change (NativeUnrSource.object_class kernel_marks division_scope env e)
        with (NativeUnrMarks.declared_class kernel_marks division_scope name)
    end end;
  rewrite Plain; expose_source; rewrite No; expose_source.


Ltac forward_error name err detail :=
  expose_source; apply pass_begin; expose_source;
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
  error_member name;
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
  eapply pass_load with (v:=err);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|];
  unfold copy_request, after, rejected_answer, refusal; destruct detail; expose_source; cbn [err owns_storage orb];
  [apply pass_leave; apply resting
  |apply pass_acquire; cbn [born memory next];
   lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
     destruct (serve platform stamp 0 needs)
   end;
   [apply pass_drop; apply resting | expose_source; apply pass_leave; apply resting]].

Lemma rejected_exit : forall E M n a term ty err f K,
  core_error err ->
  passage E (copy_request err (S f))
    (Running (normalized_after a term ty n (normalization_error err)) K (State M f))
    (ends (fun v => framed_exit n (CReturn v)) K (State M (after err (S f))) (rejected_answer E f err)).
Proof.
  intros * (k & s & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind k);(F_detail,VStr s)]).
  unfold normalization_error. forward_error "normalized" err s.
Qed.

(* The pre-cache prefix changes only the fuel counter.  Whenever this
   prefix leaves the invocation, closing the active frame restores the
   very same heap, including the original generation of the Builder. *)
Lemma undo_level : forall M N a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  assign false N (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some M.
Proof.
  intros * B Take.
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ B))) as Bound.
  rewrite (fuel_restored r) by (unfold fuel_bound in Bound; lia).
  destruct B as (g & b & pc & pl & lv & rv & q & first & t & before & tail & Lk & Bo & _).
  destruct Bo as (hints & vt & xt & dt & rt & _ & -> & _).
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Take.
  unfold assign, NativeKernelLinearRanges.fuel_place, member, at_cell in Take |- *.
  cbn [root version NativeCxxValue.path app] in Take |- *. rewrite Lk in Take.
  cbn [current version path_set step_get step_set field_get field_set enc_builder Pos.eqb option_map
    contents generation] in Take.
  injection Take as <-. rewrite (NativeCxxFrames.update_same _ _ _ _ Lk).
  cbn [current version path_set step_get step_set field_get field_set enc_builder Pos.eqb option_map
    contents generation].
  rewrite NativeCxxFrames.update_update. f_equal. apply NativeCxxFrames.update_self. exact Lk.
Qed.
