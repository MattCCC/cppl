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
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableScaleText
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableBuildText.
From CppL Require Semantics.
From CppL Require Import NativeUnrTableBuildConstrain NativeUnrTableBuildNegated
  NativeUnrTableScaleInvocation NativeUnrTableScaleTurn.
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


Definition limit_env a p ty :=
  [("type",LRef (RClass C_IntType) ty);("expression",LRef (RClass C_Expression) p);
   ("this",LRef RAny (at_cell a))].
Definition limit_rest := Eval vm_compute in
  match kernel_function 455 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ rest))) => rest | _ => SSkip end
  | None => SSkip end.
Definition limit_exit c :=
  then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u Return).
Definition limit_below env :=
  declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
    RAny (IEq (ECall (EFunction 461) [EId "expression" []])).
Definition below_entry a p ty r :=
  let env := limit_env a p ty in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun q => run_statement division_kind None (("below",LObj (limit_below env) q)::env)
                  limit_rest (fun _ => done CNext)) limit_exit).
Definition limit_call a p ty := Invoke 455 [RLoc (at_cell a);RLoc p;RLoc ty].

Lemma limit_start : forall E M n a p ty w s rows x ret K,
  fetch M p = Some (enc_expression rows x) -> fetch M ty = Some (type_value (S w) s) ->
  Syntax.int_ty_ok (S w) s = true ->
  passage E [] (Running (limit_call a p ty ret) K (State M n))
    (Running (Invoke 461 [RLoc p] (below_entry a p ty)) (Caller ret::K) (State M n)).
Proof.
  intros * Get Ty OK. unfold limit_call. nested_call. expose_source.
  eapply pass_peek; [exact Get|reflexivity|expose_source].
  eapply pass_peek; [exact Ty|reflexivity|expose_source].
  eapply (passage_join _ [] _ _ [] _ (machine_passage E (State M n) ty w s _ _ Ty OK)).
  expose_source. apply resting.
Qed.

Definition lower_entry a p ty d r :=
  let env := limit_env a p ty in let env := ("below",LObj (limit_below env) (at_cell d))::env in
  match limit_rest with
  | SSeq _ (SSeq (SIf _ (SDecl _ x init) cond yes no) rest) =>
    let t := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
      RAny init in
    NativeUnrLibrary.into kernel_layout RAny r (fun v =>
      then_ (NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun q => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
             kernel_marks division_scope ((x,LObj t q)::env) cond (fun links test =>
              if test then run_statement division_kind None links yes (fun _ => done CNext)
                      else run_statement division_kind None links no (fun _ => done CNext))))
        (run_statement division_kind None env rest (fun _ => done CNext))
        (fun c => Leave (limit_exit c)))
  | _ => Return (RVal VUnit)
  end.
Definition lower_call a p ty d w s :=
  Invoke 459 (argument_code a (difference_at d) (RVal (V_wide (Semantics.min_int w s))))
   (lower_entry a p ty d).

Lemma lower_entries : forall E M d a p ty w s rows x ret K fields,
  let N := held_sub d rows x M in
  NativeCxxLogic.below d M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  direct_recording E [] (Running (below_entry a p ty (successful rows x)) (Caller ret::K) (State M d))
    (Running (lower_call a p ty d w s) (result_stack d ret K) (State N (S (S d)))).
Proof.
  intros * Low Get Ty Width.
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Low) as Older.
  change (a < d) in Older.
  assert (Stored : fetch N (at_cell a) = Some (VObj C_Builder fields))
    by (unfold N,held_sub;rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older);exact Get).
  assert (Read : fetch N ty = Some (type_value w s))
    by (unfold N,held_sub;rewrite NativeCxxLogic.fetch_there by lia;exact Ty).
  expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply (seen_pass_order ask_event write_event). intro digit. cbv beta.
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (NativeUnrTablePathConvertScope.arguments_observed ask_event write_event E _ _
       _ [RLoc (difference_at d);RVal (V_wide (Semantics.min_int w s))] digit _ _ _ _) _).
  - constructor.
    + intro k. expose_source.
      do 2 (eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
      eapply (seen_pass_part ask_event write_event); [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|apply (seen_resting ask_event write_event)].
    + constructor; [|constructor]. intro k. expose_source.
      refine (seen_passage_join ask_event write_event E [] _ _ [] _
        (minimum_observed ask_event write_event E (State N (S (S d))) _ _ _ Read Width _ _) _).
      cbn [ends]. expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _
        (proj2 (NativeKernelLinear.wide_in_kind (Semantics.min_int w s)) ltac:(unfold fits_wide;lia))).
      apply (seen_resting ask_event write_event).
  - expose_source. eapply (seen_pass_peek ask_event write_event); [exact Stored|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma lower_reads : forall E M d a p ty w s rows x ret K fields,
  let N := held_sub d rows x M in
  NativeCxxLogic.below d M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  recording E [] (Running (below_entry a p ty (successful rows x)) (Caller ret::K) (State M d))
    (Running (lower_call a p ty d w s) (result_stack d ret K) (State N (S (S d)))).
Proof. intros * Low Get Ty Width.
  exact (recorded_client _ _ _ _ (lower_entries E M d a p ty w s rows x ret K fields Low Get Ty Width)). Qed.

Lemma limit_lower : forall E M d a p ty w s rows x ret K H g cs,
  let N := held_sub d rows x M in
  NativeCxxLogic.below d M -> lookup a M = Some (Cell g (around H cs)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  passage E [] (Running (below_entry a p ty (successful rows x)) (Caller ret::K) (State M d))
    (Running (lower_call a p ty d w s) (result_stack d ret K) (State N (S (S d)))).
Proof.
  intros * Low Get Ty Width.
  exact (recording_cost _ _ _ _ (lower_reads E M d a p ty w s rows x ret K _ Low
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get) Ty Width)).
Qed.

Definition high_entry r :=
  NativeUnrSource.finish kernel_layout division_kind r (fun c => Leave (Leave (limit_exit c))).
Definition high_amount w s := (Semantics.max_int w s * -1)%Z.
Definition high_call a p w s := Invoke 459 (argument_code a p (RVal (V_wide (high_amount w s)))) high_entry.
Definition upper_clock c := S (S (S (S (S (S (S c)))))).
Definition upper_frame c w s N := factor_memory (S c) (high_amount w s) N.

Lemma limit_higher : forall E N c a p ty d w s K H g cs,
  NativeCxxLogic.below c N -> lookup a N = Some (Cell g (around H cs)) ->
  fetch N ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  passage E [] (Running (lower_entry a p ty d (accepted VUnit)) K (State N c))
    (Running (high_call a p w s) (Automatic (S c)::K) (State (upper_frame c w s N) (upper_clock c))).
Proof.
  intros * Low Get Ty Width.
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low).
  pose proof (Low _ _ Get).
  set (P := factor_memory (S c) 0 N). set (stamp := S (S (S c))).
  set (z := Semantics.max_int w s).
  assert (Stored : lookup a (upper_frame c w s N) = Some (Cell g (around H cs)))
    by (unfold upper_frame,factor_memory;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Get).
  assert (Read : fetch P ty = Some (type_value w s))
    by (unfold P,factor_memory;rewrite NativeCxxLogic.fetch_there by lia;exact Ty).
  assert (Small : NativeCxxLogic.below stamp P).
  { unfold stamp,P,factor_memory. apply NativeCxxLogic.below_cons;
      [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia]. }
  assert (Wide : fits_wide z) by (unfold fits_wide,z; lia).
  assert (Safe : fits_wide (z * -1)) by (unfold fits_wide,z; lia).
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source.
  change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
  apply pass_begin. expose_source.
  apply pass_order. intro digit. cbv beta.
  refine (passage_join E [] _ _ [] _
    (NativeUnrTablePathConvertScope.arguments_in_order E _ _
       _ [RVal (V_wide z);RVal (V_wide (-1));RLoc (at_cell (S c))] digit _ _ _ _) _).
  - constructor.
    + intro k. expose_source.
      refine (passage_join E [] _ _ [] _
        (maximum_passage E (State P stamp) _ _ _ Read Width _ _) _).
      cbn [ends]. expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind (Semantics.max_int w s)) Wide)).
      apply resting.
    + constructor; [intro k;apply resting|]. constructor; [intro k;apply resting|constructor].
  - expose_source.
    refine (passage_join E [] _ _ [] _
      (multiply_width 128 E P stamp (S c) z Small
        (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Wide Safe _ _) _).
    cbn [ends]. unfold P,factor_memory. rewrite NativeUnrTableTree.update_cons_eq.
    expose_source. apply pass_order. intro arg. cbv beta. binary_arguments. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Safe)).
    eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Stored)|reflexivity|apply resting].
Qed.

Lemma limit_neg_error : forall E M n a q ty msg ret K,
  msg <> "" ->
  passage E (diagnostic_cost (S n) msg)
    (Running (below_entry a q ty (diagnostic_value msg)) (Caller ret::K) (State M n))
    (ends ret K (State M (S (S n))) (constraint_failure E (S n) msg)).
Proof.
  intros * Nonempty. destruct msg as [|ch rest]; [contradiction|].
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  error_member "below".
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed (String ch rest)).
  { unfold fetch; cbn [tick born memory next root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  { reflexivity. } { reflexivity. }
  expose_source. apply pass_acquire. cbn [born memory next].
  unfold constraint_failure.
  change (copy_needs (NativeKernelSubtractDiagnostic.malformed (String ch rest)))
    with [Text (String.length (String ch rest))].
  destruct (serve E (S n) 0 [Text (String.length (String ch rest))]).
  - apply pass_drop. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));
      [exact I|intros;reflexivity].
  - expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.

Lemma limit_low_error : forall E M n a q ty d rows z ret K,
  let N := held_sub d rows z M in
  let err := rejected (NativeKernelSubtractDiagnostic.malformed constant_message) in
  passage E [] (Running (lower_entry a q ty d err) (result_stack d ret K) (State N n))
      (Running (ret err) K (State M (S n))).
Proof.
  intros *. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "lower" = false)
    by (vm_compute; reflexivity).
  rewrite Mark. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.

Definition limit_stack c d ret K := Automatic (S c)::result_stack d ret K.
Definition limit_frame c d w s rows z M := upper_frame c w s (held_sub d rows z M).
Definition constraint_outcome (r : ending rv) :=
  match r with
  | Normal v => v = accepted VUnit \/ v = rejected (NativeKernelSubtractDiagnostic.malformed constant_message)
  | Thrown _ => True
  end.

Lemma limit_return : forall E M n c d w s rows z ret K result,
  constraint_outcome result ->
  passage E [] (ends high_entry (limit_stack c d ret K) (State (limit_frame c d w s rows z M) n) result)
    (ends ret K (State M n) result).
Proof.
  intros * Out. destruct result.
  - destruct Out as [->| ->];cbn [ends];expose_source;apply pass_leave;
      expose_source;apply pass_leave;expose_source;step_control;apply resting.
  - apply pass_drop. apply pass_drop.
    refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros;reflexivity].
Qed.
