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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Definition scale_terms := EMember (EId "expression" []) "terms".
Definition scale_range p q :=
  NativeUnrSource.range_from kernel_marks division_scope scale_terms (RLoc (terms_member q)) (scale_body (S p) p q).
Definition scale_tail := Eval vm_compute in
  match kernel_function 454 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ rest))) => rest
    | _ => SSkip end
  | None => SSkip end.
Definition leave_scale_result c := Leave (then_ (done c) (done CNext)
  (fun u => NativeUnrSource.returned subtract_kind u (fun r => Leave (Return r)))).
Definition scale_ret p q c :=
  match c with
  | CNext => run_statement subtract_kind None (result_env (S p) (scale_env p q))
      scale_tail (fun _ => done CNext)
  | _ => done c
  end leave_scale_result.
Definition factor_memory (p : nat) y M := (p,Cell 0 (V_wide y)) :: M.
Definition scale_stack p ret K := Automatic (S p) :: Automatic p :: Caller ret :: K.

Lemma begin_scale : forall E M n q rhs x arg kind y ret K,
  let N := working (S n) (factor_memory n y M) 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  passage E [] (Running (Invoke 454 [RLoc q;arg] ret) K (State M n))
    (Running (scale_range n q (scale_ret n q)) (scale_stack n ret K) (State N (S (S n)))).
Proof.
  intros * Get Arg Y.
  refine (passage_join E [] _ (Running (Begin (V_wide y) _) _ (State M n)) _ _ _ _).
  - destruct arg as [v|p|p]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction].
    all: nested_call; expose_source; eapply pass_peek; [exact Get|reflexivity|]; expose_source.
    2: eapply pass_load; [exact Arg|reflexivity|reflexivity|expose_source].
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y));
      apply resting.
  - apply pass_begin. expose_source. apply pass_begin.
    assert (NoClass : NativeUnrSource.constructed_class kernel_marks (TyName "Expression" []) INone = None)
      by (vm_compute; reflexivity).
    assert (NoDtor : destructor kernel_tables (RClass C_Expression) = None) by (vm_compute; reflexivity).
    rewrite NoClass, NoDtor. expose_source. apply resting.
Qed.

Local Ltac unwind_call :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].

(* The result code and the diagnostics at the end of the range are
   common to both arithmetic methods. The product has two by-value
   parameters, accounting for an additional increment of the clock. *)
Lemma end_scale : forall E M n p q g rs x y ret K,
  let N := working (S p) (factor_memory p y M) g rs 0 in
  NativeCxxLogic.below n N ->
  fetch N (constant_field q) = Some (V_wide x) -> fits_wide x -> fits_wide y ->
  passage E (final_cost (S n) (x*y) 0) (Running (scale_ret p q CNext)
    (scale_stack p ret K) (State N n))
    (ends ret K (State M (final_clock E (S n) (x*y) 0)) (final_result E (S n) rs (x*y) 0)).
Proof.
  intros * Low Read X Y.
  set (out := constant_field (at_cell (S p))).
  pose proof (NativeCxxLogic.fetch_here (S p) g (enc_expression rs 0) [] (factor_memory p y M)) as Root.
  assert (Old : fetch N out = Some (V_wide 0)).
  { exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Root eq_refl). }
  assert (Factor : fetch N (at_cell p) = Some (V_wide y)).
  { unfold N,working. rewrite NativeCxxLogic.fetch_there by (change (p <> S p); lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Put : assign false N out (V_wide (NativeCxxInteger.convert (KI 128) (x*y))) =
      Some (working (S p) (factor_memory p y M) g rs (NativeCxxInteger.convert (KI 128) (x*y)))).
  { apply NativeCxxLogic.assign_here. reflexivity. }
  expose_source. eapply (product_order (constant_field q) (at_cell p) out x y).
  { intro; reflexivity. } { intro; reflexivity. } { intro; reflexivity. }
  { exact Read. } { exact Factor. } { exact X. } { exact Y. }
  expose_source.
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 425%positive end.
  pose proof (multiply_reference E N (S n) out (enc_expression rs 0) 0 x y _
    (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root eq_refl Old X Y Put) as Mul.
  eapply (passage_join _ [] _ _ _ _ (Mul _ _)).
  cbn [ends]. unfold final_cost,final_clock,final_result. rewrite Z.sub_0_r.
  destruct (fits (x*y)) eqn:Ok.
  - rewrite (NativeCxxInteger.convert_in_kind _ _ Ok).
    assert (Move : NativeUnrMarks.given_here kernel_marks division_scope "result" = true)
      by (vm_compute; reflexivity).
    assert (Give : NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Gives [true] = Some 129%positive)
      by (vm_compute; reflexivity).
    expose_source.
    lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [NativeUnrMarks.given_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Move, Give. expose_source. apply pass_invoke; [vm_compute; reflexivity|].
    rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Give)).
    expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. step_control. expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
  - expose_source. apply pass_acquire. cbn [next].
    unfold diagnostic_clock.
    change "an arithmetic constant overflows the core's integers" with constant_message.
    destruct (serve E (S (S (S (S n)))) 0 [Text (String.length constant_message)]).
    + apply pass_drop. apply pass_drop. unwind_call.
    + expose_source. eapply (passage_join _ [] _ _ _ _
        (NativeUnrTablePathRepeat.report_reply E constant_message _ _ _ _)).
      expose_source. apply pass_leave. expose_source. apply pass_leave.
      expose_source. step_control. apply resting.
Qed.

Definition closing_clock n (r : ending control) :=
  match r with Normal CNext => S n | _ => n end.

Lemma after_scaling : forall i u sigma own h M p g rs n x y q ret K origin es r,
  let N := working (S p) (factor_memory p y M) g rs 0 in let F := scale_stack p ret K in
  let before := step_client i sigma own h (scale_ret p q) F r in
  let src := (sigma,step_finish (scale_ret p q) F (State N n) r) in
  let d := closing_clock n r in
  let out := last_result (actual i) d rs (x*y) 0 r in
  let f := last_clock (actual i) d (x*y) 0 r in
  step_result r -> fetch N (constant_field q) = Some (V_wide x) -> fits_wide x -> fits_wide y ->
  through_call i origin (table_reply i u) es src -> client_at i before src ->
  exists more events final,
    let target := (sigma,ends ret K (State M f) out) in
    let ready := response_point (actual i) sigma own final ret K out 0 in
    requests more = last_cost d (x*y) 0 r /\ requests events = last_cost d (x*y) 0 r /\
    walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP before events ready /\
    through_call i origin (table_reply i u) (es ++ more) target /\ client_at i ready target.
Proof.
  intros * Step Read X Y Trace At.
  destruct r as [ctl|err].
  2: { eapply (response_progress i origin es u sigma own h ret F N n (Thrown err) ret K
          (State M n) (Thrown err) [] Trace At).
       cbn [ends snd]. apply pass_drop. apply pass_drop. unwind_call. }
  destruct ctl; try contradiction.
  - pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
    exact (client_progress i origin es u sigma own h (scale_ret p q CNext) F N n ret K
      (State M f) out (final_cost (S n) (x*y) 0) Trace At (end_scale _ _ _ _ _ _ _ _ _ _ _ Low Read X Y)).
  - cbn [step_result] in Step. subst.
    eapply (client_progress i origin es u sigma own h
      (scale_ret p q (CReturn (diagnostic_value overflow_text))) F N n ret K (State M n)
      (Normal (diagnostic_value overflow_text)) [] Trace At).
    cbn [snd]. expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.
