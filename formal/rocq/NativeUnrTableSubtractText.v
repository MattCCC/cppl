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
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).


Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation charged := NativeUnrTableStack.charged.

Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Definition sub_env p q :=
  [("rhs",LRef (RClass C_Expression) q);("lhs",LRef (RClass C_Expression) p)].
Definition terms_member q := NativeCxxValue.member q F_terms.
Definition terms_expr := EMember (EId "rhs" []) "terms".
Definition sub_body a p q donor := term_iteration a (sub_env p q) donor subtract_kind None.
Definition terms_range a p q :=
  NativeUnrSource.range_from kernel_marks division_scope terms_expr (RLoc (terms_member q)) (sub_body a p q).
Definition after_range := Eval vm_compute in
  match kernel_function 462 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ rest))) => rest
    | _ => SSkip end
  | None => SSkip end.
Definition leave_result c := Leave (then_ (done c) (done CNext)
  (fun u => NativeUnrSource.returned subtract_kind u Return)).
Definition range_ret a p q c :=
  match c with
  | CNext => run_statement subtract_kind None (result_env a (sub_env p q))
      after_range (fun _ => done CNext)
  | _ => done c
  end leave_result.
Definition copied_clock n rs k := if owns_storage (enc_expression rs k) then S n else n.
Definition copy_refusal E n rs k :=
  if owns_storage (enc_expression rs k) then serve E n 0 (copy_needs (enc_expression rs k)) else None.
Definition copy_questions (n : nat) rs k :=
  if owns_storage (enc_expression rs k) then [(n,0,copy_needs (enc_expression rs k))] else [].
Lemma subtract_read : forall E M n p q lhs rhs x y ret K,
  let entry := Invoke 462 [RLoc p;RLoc q] ret in let v := enc_expression lhs x in
  fetch M p = Some v -> fetch M q = Some (enc_expression rhs y) ->
  exists k take,
    direct_recording E [] (Running entry K (State M n)) (Running (Load p k) (Caller ret :: K) (State M n)) /\
    k v = (if owns_storage v then Acquire (copy_needs v) (Begin v take)
           else Begin v take) /\
    forall c, take (at_cell c) = terms_range c p q (range_ret c p q).
Proof.
  intros * Left Right. unfold entry. do 2 eexists. split.
  - nested_call.
    expose_source. eapply (seen_pass_peek ask_event write_event); [exact Left|reflexivity|].
    expose_source. eapply (seen_pass_peek ask_event write_event); [exact Right|reflexivity|].
    expose_source. apply (seen_resting ask_event write_event).
  - split;[|intro c].
    + unfold v. unfold copy at 1. rewrite expression_copies. destruct (owns_storage (enc_expression lhs x)); reflexivity.
    + reflexivity.
Qed.

Lemma subtract_load : forall E M n p q lhs rhs x y ret K,
  let entry := Invoke 462 [RLoc p;RLoc q] ret in let v := enc_expression lhs x in
  fetch M p = Some v -> fetch M q = Some (enc_expression rhs y) ->
  exists k take,
    passage E [] (Running entry K (State M n)) (Running (Load p k) (Caller ret :: K) (State M n)) /\
    k v = (if owns_storage v then Acquire (copy_needs v) (Begin v take)
           else Begin v take) /\
    forall c, take (at_cell c) = terms_range c p q (range_ret c p q).
Proof.
  intros * Left Right.
  destruct (subtract_read E M n p q lhs rhs x y ret K Left Right) as (k & take & Start & Loaded & Ready).
  exists k,take. split;[exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Start))|now split].
Qed.

Lemma begin_subtract : forall E M n p q lhs rhs x y ret K,
  let c := copied_clock n lhs x in let entry := Invoke 462 [RLoc p;RLoc q] ret in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  passage E (copy_questions n lhs x) (Running entry K (State M n))
    (match copy_refusal E n lhs x with
     | Some e => Unwound e (Caller ret :: K) (State M c)
     | None => Running (terms_range c p q (range_ret c p q)) (Automatic c :: Caller ret :: K)
                       (State (working c M 0 lhs x) (S c))
     end).
Proof.
  intros * Left Right.
  destruct (subtract_load E M n p q lhs rhs x y ret K Left Right) as (k & take & Start & Loaded & Ready).
  refine (passage_join E [] _ _ _ _ Start _).
  eapply pass_load; [exact Left|reflexivity|reflexivity|]. rewrite Loaded.
  unfold c,copied_clock,copy_refusal,copy_questions.
  destruct (owns_storage (enc_expression lhs x)).
  - apply pass_acquire. cbn [next]. destruct (serve E n 0 _); [apply resting|].
    expose_source. apply pass_begin. rewrite Ready. apply resting.
  - expose_source. apply pass_begin. rewrite Ready. apply resting.
Qed.

Definition constant_field p := NativeCxxValue.member p F_constant.
Definition constant_message := "an arithmetic constant overflows the core's integers".
Definition successful rs k :=
  RVal (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs k)).
Definition final_result E n rs x y :=
  if fits x y then Normal (successful rs (x-y))
  else match serve E (S (S (S n))) 0 [Text (String.length constant_message)] with
       | Some err => Thrown err
       | None => Normal (diagnostic_value constant_message)
       end.
Definition final_cost (n : nat) x y :=
  if fits x y then [] else [(S (S (S n)),0,[Text (String.length constant_message)])].
Definition final_clock E n x y :=
  if fits x y then S (S (S n))
  else NativeUnrTablePathRepeat.diagnostic_clock E (S (S (S n))) constant_message.

Local Ltac unwind_call :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].

(* Destruction of the local occurs both at a normal return and while
   unwinding. The return by name uses the captured move entry. *)
Lemma subtraction_exit : forall E M n a p q g rs x y ret K,
  let N := working a M g rs x in
  NativeCxxLogic.below n N ->
  fetch N (constant_field q) = Some (V_wide y) -> fits_wide y ->
  let start := Running (range_ret a p q CNext) (Automatic a :: Caller ret :: K) (State N n) in
  if fits x y then exists k,
    passage E [] start (Running (Invoke 129 [RMove (at_cell a)] k)
      (Automatic a :: Caller ret :: K) (State (working a M g rs (x-y)) (S (S (S n))))) /\
    k (RVal (enc_expression rs (x-y))) = Leave (Return (successful rs (x-y)))
  else passage E (final_cost n x y) start
    (ends ret K (State M (final_clock E n x y)) (final_result E n rs x y)).
Proof.
  intros * Low Right Fit start. unfold start.
  pose proof (NativeCxxLogic.fetch_here a g (enc_expression rs x) [] M) as Root.
  assert (Read : fetch N (constant_field (at_cell a)) = Some (V_wide x)).
  { exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Root eq_refl). }
  assert (Put : assign false N (constant_field (at_cell a)) (V_wide (converted x y)) =
     Some (working a M g rs (converted x y))).
  { apply NativeCxxLogic.assign_here. reflexivity. }
  pose proof (wide_reference E N (S n) (constant_field (at_cell a)) (enc_expression rs x) x (RVal (V_wide y)) y _
    (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root eq_refl Read eq_refl Fit Put) as Sub.
  destruct (fits x y) eqn:Ok.
  1: eexists; split.
  3: unfold final_cost,final_clock,final_result; rewrite Ok.
  all: lazymatch goal with
    | |- _ = _ => idtac
    | _ =>
      expose_source; apply pass_order; intro digit; cbv beta; binary_arguments;
      expose_source; eapply pass_load; [exact Right|reflexivity|reflexivity|];
      expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Fit));
      lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 427%positive end;
      eapply (passage_join _ [] _ _ _ _ (Sub _ _)); cbn [ends]
    end.
  - rewrite (NativeCxxInteger.convert_in_kind _ _ Ok).
    assert (Move : NativeUnrMarks.given_here kernel_marks division_scope "result" = true)
      by (vm_compute; reflexivity).
    assert (Give : NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Gives [true] = Some 129%positive)
      by (vm_compute; reflexivity).
    expose_source.
    lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [NativeUnrMarks.given_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Move, Give. expose_source. apply resting.
  - reflexivity.
  - expose_source. apply pass_acquire. cbn [next].
    unfold NativeUnrTablePathRepeat.diagnostic_clock.
    change "an arithmetic constant overflows the core's integers" with constant_message.
    destruct (serve E (S (S (S n))) 0 [Text (String.length constant_message)]).
    + apply pass_drop. unwind_call.
    + expose_source. eapply (passage_join _ [] _ _ _ _
        (NativeUnrTablePathRepeat.report_reply E constant_message _ _ _ _)).
      expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.

Lemma end_subtract : forall E M n a p q g rs x y ret K,
  let N := working a M g rs x in
  NativeCxxLogic.below n N ->
  fetch N (constant_field q) = Some (V_wide y) -> fits_wide y ->
  passage E (final_cost n x y) (Running (range_ret a p q CNext)
    (Automatic a :: Caller ret :: K) (State N n))
    (ends ret K (State M (final_clock E n x y)) (final_result E n rs x y)).
Proof.
  intros * Low Right Fit.
  pose proof (subtraction_exit E M n a p q g rs x y ret K Low Right Fit) as Exit.
  destruct (fits x y) eqn:Ok in Exit; [|exact Exit].
  destruct Exit as (k & Give & Back).
  unfold final_cost,final_clock,final_result. rewrite Ok.
  refine (passage_join E [] _ _ [] _ Give _).
  assert (Mark : NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Gives [true] = Some 129%positive)
    by (vm_compute; reflexivity).
  apply pass_invoke; [vm_compute; reflexivity|].
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Mark)).
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. step_control. rewrite Back. apply pass_leave. step_control. apply resting.
Qed.

Definition last_result E n rs x y (r : ending control) : ending rv :=
  match r with
  | Normal CNext => final_result E n rs x y
  | Normal _ => Normal (diagnostic_value overflow_text)
  | Thrown e => Thrown e
  end.
Definition last_cost (n : nat) x y (r : ending control) :=
  match r with Normal CNext => final_cost n x y | _ => [] end.
Definition last_clock E n x y (r : ending control) :=
  match r with Normal CNext => final_clock E n x y | _ => n end.

Definition outcome_for rs x y (r : ending rv) :=
  match r with
  | Thrown _ => True
  | Normal v =>
      (fits_wide (x-y) /\ v = successful rs (x-y)) \/
      v = diagnostic_value overflow_text \/
      (fits x y = false /\ v = diagnostic_value constant_message)
  end.

Lemma last_charge : forall E n rs x y r es more,
  step_result r -> charged E r (requests es) -> requests more = last_cost n x y r ->
  let out := last_result E n rs x y r in
  charged E out (requests (es ++ more)) /\ outcome_for rs x y out.
Proof.
  intros * Step Paid Bill.
  destruct r as [ctl|err].
  2: { split; [|exact I]. intros e Eq Storage. injection Eq as <-.
       destruct (Paid _ eq_refl Storage) as (n' & j & ask & Told & Rejected).
       exists n',j,ask. split; [unfold requests; rewrite flat_map_app; now apply in_or_app; left|exact Rejected]. }
  destruct ctl; try contradiction.
  2: { split; [intros e Bad; discriminate|right; now left]. }
  cbn [last_result last_cost] in *. unfold final_result. unfold final_cost in Bill.
  destruct (fits x y) eqn:Ok.
  - split; [intros e Bad; discriminate|left; split; [apply NativeKernelLinear.wide_in_kind; exact Ok|reflexivity]].
  - destruct (serve E (S (S (S n))) 0 [Text (String.length constant_message)]) as [e|] eqn:Denied.
    + split; [|exact I]. apply paid_tail. rewrite Bill. intros err Eq _. injection Eq as <-.
      do 3 eexists. split; [left; reflexivity|exact Denied].
    + split; [intros e Bad; discriminate|right; right; now split].
Qed.

Definition result_stack a ret K := Automatic a :: Caller ret :: K.
Lemma after_turns : forall i u sigma own h M a g rs n x y p q ret K origin es r,
  let N := working a M g rs x in let F := result_stack a ret K in
  let before := step_client i sigma own h (range_ret a p q) F r in
  let src := (sigma,step_finish (range_ret a p q) F (State N n) r) in
  let out := last_result (actual i) n rs x y r in
  let f := last_clock (actual i) n x y r in
  step_result r -> fetch N (constant_field q) = Some (V_wide y) -> fits_wide y ->
  through_call i origin (table_reply i u) es src -> client_at i before src ->
  exists more events final,
    let target := (sigma,ends ret K (State M f) out) in
    let ready := response_point (actual i) sigma own final ret K out 0 in
    requests more = last_cost n x y r /\ requests events = last_cost n x y r /\
    host_walk before events ready /\
    through_call i origin (table_reply i u) (es ++ more) target /\ client_at i ready target.
Proof.
  intros * Step Right Fit Trace At.
  destruct r as [ctl|err].
  2: { eapply (response_progress i origin es u sigma own h ret F N n (Thrown err) ret K
          (State M n) (Thrown err) [] Trace At).
       cbn [ends snd]. apply pass_drop. unwind_call. }
  destruct ctl; try contradiction.
  - pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
    exact (client_progress i origin es u sigma own h (range_ret a p q CNext) F N n ret K
      (State M f) out (final_cost n x y) Trace At (end_subtract _ _ _ _ _ _ _ _ _ _ _ _ Low Right Fit)).
  - cbn [step_result] in Step. subst.
    eapply (client_progress i origin es u sigma own h
      (range_ret a p q (CReturn (diagnostic_value overflow_text))) F N n ret K (State M n)
      (Normal (diagnostic_value overflow_text)) [] Trace At).
    cbn [snd]. expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.
