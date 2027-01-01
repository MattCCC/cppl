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


Definition constrain_env a q n :=
  [("extra",LObj (RInt (KI 128)) (at_cell n));("expression",LRef (RClass C_Expression) q);
   ("this",LRef RAny (at_cell a))].
Definition constrain_tail := Eval vm_compute in
  match kernel_function 459 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition constrain_resume a q n (done_with : rv -> command) r :=
  let env := constrain_env a q n in
  let init := IEq (ECall (EFunction 463) [EId "expression" []; EId "extra" []]) in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env) RAny init in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun p => run_statement division_kind None (("constraint",LObj ty p)::env) constrain_tail (fun _ => done CNext))
      (fun c => then_ (done c) (done CNext)
         (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (done_with x))))).

Definition constrain_after a q n := constrain_resume a q n Return.

Lemma constrain_entries : forall E M n a q rows x arg kind y ret K,
  let N := factor_memory n y M in
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  direct_recording E [] (Running (Invoke 459 (argument_code a q arg) ret) K (State M n))
    (Running (Invoke 463 [RLoc q;RVal (V_wide y)] (constrain_after a q n))
      (result_stack n ret K) (State N (S (S n)))).
Proof.
  intros * Get Arg Wide.
  refine (seen_passage_join ask_event write_event E [] _ (Running (Begin (V_wide y) _) _ (State M n)) _ _ _ _).
  - destruct arg as [v|loc|loc]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction].
    all: nested_call; expose_source; eapply (seen_pass_peek ask_event write_event); [exact Get|reflexivity|]; expose_source.
    2: eapply (seen_pass_load ask_event write_event); [exact Arg|reflexivity|reflexivity|expose_source].
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Wide));
      apply (seen_resting ask_event write_event).
  - apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_pass_order ask_event write_event). intro digit. cbv beta. binary_arguments. expose_source.
    eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Wide)).
    apply (seen_resting ask_event write_event).
Qed.

Lemma constrain_reads : forall E M n a q rows x arg kind y ret K,
  let N := factor_memory n y M in
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  recording E [] (Running (Invoke 459 (argument_code a q arg) ret) K (State M n))
    (Running (Invoke 463 [RLoc q;RVal (V_wide y)] (constrain_after a q n))
      (result_stack n ret K) (State N (S (S n)))).
Proof. intros * Get Arg Wide. exact (recorded_client _ _ _ _ (constrain_entries _ _ _ _ _ _ _ _ _ _ _ _ Get Arg Wide)). Qed.

Lemma constrain_start_integer : forall E M n a q rows x arg kind y ret K,
  let N := factor_memory n y M in
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  passage E [] (Running (Invoke 459 (argument_code a q arg) ret) K (State M n))
    (Running (Invoke 463 [RLoc q;RVal (V_wide y)] (constrain_after a q n))
      (result_stack n ret K) (State N (S (S n)))).
Proof.
  intros * Get Arg Wide.
  exact (recording_cost _ _ _ _ (constrain_reads E M n a q rows x arg kind y ret K Get Arg Wide)).
Qed.

Lemma constrain_start : forall E M n a q rows x arg y ret K,
  let N := factor_memory n y M in
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
  passage E [] (Running (Invoke 459 (argument_code a q arg) ret) K (State M n))
    (Running (Invoke 463 [RLoc q;RVal (V_wide y)] (constrain_after a q n))
      (result_stack n ret K) (State N (S (S n)))).
Proof. intros *. exact (constrain_start_integer E M n a q rows x arg (KI 128) y ret K). Qed.

Definition constraint_heap E M a g H cs v d :=
  match serve E (S d) 0 (insert_constraint cs) with
  | Some _ => M
  | None => update a (Cell (S g) (around H (cs ++ [v]))) M
  end.
Definition pushed_constraint E cs d :=
  match serve E (S d) 0 (insert_constraint cs) with
  | Some e => Thrown e
  | None => Normal (accepted VUnit)
  end.

Definition constraint_events E a cs v d :=
  RequestAt (S d) 0 (insert_constraint cs) ::
  match serve E (S d) 0 (insert_constraint cs) with
  | Some _ => []
  | None => [ChangeCell false (extend 0 (at_cell d) PSome) VMoved;
             ChangeCell true (NativeCxxValue.member (NativeCxxValue.member (at_cell a) F_system_) F_constraints)
               (VVec (RClass C_LinearConstraint) (cs ++ [v]))]
  end.

Lemma constraint_price : forall E a cs v d,
  requests (constraint_events E a cs v d) = [(S d,0,insert_constraint cs)].
Proof. intros. unfold constraint_events. destruct (serve E (S d) 0 (insert_constraint cs));reflexivity. Qed.

Lemma insert_events : forall E M n a q y g H cs rows z d ret K,
  let N := factor_memory n y M in let v := constraint_value rows z in
  let L := constraint_heap E M a g H cs v d in
  a < n -> a < d -> lookup a M = Some (Cell g (around H cs)) ->
  direct_recording E (constraint_events E a cs v d)
    (ends (constrain_resume a q n ret) (Automatic n :: K) (State N d) (constraint_reply true v))
    (ends ret K (State L (S (S d))) (pushed_constraint E cs d)).
Proof.
  intros * Early Before Old.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) as Get.
  pose proof (NativeCxxLogic.fetch_member _ _ F_system_ _ _ Get eq_refl) as System.
  pose proof (NativeCxxLogic.fetch_member _ _ F_constraints _ _ System eq_refl) as Vector.
  unfold N,factor_memory. cbn [ends constraint_reply]. expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event).
  - cbn [born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia).
    exact System.
  - reflexivity.
  - expose_source.
    do 2 (eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    eapply (seen_pass_part ask_event write_event); [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
    assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EMember (EId "system_" []) "constraints") = false) by (vm_compute; reflexivity).
    rewrite Mark. expose_source.
    eapply (seen_pass_inside_load ask_event write_event) with (v:= VVec (RClass C_LinearConstraint) cs).
    + cbn [born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia).
      exact Vector.
    + reflexivity.
    + discriminate.
    + expose_source. unfold constraint_events. refine (seen_pass_acquire ask_event write_event E _ _ _ _ _ _ _). cbn [born memory next].
      unfold L,constraint_heap,pushed_constraint.
      change [Append (RClass C_LinearConstraint) (S (List.length cs))] with (insert_constraint cs).
      destruct (serve E (S d) 0 (insert_constraint cs)) as [err|].
      * apply (seen_pass_drop ask_event write_event). apply (seen_pass_drop ask_event write_event). apply (seen_resting ask_event write_event).
      * expose_source.
        eapply (seen_pass_load ask_event write_event) with (v:=v);
          [unfold fetch; cbn [tick born memory next root extend at_cell];
            rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|expose_source].
        eapply (seen_pass_write ask_event write_event _ _ _ _ _ _ _ _ _ [_]); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|
          unfold assign; cbn [tick born memory next root extend at_cell];
            rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|].
        rewrite NativeUnrTableTree.update_cons_eq. expose_source.
        eapply (seen_pass_write ask_event write_event _ _ _ _ _ _ _ _ _ []);
          [cbn [memory]; rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia);exact Get
          |reflexivity|unfold assign; cbn [tick born memory next root member at_cell];
             rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia; rewrite Old; reflexivity|].
        rewrite !NativeUnrTableTree.update_cons_ne by lia.
        expose_source. apply (seen_pass_leave ask_event write_event). expose_source. apply (seen_pass_leave ask_event write_event).
        apply (seen_resting ask_event write_event).
Qed.

Lemma push_events : forall E M n a q y g H cs rows z d ret K,
  let N := factor_memory n y M in let v := constraint_value rows z in
  let L := constraint_heap E M a g H cs v d in
  a < n -> a < d -> lookup a M = Some (Cell g (around H cs)) ->
  direct_recording E (constraint_events E a cs v d)
    (ends (constrain_after a q n) (result_stack n ret K) (State N d) (constraint_reply true v))
    (ends ret K (State L (S (S d))) (pushed_constraint E cs d)).
Proof.
  intros * Early Before Old.
  pose proof (insert_events E M n a q y g H cs rows z d Return (Caller ret::K)
    Early Before Old) as Push.
  rewrite <- (app_nil_r (constraint_events _ _ _ _ _)).
  refine (seen_passage_join ask_event write_event E _ _ _ [] _ Push _).
  unfold pushed_constraint. destruct (serve E (S d) 0 (insert_constraint cs)).
  - cbn [ends]. refine (seen_crossing ask_event write_event _ _ (Action Unwind) _ _ [] _ _ ((seen_resting ask_event write_event) _ _)); [exact I|intros; reflexivity].
  - cbn [ends]. step_control. apply (seen_resting ask_event write_event).
Qed.

Lemma constrain_insert : forall E M n a q y g H cs rows z d ret K,
  let N := factor_memory n y M in let v := constraint_value rows z in
  let L := constraint_heap E M a g H cs v d in
  a < n -> a < d -> lookup a M = Some (Cell g (around H cs)) ->
  passage E [(S d,0,insert_constraint cs)]
    (ends (constrain_resume a q n ret) (Automatic n :: K) (State N d) (constraint_reply true v))
    (ends ret K (State L (S (S d))) (pushed_constraint E cs d)).
Proof.
  intros * Early Before Old.
  rewrite <- (constraint_price E a cs v d).
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _
    (insert_events E M n a q y g H cs rows z d ret K Early Before Old))).
Qed.

Lemma constrain_push : forall E M n a q y g H cs rows z d ret K,
  let N := factor_memory n y M in let v := constraint_value rows z in
  let L := constraint_heap E M a g H cs v d in
  a < n -> a < d -> lookup a M = Some (Cell g (around H cs)) ->
  passage E [(S d,0,insert_constraint cs)]
    (ends (constrain_after a q n) (result_stack n ret K) (State N d) (constraint_reply true v))
    (ends ret K (State L (S (S d))) (pushed_constraint E cs d)).
Proof.
  intros * Early Before Old.
  rewrite <- (constraint_price E a cs v d).
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _
    (push_events E M n a q y g H cs rows z d ret K Early Before Old))).
Qed.

Definition constraint_failure E n msg :=
  match serve E n 0 [Text (String.length msg)] with
  | Some err => Thrown err
  | None => Normal (rejected (NativeKernelSubtractDiagnostic.malformed msg))
  end.

Lemma constrain_error : forall E M n a q y d ret K,
  let N := factor_memory n y M in let msg := constant_message in
  passage E (diagnostic_cost (S d) msg)
    (ends (constrain_after a q n) (result_stack n ret K) (State N d)
      (constraint_reply false (NativeKernelSubtractDiagnostic.malformed msg)))
    (ends ret K (State M (S (S d))) (constraint_failure E (S d) msg)).
Proof.
  intros *. cbn [ends constraint_reply]. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  error_member "constraint".
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed msg).
  { unfold fetch; cbn [tick born memory next root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  { reflexivity. } { reflexivity. }
  expose_source. apply pass_acquire. cbn [born memory next].
  unfold constraint_failure.
  change (copy_needs (NativeKernelSubtractDiagnostic.malformed msg)) with [Text (String.length msg)].
  destruct (serve E (S d) 0 [Text (String.length msg)]).
  - apply pass_drop. apply linear_throw.
  - expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Definition constraint_recorded a M g H cs rows z N (result : ending rv) :=
  match result with
  | Normal v =>
      (v = accepted VUnit /\ fits_wide z /\ fits_size (S (List.length cs)) /\
       N = update a (Cell (S g) (around H (cs ++ [constraint_value rows z]))) M) \/
      (v = rejected (NativeKernelSubtractDiagnostic.malformed constant_message) /\ N = M)
  | Thrown _ => N = M
  end.

Local Ltac paid_last Claim :=
  intros ex Eq Err; injection Eq as <-; do 3 eexists;
  split; [apply in_or_app; right; now left|exact Claim].

Lemma constrain_paths : forall E M n a q y g H cs rows z d ret K prior cost,
  let N := factor_memory n y M in
  a < n -> n <= d -> lookup a M = Some (Cell g (around H cs)) ->
  finish_answer rows z prior -> charged E prior cost ->
  exists L f r price,
    n <= f /\ constraint_recorded a M g H cs rows z L r /\ charged E r (cost ++ price) /\
    (forall e, r = Thrown e -> prior = Thrown e \/ NativeCxxLogic.only_allocation e) /\
    passage E price
      (ends (constrain_after a q n) (result_stack n ret K) (State N d) prior)
      (ends ret K (State L f) r) /\
    (forall x, prior = Normal x -> NativeCxxInteger.in_kind (KI 128) z = true ->
      direct_recording E (constraint_events E a cs (constraint_value rows z) d)
        (ends (constrain_after a q n) (result_stack n ret K) (State N d) prior)
        (ends ret K (State L f) r)).
Proof.
  intros * Early Time Get Answer Paid. destruct prior as [v|e].
  - cbn [finish_answer] in Answer.
    destruct (NativeCxxInteger.in_kind (KI 128) z) eqn:OK.
    + change (Normal v = constraint_reply true (constraint_value rows z)) in Answer.
      rewrite Answer.
      eexists _,(S (S d)),_,_. split; [lia|]. split; [|split; [|split;[|split;[exact
        (constrain_push E M n a q y g H cs rows z d ret K Early (Nat.lt_le_trans _ _ _ Early Time) Get)
        |intros;exact (push_events E M n a q y g H cs rows z d ret K Early (Nat.lt_le_trans _ _ _ Early Time) Get)]]]].
      * unfold constraint_heap,pushed_constraint. destruct (serve E (S d) 0 (insert_constraint cs)) eqn:Issued;
          [reflexivity|left;split;[reflexivity|]].
        split; [exact (proj1 (NativeKernelLinear.wide_in_kind _) OK)|]. split; [|reflexivity].
        pose proof (Forall_inv (serve_held _ _ _ _ Issued)) as Valid.
        pose proof (existing_distance _ _ _ Valid) as Length.
        change (Z.of_nat (S (List.length cs)) <= 2^63-1)%Z in Length. unfold fits_size. lia.
      * unfold pushed_constraint. destruct (serve E (S d) 0 (insert_constraint cs)) eqn:Failed;
          [paid_last Failed|intros e Bad;discriminate Bad].
      * unfold pushed_constraint. destruct (serve E (S d) 0 (insert_constraint cs)) eqn:Failed;
          intros ex Eq; [injection Eq as <-;right;exact (serve_kind _ _ _ _ _ Failed)|discriminate].
    + change (Normal v = constraint_reply false (NativeKernelSubtractDiagnostic.malformed constant_message)) in Answer.
      rewrite Answer.
      eexists M,(S (S d)),_,_. split; [lia|]. split; [|split; [|split;[|split;[exact
        (constrain_error E M n a q y d ret K)|intros x0 _ Impossible;congruence]]]].
      * unfold constraint_failure. destruct (serve E (S d) 0 _); [reflexivity|right;now split].
      * unfold constraint_failure. destruct (serve E (S d) 0 _) eqn:Failed;
          [paid_last Failed|intros e Bad;discriminate Bad].
      * unfold constraint_failure. destruct (serve E (S d) 0 _) eqn:Failed;
          intros ex Eq; [injection Eq as <-;right;exact (serve_kind _ _ _ _ _ Failed)|discriminate].
  - exists M,d,(Thrown e),[]. split; [exact Time|]. split; [reflexivity|].
    split; [now rewrite app_nil_r|]. split;[intros err Same;now left|split;[apply linear_throw|intros;discriminate]].
Qed.

Lemma constrain_close : forall E M n a q y g H cs rows z d ret K prior cost,
  let N := factor_memory n y M in
  a < n -> n <= d -> lookup a M = Some (Cell g (around H cs)) ->
  finish_answer rows z prior -> charged E prior cost ->
  exists L f r price,
    n <= f /\ constraint_recorded a M g H cs rows z L r /\ charged E r (cost ++ price) /\
    (forall e, r = Thrown e -> prior = Thrown e \/ NativeCxxLogic.only_allocation e) /\
    passage E price
      (ends (constrain_after a q n) (result_stack n ret K) (State N d) prior)
      (ends ret K (State L f) r).
Proof.
  intros * Early Time Get Answer Paid.
  destruct (constrain_paths E M n a q y g H cs rows z d ret K prior cost Early Time Get Answer Paid)
    as (L & f & r & price & Later & Post & Price & Kind & Leave & _).
  exists L,f,r,price. exact (conj Later (conj Post (conj Price (conj Kind Leave)))).
Qed.

(* Both uses of #459 in bound observe the complete #463 iteration.
   The only possible change to the caller's store is an append of the
   constraint returned by that iteration. *)
Theorem constrain_invoked_integer : forall i u sigma own h K M n a q rows x arg kind y ret D donor g H cs,
  let cmd := Invoke 459 (argument_code a q arg) ret in
  let origin := (sigma,Running cmd K (State M n)) in let initial := at_host i sigma own h cmd K in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  holds_terms (memory (blocks D)) donor rows ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  exists L f r es events final,
    let target := (sigma,ends ret K (State L f) r) in
    let finish := response_point (actual i) sigma own final ret K r 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) r (requests es) /\ n <= f /\
    constraint_recorded a M g H cs (kept_pairs rows) (x+y)%Z L r.
Proof.
  intros * Get Read Extra Held Small X Y At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (Low _ _ Get) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Q.
  set (N := factor_memory n y M).
  assert (Read1 : fetch N q = Some (enc_expression rows x)).
  { unfold N,factor_memory. now rewrite NativeCxxLogic.fetch_there by lia. }
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (constrain_start_integer (actual i) M n a q rows x arg kind y ret K Read Extra Y) h At)
    as (pre & out & front & First & No & Free & Begin & Link).
  destruct (finish_invoked i u sigma own front (result_stack n ret K) N (S (S n)) q rows x
    (RVal (V_wide y)) (KI 128) y (constrain_after a q n) D donor Read1 eq_refl Held Small X Y Link)
    as (es & events & saved & last & Path & Keeps & Same & Costs & Through & Ready &
        Charge & Answer & New & Terms).
  remember (finish_plan (actual i) (S (S (S (S n)))) [] rows (x+y)) as plan eqn:Plan.
  destruct plan as (cost & d & prior).
  cbn [fst snd] in Through,Ready,Charge,Answer.
  assert (Time : S (S n) <= d).
  { destruct prior; refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate Bad. }
  destruct (constrain_close (actual i) M n a q y g H cs (kept_pairs rows) (x+y) d ret K
    prior (requests es) Early ltac:(lia) Get Answer Charge)
    as (L & f & r & price & Later & Post & Paid & _ & Leave).
  destruct (response_progress i _ es u sigma own saved (constrain_after a q n) (result_stack n ret K)
      N d prior ret K (State L f) r price Through Ready Leave)
    as (more & tail & final & Priced & Cost & Walk & Trace & Linked).
  exists L,f,r,(pre ++ es ++ more),(out ++ events ++ tail),final.
  split; [eapply physical_join; [exact First|eapply physical_join; [exact Path|now apply physical_client]]|].
  split; [unfold requests in *;now rewrite !flat_map_app,No,Free,Same,Cost,Priced|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Begin)|exact (proj1 Trace)]|].
    destruct r;intros [Bad|Bad];discriminate Bad. }
  split; [exact Linked|]. split; [|exact (conj Later Post)].
  apply paid_tail. unfold requests in *. now rewrite flat_map_app,Priced.
Qed.

Theorem constrain_invoked : forall i u sigma own h K M n a q rows x arg y ret D donor g H cs,
  let cmd := Invoke 459 (argument_code a q arg) ret in
  let origin := (sigma,Running cmd K (State M n)) in let initial := at_host i sigma own h cmd K in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (V_wide y) ->
  holds_terms (memory (blocks D)) donor rows ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  exists L f r es events final,
    let target := (sigma,ends ret K (State L f) r) in
    let finish := response_point (actual i) sigma own final ret K r 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) r (requests es) /\ n <= f /\
    constraint_recorded a M g H cs (kept_pairs rows) (x+y)%Z L r.
Proof. intros *. exact (constrain_invoked_integer i u sigma own h K M n a q rows x arg (KI 128) y ret D donor g H cs). Qed.
