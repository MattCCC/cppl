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
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildConstrain.
From CppL Require LinearCanonical NativeKernelRefutes.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTableBuildEither
  NativeUnrTableBuildNegated NativeUnrTableScaleInvocation NativeUnrTablePathEqualityCall
  NativeUnrTablePathConvertText NativeUnrTablePathConverted NativeUnrTablePathConvertScope
  NativeUnrTableBuildLiteral.
Local Opaque NativeCxxInteger.convert.


Definition sign_args a p q := [RLoc (at_cell a);RLoc p;RLoc q].
Definition sign_env a p q :=
  [("remainder",LRef (RClass C_Expression) q);("dividend",LRef (RClass C_Expression) p);
   ("this",LRef RAny (at_cell a))].
Definition sign_rest := Eval vm_compute in
  match kernel_function 451 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition sign_exit c :=
  then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u Return).
Definition expression_type := RExp (RClass C_Expression) (RClass C_CoreError).
Definition opposite_local (name : string) d := (name,LObj expression_type (at_cell d)).
Definition first_opposite a p q r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("opposite_remainder",LObj expression_type slot) :: sign_env a p q) sign_rest (fun _ => done CNext))
      sign_exit).
Definition sign_right := Eval vm_compute in
  match sign_rest with SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition second_opposite a p q d r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("opposite_dividend",LObj expression_type slot) :: opposite_local "opposite_remainder" d ::
          sign_env a p q) sign_right (fun _ => done CNext)) (fun c => Leave (sign_exit c))).

Lemma sign_start_trace : forall E M n a p q rs x vs y ret K,
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  direct_recording E [] (Running (Invoke 451 (sign_args a p q) ret) K (State M n))
    (Running (Invoke 461 [RLoc q] (first_opposite a p q)) (Caller ret :: K) (State M n)).
Proof.
  intros * Get Read. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event); [exact Get|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event); [exact Read|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma sign_start : forall E M n a p q rs x vs y ret K,
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  passage E [] (Running (Invoke 451 (sign_args a p q) ret) K (State M n))
    (Running (Invoke 461 [RLoc q] (first_opposite a p q)) (Caller ret :: K) (State M n)).
Proof.
  intros * Get Read. refine (recording_cost _ [] _ _ _).
  apply recorded_client. exact (sign_start_trace E M n a p q rs x vs y ret K Get Read).
Qed.

Lemma sign_second : forall E M a p q d K v,
  passage E [] (Running (first_opposite a p q (RVal (operand_box true v))) K (State M d))
    (Running (Invoke 461 [RLoc p] (second_opposite a p q d))
      (Automatic d :: K) (State (operand_store M d v) (S d))).
Proof.
  intros. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|apply resting].
Qed.

Local Abbreviation sign_memory M d f v w := (operand_store (operand_store M d v) f w).
Local Abbreviation sign_stack d f ret K := (Automatic f :: Automatic d :: Caller ret :: K).
Local Abbreviation failed := (Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).

Definition sign_final d f v w ret K last :=
  forall E M c result, unit_answer result ->
    passage E [] (ends last (sign_stack d f ret K) (State (sign_memory M d f v w) c) result)
      (ends ret K (State M c) result).
Definition sign_continue a q d f v w ret K call :=
  forall E M c fields,
    fetch (sign_memory M d f v w) (at_cell a) = Some (VObj C_Builder fields) ->
    let N := sign_memory M d f v w in let F := sign_stack d f ret K in
    (exists last, sign_final d f v w ret K last /\
      passage E [] (ends call F (State N c) (Normal (accepted VUnit)))
        (Running (Invoke 450 (either_args a (payload f) 0 q 0) last) F (State N (S (S c))))) /\
    passage E [] (ends call F (State N c) failed) (ends ret K (State M (S c)) failed).

Ltac either_arguments E digit p x q y :=
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?a :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?b :: ?t2 =>
        let more := eval hnf in t2 in lazymatch more with ?c :: ?t3 =>
          let last := eval hnf in t3 in lazymatch last with ?d :: _ => constr:([a;b;c;d]) end end end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list [RLoc p;RVal (VInt (KI 32) x);RLoc q;RVal (VInt (KI 32) y)]
        digit _ A fn k) _)
  end.

Local Ltac unwind_call :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].

Lemma sign_alternatives : forall E M a p q d f v w ret K fields,
  let N := sign_memory M d f v w in let F := sign_stack d f ret K in
  d < f -> fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  exists call, sign_continue a q d f v w ret K call /\
    passage E [] (Running (second_opposite a p q d (RVal (operand_box true w)))
        (Automatic d :: Caller ret :: K) (State (operand_store M d v) f))
      (Running (Invoke 450 (either_args a p 1 (payload d) 0) call) F (State N (S (S f)))).
Proof.
  intros * Early Builder.
  eexists. split.
  2: { expose_source. apply pass_begin. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply pass_order; intro digit. cbv beta. either_arguments E digit p 1%Z (payload d) 0%Z.
    - constructor; [intro h;apply resting|]. constructor; [intro h;apply resting|].
      constructor; [intro h|constructor;[intro h;apply resting|constructor]].
      assert (Cell : lookup d N = Some (NativeCxxValue.Cell 0 (operand_box true v))).
      { unfold N,operand_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        apply NativeCxxHeapLogic.lookup_cons_eq. }
      do 2 (expose_source; eapply pass_load;
        [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Cell)|reflexivity|reflexivity|]).
      expose_source. eapply pass_part; [exact Cell|reflexivity|apply resting].
    - expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting]. }
  intros R L c fs Get. split.
  - eexists. split.
    2: { cbn [ends]. expose_source. apply pass_begin. expose_source.
      eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      apply pass_leave. expose_source. apply pass_order; intro digit. cbv beta.
      either_arguments R digit (payload f) 0%Z q 0%Z.
      - constructor; [intro h|]. 2: repeat (constructor; [intro h;apply resting|]);constructor.
        do 2 (expose_source; eapply pass_load;
          [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
        expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
      - expose_source. eapply pass_peek; [exact Get|reflexivity|apply resting]. }
    intros P Z n [ans|err] Valid.
    + destruct Valid as (ok & value & ->). destruct ok; cbn [ends];
      do 2 (expose_source;apply pass_leave); expose_source; step_control; apply resting.
    + do 2 apply pass_drop. unwind_call.
  - cbn [ends]. expose_source. apply pass_begin. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "nonnegative" = false)
      by (vm_compute;reflexivity).
    rewrite Mark. expose_source. eapply pass_load;
      [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    do 3 (expose_source;apply pass_leave). expose_source. step_control. apply resting.
Qed.

From CppL Require Import NativeUnrTableSubtractLoop.

Definition donor_rows rs x :=
  fits_wide x /\ exists D t, holds_terms (memory (blocks D)) t rs /\
    NativeCxxLogic.below (next (blocks D)) (memory (blocks D)).

Lemma received_rows : forall rs x, received_terms rs x -> donor_rows rs x.
Proof.
  intros * (Fit & Wide & D & cq & t & (_ & _ & (_ & Nodes & _ & Height & Balance) &
    (_ & Sorted & _) & Small) & Rows).
  split; [exact Wide|]. exists D,t. split; [|exact Small].
  split; [exact Nodes|]. split; [exact Height|]. split; [exact Balance|].
  split; [exact Rows|]. split; [exact Fit|].
  exact (proj2 (sorted_mapped _ _ fst (fun a b => (fst a < fst b)%nat) lt rs
    (fun _ _ => iff_refl _)) Sorted).
Qed.

Definition row_answer (r : ending rv) :=
  match r with
  | Normal v => (exists rs x, v = successful rs x /\ donor_rows rs x) \/
      exists msg, msg <> EmptyString /\ v = diagnostic_value msg
  | Thrown _ => True
  end.

Lemma negated_called : forall i origin first u head sigma own h k K M n p rs x,
  let c := Invoke 461 [RLoc p] k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> fetch M p = Some (enc_expression rs x) -> donor_rows rs x ->
  exists history saved f result,
    let target := (sigma,ends k K (State M f) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    n <= f /\ row_answer result /\
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target.
Proof.
  intros * Prefix Before At Get (Wide & D & t & Held & Small).
  destruct (negated_invoked_rows i u sigma own h K M n p rs x k D t Get Held Small Wide At)
    as (es & events & saved & f & result & full & tr & keys & vs & Path & Same & Through & Ready &
        Charge & (_ & _ & _ & _ & Low) & Terms & Answer & _).
  exists (head ++ es),saved,f,result.
  split.
  { destruct result; refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate. }
  split.
  { destruct result as [out|e]; [|exact I].
    destruct Answer as [[Fit Eq]|[Eq|[_ Eq]]].
    - left. exists vs,(-x)%Z. split; [exact Eq|]. split; [exact Fit|]. exists full,tr. now split.
    - right. exists overflow_text. split; [discriminate|exact Eq].
    - right. exists constant_message. split; [discriminate|exact Eq]. }
  split; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split; [|exact Ready].
  apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
  destruct result;intros [Lost|Lost];discriminate.
Qed.

Ltac bound_error name E msg :=
  cbn [ends]; expose_source; apply pass_begin; expose_source;
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
  error_member name;
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
  eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed msg);
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|expose_source];
  apply pass_acquire; cbn [born memory next]; unfold constraint_failure;
  change (copy_needs (NativeKernelSubtractDiagnostic.malformed msg)) with [Text (String.length msg)];
  destruct (serve E _ 0 [Text (String.length msg)]).

Lemma failed_sign : forall E M n a p q ret K d f v msg,
  msg <> EmptyString ->
  passage E (diagnostic_cost (S n) msg)
     (ends (first_opposite a p q) (Caller ret :: K) (State M n) (Normal (diagnostic_value msg)))
     (ends ret K (State M (S (S n))) (constraint_failure E (S n) msg)) /\
  passage E (diagnostic_cost (S f) msg)
     (ends (second_opposite a p q d) (Automatic d :: Caller ret :: K)
       (State (operand_store M d v) f) (Normal (diagnostic_value msg)))
     (ends ret K (State M (S (S f))) (constraint_failure E (S f) msg)).
Proof.
  intros * Nonempty. destruct msg as [|c msg]; [contradiction|]. split.
  - bound_error "opposite_remainder" E (String c msg).
    + apply pass_drop. unwind_call.
    + expose_source. apply pass_leave. expose_source. step_control. apply resting.
  - bound_error "opposite_dividend" E (String c msg).
    + do 2 apply pass_drop. unwind_call.
    + do 2 (expose_source;apply pass_leave). expose_source. step_control. apply resting.
Qed.

Lemma either_called : forall i origin first u head sigma own h k K M n a p q rs x vs y j l g H cs ds,
  let c := Invoke 450 (either_args a p j q l) k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  donor_rows rs x -> donor_rows vs y -> fits_wide j -> fits_wide l ->
  exists history saved N clock result,
    let target := (sigma,ends k K (State N clock) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target /\ either_effect a M H cs N result.
Proof.
  intros * Prefix Before At Link Read Get (X & A & left & L & Low) (Y & B & right & R & Small) P Q.
  destruct (either_invoked i u sigma own h k K M n a p q rs x vs y j l A left B right g H cs ds
    Link Read Get L Low R Small X Y P Q At)
    as (es & saved & N & clock & result & (events & Path & Same) & Through & Ready & Effect).
  exists (head ++ es),saved,N,clock,result.
  split; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split; [|exact (conj Ready Effect)].
  apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
  destruct result;intros [Lost|Lost];discriminate.
Qed.

Definition bounds_exit i origin first u sigma own ret K a M H :=
  exists es saved N f result,
    let target := (sigma,ends ret K (State N f) result) in
    let final := response_point (actual i) sigma own saved ret K result 0 in
    followed first es final /\ through_call i origin (table_reply i u) es target /\
    client_at i final target /\ unit_answer result /\
    exists tag ds cs, N = update a (Cell tag (around (with_disjunctions H ds) cs)) M.

Lemma close_bounds : forall i origin first u sigma own ret K a M H
    head h k F L f prior,
  let node := response_point (actual i) sigma own h k F prior 0 in
  let site := (sigma, ends k F (State L f) prior) in
  followed first head node -> through_call i origin (table_reply i u) head site -> client_at i node site ->
  (exists price N clock result, passage (actual i) price (snd site) (ends ret K (State N clock) result) /\
     unit_answer result /\
     exists tag ds cs, N = update a (Cell tag (around (with_disjunctions H ds) cs)) M) ->
  bounds_exit i origin first u sigma own ret K a M H.
Proof.
  intros * Prefix Before At (price & N & clock & result & Exit & Effect).
  destruct (response_progress i origin head u sigma own h k F L f prior ret K (State N clock) result price
    Before At Exit) as (es & events & saved & Cost & Paid & Step & Run & Seen).
  exists (head ++ es),saved,N,clock,result. split.
  - exact (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - exact (conj Run (conj Seen Effect)).
Qed.

Lemma failure_unit : forall E clock msg, unit_answer (constraint_failure E clock msg).
Proof.
  intros. unfold constraint_failure. destruct (serve E _ _ _); [exact I|].
  exists false,(NativeKernelSubtractDiagnostic.malformed msg). reflexivity.
Qed.

Lemma bounds_builder : forall M a tag H cs,
  lookup a M = Some (Cell tag (around H cs)) ->
  exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields).
Proof. intros * Get. eexists. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get). Qed.

Theorem same_sign_invoked : forall i u sigma own h ret K M n a p q rs x vs y g H cs ds,
  let c := Invoke 451 (sign_args a p q) ret in
  let origin := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) -> root q <> a ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  donor_rows rs x -> donor_rows vs y -> client_at i first origin ->
  bounds_exit i origin first u sigma own ret K a M H.
Proof.
  intros * Get Away Read1 Read2 Terms1 Terms2 At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Get) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read1 Below) as Old.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read2 Below) as Older.
  assert (Kept : exists tag ns xs, M = update a (Cell tag (around (with_disjunctions H ns) xs)) M).
  { exists g,ds,cs. symmetry. now apply update_same. }
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (sign_start (actual i) M n a p q rs x vs y ret K Read1 Read2) h At)
    as (pre & out & front & Path & Free & Empty & Run & Seen).
  set (J := Caller ret :: K).
  destruct (negated_called i origin first u pre sigma own front (first_opposite a p q) J M n q vs y
    (ex_intro _ out (conj Path (eq_trans Empty (eq_sym Free)))) Run Seen Read2 Terms2)
    as (es & saved & d & prior & Time & Answer & Prefix & Through & Ready).
  destruct prior as [one|err].
  2: { eapply close_bounds; [exact Prefix|exact Through|exact Ready|].
       exists [],M,d,(Thrown err). split; [unwind_call|exact (conj I Kept)]. }
  destruct Answer as [(vs' & y' & -> & Terms3)|(msg & Ne & ->)].
  2: { eapply close_bounds; [exact Prefix|exact Through|exact Ready|].
       exists (diagnostic_cost (S d) msg),M,(S (S d)),(constraint_failure (actual i) (S d) msg).
       split; [exact (proj1 (failed_sign (actual i) M d a p q ret K d d VUnit msg Ne))|].
       split; [apply failure_unit|exact Kept]. }
  set (v := enc_expression vs' y'). set (L := operand_store M d v). set (R := Automatic d :: J).
  set (second := Invoke 461 [RLoc p] (second_opposite a p q d)).
  destruct (response_progress i origin es u sigma own saved (first_opposite a p q) J M d
      (Normal (successful vs' y')) (fun _ => second) R (State L (S d)) (Normal (RVal VUnit)) [] Through Ready
      (sign_second (actual i) M a p q d J v))
    as (more & out2 & held & Cost & No & Move & AtSecond & There).
  pose proof (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Move) (eq_trans No (eq_sym Cost))) as ToSecond.
  assert (Rx : fetch L p = Some (enc_expression rs x)).
  { unfold L,operand_store. rewrite NativeCxxLogic.fetch_there by lia. exact Read1. }
  destruct (negated_called i origin first u (es ++ more) sigma own held (second_opposite a p q d) R
    L (S d) p rs x ToSecond AtSecond There Rx Terms1)
    as (hist & last & f & result & Later & Good & Walk & Call & End).
  destruct result as [other|err].
  2: { eapply close_bounds; [exact Walk|exact Call|exact End|].
       exists [],M,f,(Thrown err). split; [apply pass_drop;unwind_call|exact (conj I Kept)]. }
  destruct Good as [(rs' & x' & -> & Terms4)|(msg & Ne & ->)].
  2: { eapply close_bounds; [exact Walk|exact Call|exact End|].
       exists (diagnostic_cost (S f) msg),M,(S (S f)),(constraint_failure (actual i) (S f) msg).
       split; [exact (proj2 (failed_sign (actual i) M d a p q ret K d f v msg Ne))|].
       split; [apply failure_unit|exact Kept]. }
  set (w := enc_expression rs' x'). set (N := sign_memory M d f v w). set (F := sign_stack d f ret K).
  assert (Link : lookup a N = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold N,operand_store. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (bounds_builder _ _ _ _ _ Link) as [fields Builder].
  destruct (sign_alternatives (actual i) M a p q d f v w ret K fields Later Builder) as (call & Cont & Enter).
  set (e1 := Invoke 450 (either_args a p 1 (payload d) 0) call).
  destruct (response_progress i origin hist u sigma own last (second_opposite a p q d) R L f
      (Normal (successful rs' x')) (fun _ => e1) F (State N (S (S f))) (Normal (RVal VUnit)) [] Call End Enter)
    as (extra & out3 & ready & Pay & Paid & Step & AtFirst & Now).
  pose proof (follow_part _ _ _ _ _ _ Walk (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Pay))) as ToFirst.
  assert (Ry : fetch N p = Some (enc_expression rs x)).
  { unfold N,operand_store. do 2 rewrite NativeCxxLogic.fetch_there by lia. exact Read1. }
  assert (Rv : fetch N (payload d) = Some (enc_expression vs' y')).
  { unfold N,operand_store. rewrite NativeCxxLogic.fetch_there by (change (d <> f);lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Zero : fits_wide 0) by (unfold fits_wide;lia).
  destruct (either_called i origin first u (hist ++ extra) sigma own ready call F N (S (S f)) a p
    (payload d) rs x vs' y' 1 0 g H cs ds ToFirst AtFirst Now Link Ry Rv Terms1 Terms3
    ltac:(unfold fits_wide;lia) Zero)
    as (before & hold & P & t & answer & ToCall & RunCall & AtCall & Effect).
  destruct Effect as [[[-> [e ->]]|(tag & ns & Eq & ->)]|[-> ->]].
  - eapply close_bounds; [exact ToCall|exact RunCall|exact AtCall|].
    exists [],M,t,(Thrown e). split; [do 2 apply pass_drop;unwind_call|exact (conj I Kept)].
  - unfold N,operand_store in Eq. do 2 rewrite NativeUnrTableTree.update_cons_ne in Eq by lia. subst P.
    set (B := update a (Cell tag (around (with_disjunctions H ns) cs)) M).
    set (U := sign_memory B d f v w).
    assert (Updated : lookup a U = Some (Cell tag (around (with_disjunctions H ns) cs))).
    { unfold U,operand_store. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
    destruct (bounds_builder _ _ _ _ _ Updated) as [new Fields].
    destruct (proj1 (Cont (actual i) B t new Fields)) as (finish & Final & Next).
    set (e2 := Invoke 450 (either_args a (payload f) 0 q 0) finish).
    destruct (response_progress i origin before u sigma own hold call F U t (Normal (accepted VUnit))
      (fun _ => e2) F (State U (S (S t))) (Normal (RVal VUnit)) [] RunCall AtCall Next)
      as (suffix & out4 & top & Cost2 & Paid2 & Steps & AtLast & Top).
    pose proof (follow_part _ _ _ _ _ _ ToCall (physical_client _ _ _ Steps) (eq_trans Paid2 (eq_sym Cost2))) as ToLast.
    assert (Rq : fetch U q = Some (enc_expression vs y)).
    { unfold U,operand_store. do 2 rewrite NativeCxxLogic.fetch_there by lia.
      unfold B,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Read2. }
    assert (Rw : fetch U (payload f) = Some (enc_expression rs' x')).
    { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
    destruct (either_called i origin first u (before ++ suffix) sigma own top finish F U (S (S t))
      a (payload f) q rs' x' vs y 0 0 tag H cs ns ToLast AtLast Top Updated Rw Rq Terms4 Terms2 Zero Zero)
      as (tail & endh & Q & b & final & Done & Last & FinalAt & Changed).
    eapply close_bounds; [exact Done|exact Last|exact FinalAt|].
    destruct Changed as [[[-> [e ->]]|(tag' & ns' & Eq & ->)]|[-> ->]].
    + exists [],B,b,(Thrown e). split; [apply Final;exact I|]. split; [exact I|]. exists tag,ns,cs. reflexivity.
    + unfold U,operand_store,B in Eq. do 2 rewrite NativeUnrTableTree.update_cons_ne in Eq by lia.
      rewrite NativeCxxHeapLogic.update_update in Eq. subst Q.
      exists [],(update a (Cell tag' (around (with_disjunctions H ns') cs)) M),b,(Normal (accepted VUnit)).
      assert (Ok : unit_answer (Normal (accepted VUnit))) by (exists true,VUnit;reflexivity).
      split; [apply Final;exact Ok|]. split; [exact Ok|]. exists tag',ns',cs. reflexivity.
    + exists [],B,b,failed.
      assert (Bad : unit_answer failed)
        by (exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity).
      split; [apply Final;exact Bad|]. split; [exact Bad|]. exists tag,ns,cs. reflexivity.
  - eapply close_bounds; [exact ToCall|exact RunCall|exact AtCall|].
    exists [],M,(S t),failed. split; [exact (proj2 (Cont (actual i) M t fields Builder))|].
    split; [exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity|exact Kept].
Qed.
