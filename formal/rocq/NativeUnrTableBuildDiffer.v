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
From CppL Require NativeKernelRefutes.
From CppL Require Import NativeUnrTablePathGuard.
Local Opaque NativeCxxInteger.convert.

From CppL Require Import NativeUnrTableBuildEither.
Definition differ_params a p q :=
  [("rhs",LRef (RClass C_Expression) q);("lhs",LRef (RClass C_Expression) p);
   ("this",LRef RAny (at_cell a))].
Definition differ_rest := Eval vm_compute in
  match kernel_function 458 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition differ_return c := then_ (done c) (done CNext)
  (fun u => NativeUnrSource.returned division_kind u Return).
Definition below_after a p q r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("below",LObj finished_type slot) :: differ_params a p q) differ_rest (fun _ => done CNext))
      differ_return).
Definition differ_push := Eval vm_compute in
  match differ_rest with SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition above_after a p q d r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("above",LObj finished_type slot) :: ("below",LObj finished_type (at_cell d)) ::
         differ_params a p q) differ_push (fun _ => done CNext))
      (fun c => Leave (differ_return c))).

Definition linear_client a p q :=
  Invoke 460 [RLoc (at_cell a);RLoc p;RLoc q;RVal (VInt (KI 32) 1)].
Lemma differ_first : forall E M n a p q rs x vs y ret K fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  passage E [] (Running (Invoke 458 [RLoc (at_cell a);RLoc p;RLoc q] ret) K (State M n))
    (Running (linear_client a p q (below_after a p q)) (Caller ret :: K) (State M n)).
Proof.
  intros * Builder Get Read. nested_call. expose_source.
  eapply pass_peek; [exact Get|reflexivity|expose_source].
  eapply pass_peek; [exact Read|reflexivity|expose_source].
  eapply pass_peek;[exact Builder|reflexivity|apply resting].
Qed.
Lemma differ_second : forall E M n a p q ret K v fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> a < n ->
  passage E [] (ends (below_after a p q) (Caller ret :: K) (State M n) (constraint_reply true v))
    (Running (linear_client a q p (above_after a p q n)) (Automatic n :: Caller ret :: K)
      (State (one_memory M n v) (S n))).
Proof.
  intros * Builder Old. cbn [ends constraint_reply]. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_peek;[cbn [born memory];rewrite NativeCxxLogic.fetch_there by (cbn;lia);exact Builder|reflexivity|apply resting].
Qed.
Lemma same_append : forall a p q d v,
  above_after a p q d (RVal (finished_local true v)) = pair_after Return a p q 0 d (RVal (finished_local true v)).
Proof. intros. reflexivity. Qed.

From CppL Require Import NativeUnrTableBuildInvocation NativeUnrTableBuildRemainder
  NativeUnrTablePathConvertText NativeUnrTableBuildEntry NativeUnrTableSubtractInvocation
  NativeUnrTableSubtractText.

Lemma differ_rejected : forall E a p q M K c d v err,
  core_error err ->
  passage E (rejection_cost c err)
    (ends (below_after a p q) K (State M c) (constraint_reply false err))
    (ends Return K (State M (rejection_clock c err)) (rejected_type E c err)) /\
  passage E (rejection_cost c err)
    (ends (above_after a p q d) (Automatic d :: K) (State (one_memory M d v) c) (constraint_reply false err))
    (ends Return K (State M (rejection_clock c err)) (rejected_type E c err)).
Proof.
  intros * Err. split;revert err Err;cbn [ends constraint_reply].
  - reject_operand "below" 1.
  - reject_operand "above" 2.
Qed.

Definition linear_status (answer : ending rv) :=
  (exists e, answer = Thrown e) \/
  (exists err, answer = constraint_reply false err /\ core_error err) \/
  (exists rs z, answer = constraint_reply true (constraint_value rs z)).

Lemma linear_status_of : forall E ready n x y m prior cost c result initial events finish path,
  linear_effect E ready n x y m prior cost c result initial events finish path -> linear_status result.
Proof.
  intros * Effect.
  assert (Bad : forall msg, linear_status (constraint_reply false (NativeKernelSubtractDiagnostic.malformed msg))).
  { intro msg. right;left. eexists. split;[reflexivity|exists 6%Z,msg;split;[lia|reflexivity]]. }
  destruct prior as [v|e].
  2: { destruct Effect as (_ & _ & ->). now left;exists e. }
  assert (Report : forall msg, result = reported_constraint E (S n) msg -> linear_status result).
  { intros msg ->. unfold reported_constraint. destruct (serve E _ _ _) as [err|];[left;now exists err|apply Bad]. }
  destruct v as [v|p|p];[destruct v| |].
  all: try match type of Effect with context [VExp _ _ ?flag _] => destruct flag end.
  all: try solve [destruct Effect as (msg & _ & _ & _ & _ & Out);exact (Report msg Out)].
  destruct Effect as (start & slot & full & tree0 & keys & rs & _ & _ & _ & _ & _ & _ & _ & Answer & _).
  destruct result as [ans|exc];[|left;now exists exc].
  cbn [finish_answer] in Answer. rewrite Answer.
  lazymatch goal with |- context[if ?test then _ else _] => destruct test end.
  - right;right. now exists (kept_pairs rs),(x-y+m)%Z.
  - apply Bad.
Qed.

Lemma linear_client_called : forall i origin first u head sigma own h k K M n a p q rs x vs y
    A left B right,
  let c := linear_client a p q k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  spot_fetch A (Auto p) = Some (expression_at left x) ->
  holds_terms (memory (blocks A)) left rs -> NativeCxxLogic.below (next (blocks A)) (memory (blocks A)) ->
  holds_terms (memory (blocks B)) right vs -> NativeCxxLogic.below (next (blocks B)) (memory (blocks B)) ->
  fits_wide y ->
  exists history saved f result,
    let target := (sigma,ends k K (State M f) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    n <= f /\ linear_status result /\
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target.
Proof.
  intros * Prefix Before At X Y Spot Lhs Low Rhs Below Wide.
  destruct (linear_invoked i u sigma own h K M n (at_cell a) p q rs vs x y
    (RVal (VInt (KI 32) 1)) (KI 32) 1 k A (Auto p) left right B X Y eq_refl
    ltac:(unfold fits_wide;lia) Wide Spot Lhs Low Rhs Below At)
    as (ready & es & events & saved & f & result & _ & Path & Same & Through & Seen & _ & prior & d &
      middle & front & pre & steps & tail & walk & Split & Rest & Pre & Calls & OnPath & Back & Copy & Effect).
  exists (head ++ es),saved,f,result.
  split.
  { destruct result;refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate. }
  split;[eapply linear_status_of;exact Effect|]. split;[exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split;[|exact Seen]. apply keep_course;[eapply course_app;[exact (proj1 Before)|exact (proj1 Through)]|].
  destruct result;intros [Lost|Lost];discriminate Lost.
Qed.

Lemma unchanged_comparison : forall a M g H ds cs,
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists tag ns xs, M = update a (Cell tag (around (with_disjunctions H ns) xs)) M.
Proof. intros * Get. exists g,ds,cs. exact (eq_sym (NativeCxxFrames.update_self _ _ _ Get)). Qed.

Lemma differ_append : forall E M a p q ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := one_memory M d v in
  let J := Automatic d :: Caller ret :: K in
  let node := ends (above_after a p q d) J (State L f) (constraint_reply true w) in
  a < d -> d < f -> lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ disj_change a M H cs N result.
Proof.
  intros * Early Later Old.
  destruct (push_pair E M 0 a p q Return (Caller ret :: K) d f g H cs ds xs x ys y Early Later Old)
    as (price & N & clock & result & Push & Effect).
  exists price,N,clock,result. split;[|exact Effect].
  unfold node. change (ends (above_after a p q d) J (State L f) (constraint_reply true w)) with
    (Running (above_after a p q d (RVal (finished_local true w))) J (State L f)).
  rewrite (same_append a p q d w).
  rewrite <- (app_nil_r price). eapply passage_join;[exact Push|].
  destruct result;[step_control;apply resting|drop_values].
Qed.

From CppL Require Import NativeUnrTableBuildFactCompare NativeUnrTableBuildSameSign
  NativeUnrTableBuildBoundsReturn NativeUnrTablePathEqualityCall.

Lemma rejection_exit : forall E clock err K M ret,
  passage E [] (ends Return (Caller ret :: K) M (rejected_type E clock err))
    (ends ret K M (rejected_type E clock err)) /\ unit_answer (rejected_type E clock err).
Proof.
  intros. unfold rejected_type. destruct (owns_storage err);[destruct (serve E _ _ _)|].
  - split;[drop_values|exact I].
  - split;[step_control;apply resting|now exists false,err].
  - split;[step_control;apply resting|now exists false,err].
Qed.

Theorem goal_compare : comparison_invoked true.
Proof.
  intros i u sigma own h k K M n a l b lhs x rhs y tag H ds cs c site first
    Get Left Right Early Later Lhs Rhs At.
  set (p := expression_pointer l). set (q := expression_pointer b).
  destruct (expression_donor _ _ _ _ n Left Lhs) as (Read & Wide & D & lt & Older & Held & Small & _).
  destruct (expression_donor _ _ _ _ n Right Rhs) as (View & Size & Y & rt & Newer & Terms & Room & _).
  destruct (bounds_builder _ _ _ _ _ Get) as (fields & Obj).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (Low _ _ Get) as Old.
  pose proof (Low _ _ Left) as LeftAt.
  pose proof (Low _ _ Right) as RightAt.
  pose proof (unchanged_comparison _ _ _ _ _ _ Get) as Same.
  destruct (reads_client i u sigma own c K (State M n) _ _ _
    (differ_first (actual i) M n a p q lhs x rhs y k K fields Obj Read View) h At)
    as (pre & out & front & Path & Free & Empty & Run & Seen).
  set (J := Caller k :: K).
  destruct (linear_client_called i site first u pre sigma own front (below_after a p q) J M n
    a p q lhs x rhs y D lt Y rt (ex_intro _ out (conj Path (eq_trans Empty (eq_sym Free)))) Run Seen
    Read View Older Held Small Terms Room Size)
    as (es & saved & d & prior & Time & Answer & Prefix & Through & Ready).
  destruct Answer as [(err & ->)|[(err & -> & Bad)|(xs & z & ->)]].
  - eapply close_bounds;[exact Prefix|exact Through|exact Ready|].
    exists [],M,d,(Thrown err). split;[drop_values|exact (conj I Same)].
  - eapply close_bounds;[exact Prefix|exact Through|exact Ready|].
    exists (rejection_cost d err),M,(rejection_clock d err),(rejected_type (actual i) d err).
    destruct (rejection_exit (actual i) d err K (State M (rejection_clock d err)) k) as [Exit Unit].
    split;[|exact (conj Unit Same)]. rewrite <- (app_nil_r (rejection_cost d err)).
    eapply passage_join;[exact (proj1 (differ_rejected (actual i) a p q M J d 0 VUnit err Bad))|exact Exit].
  - set (v := constraint_value xs z).
    set (L := one_memory M d v). set (F := Automatic d :: J).
    set (next := linear_client a q p (above_after a p q d)).
    destruct (response_progress i site es u sigma own saved (below_after a p q) J M d (constraint_reply true v)
      (fun _ => next) F (State L (S d)) (Normal (RVal VUnit)) [] Through Ready
      (differ_second (actual i) M d a p q k K v fields Obj ltac:(lia)))
      as (more & events & held & Cost & No & Move & AtSecond & There).
    pose proof (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Move) (eq_trans No (eq_sym Cost))) as ToSecond.
    assert (Rx : fetch L p = Some (enc_expression lhs x)).
    { unfold L,one_memory. rewrite NativeCxxLogic.fetch_there by (change (l <> d);lia). exact Read. }
    assert (Ry : fetch L q = Some (enc_expression rhs y)).
    { unfold L,one_memory. rewrite NativeCxxLogic.fetch_there by (change (b <> d);lia). exact View. }
    destruct (linear_client_called i site first u (es ++ more) sigma own held (above_after a p q d) F L (S d)
      a q p rhs y lhs x Y rt D lt ToSecond AtSecond There Ry Rx Newer Terms Room Held Small Wide)
      as (hist & last & f & result & Time' & Good & Walk & Call & End).
    eapply close_bounds;[exact Walk|exact Call|exact End|].
    destruct Good as [(err & ->)|[(err & -> & Bad)|(ys & w & ->)]].
    + exists [],M,f,(Thrown err). split;[apply pass_drop;drop_values|exact (conj I Same)].
    + exists (rejection_cost f err),M,(rejection_clock f err),(rejected_type (actual i) f err).
      destruct (rejection_exit (actual i) f err K (State M (rejection_clock f err)) k) as [Exit Unit].
      split;[|exact (conj Unit Same)]. rewrite <- (app_nil_r (rejection_cost f err)).
      eapply passage_join;[exact (proj2 (differ_rejected (actual i) a p q M J f d v err Bad))|exact Exit].
    + destruct (differ_append (actual i) M a p q k K d f tag H cs ds xs z ys w ltac:(lia) Time' Get)
        as (price & N & clock & answer & Append & Effect).
      exists price,N,clock,answer. split;[exact Append|].
      destruct Effect as [(-> & e & ->)|(new & ns & -> & ->)].
      * exact (conj I Same).
      * split;[now exists true,VUnit|now exists new,ns,cs].
Qed.

Theorem refuted_direct : direct_equation true.
Proof. exact (compare_direct true goal_compare). Qed.
