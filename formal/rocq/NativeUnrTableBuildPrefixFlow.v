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

(* Endpoints for the last ordinary segment, after the frame is declared
   or after normal returns.  Keep the exact request lists on both sides. *)
Definition early_value (answer : ending rv) :=
  match answer with
  | Normal v => exists err, v = RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)
                           /\ core_error err
  | Thrown e => NativeCxxLogic.only_allocation e
  end.
Local Abbreviation prefix_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Definition value_exit_on (path : NativeUnrBufferEndpoint.point -> list event -> NativeUnrBufferEndpoint.point -> Prop)
    i u origin history first sigma own M n k K cost f result :=
  exists es events final,
    let target := (sigma,ends k K (State M f) result) in
    let finish := response_point (actual i) sigma own final k K result 0 in
    path first events finish /\ requests es = cost /\ requests events = cost /\
    through_call i origin (table_reply i u) (history ++ es) target /\ client_at i finish target /\
    n <= f /\ charged (actual i) result (requests (history ++ es)) /\ early_value result.
Definition value_exited := value_exit_on physical_path.
Definition key_ready_on (path : NativeUnrBufferEndpoint.point -> list event -> NativeUnrBufferEndpoint.point -> Prop)
    i u origin history first sigma own N n a term ty ds limits G r St f w s t k K :=
  let key := key_cell t f in let L := prepared_memory (frame_heap a N n) f w s t in
  let code := prepared_command a term ty n f key in
  let stack := prepared_stack f key (division_stack n k K) in
  let cost := copy_request (enc_of_term t) (S f) in
  exists es events final,
    let target := (sigma,Running code stack (State L (S key))) in
    let finish := at_host i sigma own final code stack in
    path first events finish /\ requests es = cost /\ requests events = cost /\
    through_call i origin (table_reply i u) (history ++ es) target /\ client_at i finish target /\
    f < key /\ NativeKernelLinear.builder_at L a ds limits G r St /\
    fetch L (at_cell key) = Some (enc_typed w s t) /\ fetch L (at_cell f) = Some (norm_value t).

Definition key_ready := key_ready_on physical_path.

Definition after_normal i u origin history sigma own held M N n a term ty ds limits G r St f x w s k K prior :=
  let point := response_point (actual i) sigma own held (normalized_after a term ty n)
    (division_stack n k K) prior 0 in
  let stop := value_exit_on prefix_walk i u origin history point sigma own M n k K in
  match prior with
  | Thrown e => stop [] f (Thrown e)
  | Normal v =>
      (exists err, v = normalization_error err /\ core_error err /\
         stop (copy_request err (S f)) (after err (S f)) (rejected_answer (actual i) f err)) \/
      (exists t, v = RVal (norm_value t) /\ NativeKernelTrees.term_fits t /\
        t = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
        match refusal (actual i) (enc_of_term t) (S f) with
        | Some e => stop (copy_request (enc_of_term t) (S f)) (key_cell t f) (Thrown e)
        | None => key_ready_on prefix_walk i u origin history point sigma own N n a term ty ds limits G r St f w s t k K
        end)
  end.

Lemma copied_error_charge : forall E history es v f e,
  refusal E v (S f) = Some e -> requests es = copy_request v (S f) ->
  charged E (Thrown e : ending rv) (requests (history ++ es)) /\ NativeCxxLogic.only_allocation e.
Proof.
  intros * Failed Price. unfold refusal in Failed. unfold copy_request in Price.
  destruct (owns_storage v); [|discriminate Failed].
  split; [|exact (serve_kind _ _ _ _ _ Failed)].
  intros err Eq _. injection Eq as <-. exists (S f),0,(copy_needs v).
  split; [unfold requests in Price |- *; rewrite flat_map_app; apply in_or_app; right; rewrite Price; now left|exact Failed].
Qed.

Lemma no_value_level : forall i u origin history sigma own held M n a term ty k K,
  let c := S (S n) in let cmd := report_limit (limit_after a term ty n) in
  let F := division_stack n k K in let p := at_host i sigma own held cmd F in
  let src := (sigma,Running cmd F (frame_at a M n false)) in
  through_call i origin (table_reply i u) history src -> client_at i p src ->
  value_exit_on prefix_walk i u origin history p sigma own M n k K (diagnostic_cost c exhausted)
    (diagnostic_clock (actual i) c exhausted) (exhausted_answer (actual i) c).
Proof.
  intros * Before At.
  destruct (client_progress i origin history u sigma own held cmd F (sleeping a M n) c k K
    (State M (diagnostic_clock (actual i) c exhausted)) (exhausted_answer (actual i) c) _
    Before At (exhausted_exit (actual i) a M term ty n k K))
    as (es & events & final & Cost & Paid & Walk & Done & Seen).
  exists es,events,final. split; [exact Walk|].
  split; [exact Cost|]. split; [exact Paid|]. split; [exact Done|]. split; [exact Seen|].
  unfold diagnostic_clock, exhausted_answer.
  destruct (serve (actual i) c 0 [Text (String.length exhausted)]) eqn:Serve; split; [lia| |lia|].
  - split; [|exact (serve_kind _ _ _ _ _ Serve)].
    intros err Eq _. injection Eq as <-. exists c,0,[Text (String.length exhausted)].
    split; [unfold requests in Cost |- *; rewrite flat_map_app; apply in_or_app; right; rewrite Cost; now left|exact Serve].
  - split; [intros e Eq; discriminate Eq|].
    exists (NativeKernelSubtractDiagnostic.malformed exhausted).
    split; [reflexivity|]. exists 6%Z,exhausted. split; [lia|reflexivity].
Qed.

Lemma normalized_continuation : forall i u origin history sigma own held M N n a term ty ds limits G r St
    f x w s k K prior,
  let F := division_stack n k K in let L := frame_heap a N n in
  let next := normalized_after a term ty n in
  let point := response_point (actual i) sigma own held next F prior 0 in
  let source := (sigma,ends next F (State L f) prior) in
  a < n -> S (S n) <= f -> root ty < f -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N -> fetch L ty = Some (type_value w s) ->
  through_call i origin (table_reply i u) history source -> client_at i point source ->
  charged (actual i) prior (requests history) ->
  (match prior with Normal v => normal_reply ds limits x v | Thrown e => NativeCxxLogic.only_allocation e end) ->
  after_normal i u origin history sigma own held M N n a term ty ds limits G r St f x w s k K prior.
Proof.
  intros * Low Later Earlier Model Took Read Run At Charged Result.
  pose proof (undo_level _ _ _ _ _ _ _ _ Model Took) as Put.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned M a r N Took)) as Level.
  pose proof (fun ret stack state answer cost =>
    response_progress i origin history u sigma own held next F L f prior ret stack state answer cost Run At)
    as Resume.
  destruct prior as [v|err].
  2: { destruct (Resume k K (State M f) (Thrown err) []
         (release_raised (actual i) a N n M r f k K err Low Level Put))
         as (es & events & final & Cost & Paid & Walk & Done & Seen).
       exists es,events,final. split; [exact Walk|].
       split; [exact Cost|]. split; [exact Paid|]. split; [exact Done|]. split; [exact Seen|].
       split; [lia|]. unfold requests in Cost |- *. rewrite flat_map_app,Cost,app_nil_r.
       exact (conj Charged Result). }
  destruct Result as [(t & -> & Fit & Exact)|(err & -> & Err)].
  2: { left. exists err. split; [reflexivity|]. split; [exact Err|].
       set (answer := rejected_answer (actual i) f err).
       set (clock := after err (S f)).
       pose proof (passage_join (actual i) _ _ _ [] _
         (rejected_exit (actual i) L n a term ty err f F Err)
         (release_value (actual i) a N n M r clock k K answer Low Level Put)) as Exit.
       rewrite app_nil_r in Exit.
       destruct (Resume k K (State M clock) answer _ Exit)
         as (es & events & final & Cost & Paid & Walk & Done & Seen).
       exists es,events,final. split; [exact Walk|].
       split; [exact Cost|]. split; [exact Paid|]. split; [exact Done|]. split; [exact Seen|].
       split; [unfold clock, after; destruct (owns_storage err); lia|].
       unfold answer, rejected_answer. destruct (refusal (actual i) err (S f)) eqn:No.
       - exact (copied_error_charge _ _ _ _ _ _ No Cost).
       - split; [intros e Eq; discriminate Eq|]. exists err. now split. }
  right. exists t. split; [reflexivity|]. split; [exact Fit|]. split; [exact Exact|].
  pose proof (key_prepared (actual i) L a term ty n f w s t F Read Earlier Fit) as Key.
  unfold prepare_out in Key. set (key := key_cell t f).
  assert (Fresh : f < key) by (unfold key, key_cell, after; destruct (owns_storage (enc_of_term t)); lia).
  destruct (refusal (actual i) (enc_of_term t) (S f)) as [err|] eqn:No.
  - assert (Drop : passage (actual i) []
       (Unwound err (Automatic f :: F) (State (norm_memory L f t) key))
       (Unwound err K (State M key))).
    { unfold norm_memory. apply pass_drop.
      exact (release_raised (actual i) a N n M r key k K err Low Level Put). }
    pose proof (passage_join (actual i) _ _ _ [] _ Key Drop) as Exit. rewrite app_nil_r in Exit.
    destruct (Resume k K (State M key) (Thrown err) _ Exit)
      as (es & events & final & Cost & Paid & Walk & Done & Seen).
    exists es,events,final. split; [exact Walk|].
    split; [exact Cost|]. split; [exact Paid|]. split; [exact Done|]. split; [exact Seen|].
    split; [lia|]. exact (copied_error_charge _ _ _ _ _ _ No Cost).
  - destruct (Resume (fun _ => prepared_command a term ty n f key) (prepared_stack f key F)
        (State (prepared_memory L f w s t) (S key)) (Normal (RVal VUnit)) _ Key)
      as (es & events & final & Cost & Paid & Walk & Done & Seen).
    exists es,events,final. split; [exact Walk|].
    split; [exact Cost|]. split; [exact Paid|]. split; [exact Done|]. split; [exact Seen|].
    split; [exact Fresh|]. unfold prepared_memory, norm_memory. fold key. split.
    + apply NativeUnrTableBuildPrefix.builder_above; [|lia].
      apply NativeUnrTableBuildPrefix.builder_above; [|lia].
      exact (NativeUnrTableBuildPrefix.builder_scope M a ds limits G (S r) St n N Model ltac:(lia) Took).
    + split; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
      rewrite NativeCxxLogic.fetch_there by (change (f <> key); lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _).
Qed.

(* All three intervals run on the client up to the cache lookup or
   the early exit. The normalizer supplies its exact source trace. *)
Theorem value_prefix : forall i u sigma own h k K M n a term ty ds limits G r St x w s,
  let cmd := builder_value a term ty k in let origin := (sigma,Running cmd K (State M n)) in
  let start := at_host i sigma own h cmd K in let F := division_stack n k K in
  let next := after_frame a term ty n r in
  client_at i start origin -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  exists N pre events held,
    let target := (sigma,Running next F (frame_at a N n (has_level r))) in
    let point := at_host i sigma own held next F in
    took_level a M r N /\ prefix_walk start events point /\ requests pre = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) pre target /\ client_at i point target /\
    match r with
    | 0 => let c := S (S n) in
        value_exit_on prefix_walk i u origin pre point sigma own M n k K (diagnostic_cost c exhausted)
          (diagnostic_clock (actual i) c exhausted) (exhausted_answer (actual i) c)
    | S d =>
      exists es tau f prior returned,
        let resume := normalized_after a term ty n in
        let src := (tau,ends resume F (State (frame_heap a N n) f) prior) in
        let p := response_point (actual i) tau own returned resume F prior 0 in
        through_call i target (table_reply i u) es src /\
        through_call i origin (table_reply i u) (pre ++ es) src /\ client_at i p src /\
        (owed i -> fit (environment i) -> u = turn (actual i) ->
          prefix_walk start (events ++ es) p) /\
        S (S n) <= f /\ charged (actual i) prior (requests es) /\
        after_normal i u origin (pre ++ es) tau own returned M N n a term ty ds limits G d St f x w s k K prior
    end.
Proof.
  intros * At Model Term T Fit Ty Y.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (activate_client i u sigma own a term ty k K M n ds limits G r St x w s Below Model Term Ty)
    as (N & Take & Current & Away & Steps).
  destruct (Steps h At) as (pre & events & held & Walk & No & Free & Through & Seen).
  exists N,pre,events,held. split; [exact Take|]. split; [exact Walk|]. split; [exact No|].
  split; [exact Free|]. split; [exact Through|]. split; [exact Seen|].
  destruct r as [|r].
  - change (N = M) in Take. subst N.
    exact (no_value_level i u origin pre sigma own held M n a term ty k K Through Seen).
  - destruct (normal_client i u sigma own held a term (normalized_after a term ty n) F (frame_heap a N n) (S (S n))
        ds limits G r St x Seen Current (Away term _ T Term) Fit)
      as (es & tau & f & prior & returned & Run & Back & Physical & Later & Charge & Result).
    exists es,tau,f,prior,returned. split; [exact Run|].
    assert (Full : through_call i origin (table_reply i u) (pre ++ es)
        (tau,ends (normalized_after a term ty n) F (State (frame_heap a N n) f) prior)).
    { apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Run)]|].
      destruct prior; intros [Bad|Bad]; discriminate Bad. }
    split; [exact Full|]. split; [exact Back|]. split.
    { intros Ow Ready Turn. eapply walks_together; [exact Walk|exact (Physical Ow Ready Turn)]. }
    split; [exact Later|]. split; [exact Charge|].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below) as Early.
    apply normalized_continuation.
    + exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Below).
    + exact Later.
    + lia.
    + exact Model.
    + exact Take.
    + exact (Away ty _ Y Ty).
    + exact Full.
    + exact Back.
    + unfold requests in No |- *. rewrite flat_map_app,No. exact Charge.
    + exact Result.
Qed.
