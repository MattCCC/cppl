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
From CppL Require Import NativeUnrTableBuildPush NativeUnrTableSubtractLoop NativeUnrTablePathSingleton NativeUnrTableNaturalInsert NativeUnrTableSubtractCopy.
From CppL Require NativeKernelLogic NativeUnrTablePathWrapText NativeUnrTablePathWrapTerm.
From CppL Require Import NativeUnrTableBuildWrapInsert NativeUnrTableBuildPublish
  NativeUnrTableRegistrationBound NativeUnrTableBuildConstrain NativeUnrTableBuildLimitText
  NativeUnrTableBuildLimitRun NativeUnrTableScaleInvocation NativeUnrTableFinishText NativeUnrTableFinishInvocation.
From CppL Require Semantics NativeUnrTablePathCoverage NativeUnrTableCombination.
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


Local Abbreviation index St := (List.length (Linear.svars St)).
Local Abbreviation modulus := NativeUnrTablePathWrapText.negative_modulus.

Definition wrap_exception E n msg : ending control :=
  match serve E (S n) 0 [Text (String.length msg)] with
  | Some err => Thrown err
  | None => Normal (CReturn (diagnostic_value msg))
  end.

Lemma bound_body : forall E M n a term ty f key d b ret K c H g cs,
  let env := prepared_env a term ty n f key in let F := registration_stack b K in
  lookup a M = Some (Cell g (around H cs)) ->
  exists k,
    passage E [] (Running (wrap_bound env d b ret) F (State M c))
      (Running (limit_call a (at_cell (S d)) ty k) F (State M c)) /\
    forall N l h ix m,
      let L := registration_cells N b l h ix in
      passage E [] (Running (k (accepted VUnit)) F (State L m))
        (Running (ret CNext) K (State N (S m))) /\
      forall msg, msg <> "" ->
      passage E (diagnostic_cost (S m) msg)
        (Running (k (rejected (NativeKernelSubtractDiagnostic.malformed msg))) F (State L m))
        (step_finish ret K (State N (S (S m))) (wrap_exception E m msg)).
Proof.
  intros * Get.
  eexists. split.
  - expose_source. eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|apply resting].
  - intros. split.
    + expose_source. apply pass_begin. expose_source.
      eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      apply pass_leave. expose_source. apply pass_leave. expose_source. apply pass_leave. apply resting.
    + intros msg Nonempty. destruct msg as [|ch rest]; [contradiction|].
      expose_source. apply pass_begin. expose_source.
      eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      error_member "bounded".
      eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
      eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed (String ch rest)).
      { unfold fetch; cbn [tick born memory next root extend at_cell].
        rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      { reflexivity. } { reflexivity. }
      expose_source. apply pass_acquire. cbn [born memory next].
      unfold wrap_exception.
      change (copy_needs (NativeKernelSubtractDiagnostic.malformed (String ch rest)))
        with [Text (String.length (String ch rest))].
      destruct (serve E (S m) 0 [Text (String.length (String ch rest))]).
      * apply pass_drop,pass_drop,pass_drop,resting.
      * expose_source. apply pass_leave. expose_source. apply pass_leave. expose_source. apply pass_leave. apply resting.
Qed.

Lemma builder_arranged : forall ds L G a M r St,
  NativeKernelLinear.builder_at M a ds L G r St -> arranged a M.
Proof.
  intros * Model.
  destruct (NativeKernelLinearConstraints.builder_at_open ds L G _ _ _ _ Model)
    as (g & pc & pl & lv & vs & vt & xt & dt & rt & Read & _).
  unfold enc_builder,enc_system in Read.
  unfold arranged. refine (ex_intro _ g (ex_intro _ (Surroundings _ _ _ _ _ _ _) (ex_intro _ _ _))).
  exact Read.
Qed.

Definition wrap_kind result :=
  match result with
  | Normal CNext => True
  | Normal (CReturn v) => exists msg, v = diagnostic_value msg /\
       (msg = constant_message \/ msg = overflow_text)
  | Thrown _ => True
  | _ => False
  end.

Definition bound_path i u sigma own ret K origin initial N :=
  fun result : ending control =>
    exists f es events final,
      let target := (sigma,step_finish ret K (State N f) result) in
      let finish := step_client i sigma own final ret K result in
      physical_path initial events finish /\ requests events = requests es /\
      through_call i origin (table_reply i u) es target /\ client_at i finish target /\
      charged (actual i) result (requests es).

Lemma wrapped_control : forall i u sigma own ret K origin initial N result
     es events h k F L c r f price,
  let node := response_point (actual i) sigma own h k F r 0 in
  let next := (sigma,ends k F (State L c) r) in
  physical_path initial events node -> requests events = requests es ->
  through_call i origin (table_reply i u) es next -> client_at i node next ->
  passage (actual i) price (snd next) (step_finish ret K (State N f) result) ->
  charged (actual i) result (requests es ++ price) ->
  bound_path i u sigma own ret K origin initial N result.
Proof.
  intros * Path Cost Run At Step Paid.
  set (next_ret := NativeUnrTableCombination.sum_resumed ret result).
  set (answer := NativeUnrTableCombination.sum_reply result).
  assert (Exit : passage (actual i) price (snd next) (ends next_ret K (State N f) answer))
    by (destruct result; exact Step).
  destruct (response_progress i origin es u sigma own h k F L c r next_ret K
      (State N f) answer price Run At Exit)
      as (ns & fs & final & Bill & Same & Rest & Through & Ready).
  pose proof (physical_join _ _ _ _ _ Path (physical_client _ _ _ Rest)) as Walk.
  exists f,(es ++ ns),(events ++ fs),final.
  split; [destruct result;exact Walk|].
  split; [unfold requests in *;now rewrite !flat_map_app,Cost,Bill,Same|].
  split; [destruct result;exact Through|]. split; [destruct result;exact Ready|].
  unfold requests in *. now rewrite flat_map_app,Bill.
Qed.

Lemma wrapped_prefix : forall i u sigma own ret K origin initial N result
    middle point es events,
  physical_path initial events point -> requests events = requests es ->
  through_call i origin (table_reply i u) es middle ->
  bound_path i u sigma own ret K middle point N result ->
  bound_path i u sigma own ret K origin initial N result.
Proof.
  intros * Path Cost Run (f & ns & fs & final & Rest & Same & Through & Ready & Paid).
  exists f,(es ++ ns),(events ++ fs),final.
  split; [eapply physical_join; eassumption|].
  split; [unfold requests in *;now rewrite !flat_map_app,Cost,Same|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Run)|exact (proj1 Through)]|].
    destruct result;intros [Bad|Bad];discriminate Bad. }
  split; [exact Ready|]. now apply paid_tail.
Qed.

Definition constraints_only a M N :=
  exists H g cs gen ys, lookup a M = Some (Cell g (around H cs)) /\
    N = update a (Cell gen (around H ys)) M.

Lemma wrap_expression_read : forall M d b w s poly g rs z l high ix,
  S d < b ->
  fetch (wrap_frame M d w s poly g rs z b l high ix) (at_cell (S d)) =
  Some (enc_expression rs z).
Proof.
  intros * Fresh.
  unfold wrap_frame,registration_cells,range_cells.
  rewrite NativeCxxLogic.fetch_there by (change (S d <> S (S b));lia).
  rewrite NativeCxxLogic.fetch_there by (change (S d <> b);lia).
  exact (NativeCxxLogic.fetch_here _ _ _ [] _).
Qed.

Lemma wrap_type_read : forall M d b w s poly g rs z l high ix ty,
  NativeCxxLogic.below d M -> S d < b -> fetch M ty = Some (type_value w s) ->
  fetch (wrap_frame M d w s poly g rs z b l high ix) ty = Some (type_value w s).
Proof.
  intros * Below Fresh Ty. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
  unfold wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
  now rewrite !NativeCxxLogic.fetch_there by lia.
Qed.

(* Once the constraints return, the local index and the decomposition
   backing the range disappear in both the success and failure cases. *)
Theorem wrap_bounded : forall i u sigma own h K M a term ty n f key d w s poly g rs z
    b l high ix c ret D donor ds limits G r St e,
  let env := prepared_env a term ty n f key in let F := registration_stack b K in
  let L := wrap_frame M d w s poly g rs z b l high ix in
  let cmd := wrap_bound env d b ret in
  let first := at_host i sigma own h cmd F in let origin := (sigma,Running cmd F (State L c)) in
  NativeCxxLogic.below d M -> S d < b -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ok w = true ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide z -> expr_equiv rs z e -> client_at i first origin ->
  exists N result,
    bound_path i u sigma own ret K origin first (expression_cells N d w s poly g rs z) result /\
    wrap_kind result /\ constraints_only a M N /\
    (result = Normal CNext -> NativeKernelLinear.builder_at N a ds limits G r (Linear.bound St e w s)).
Proof.
  intros * Below Fresh Model Ty Other Width Held Small Fit Expr At.
  destruct (builder_arranged _ _ _ _ _ _ _ Model) as (v & H & cs & Old).
  pose proof (Below _ _ Old) as Early.
  assert (Cur : lookup a L = Some (Cell v (around H cs))).
  { unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (bound_body (actual i) L n a term ty f key d b ret K c H v cs Cur)
    as (k & Start & After).
  destruct (reads_client i u sigma own _ _ _ _ _ _ Start h At)
    as (pre & out & front & First & No & Free & Trace & Link).
  destruct (limit_invoked i u sigma own front F L a (at_cell (S d)) ty c w s H v cs z rs k D donor
    Cur (wrap_expression_read _ _ _ _ _ _ _ _ _ _ _ _ Fresh) ltac:(change (S d <> a);lia)
    (wrap_type_read _ _ _ _ _ _ _ _ _ _ _ _ _ Below Fresh Ty) Other Width Held Small Fit Link)
   as (L' & m & result & es & events & last & Path & Cost & Through & Ready & Paid & Reply & j & ys & -> & End).
  set (N := update a (Cell j (around H ys)) M).
  assert (Only : constraints_only a M N)
    by (exists H,v,cs,j,ys;exact (conj Old eq_refl)).
  set (P := expression_cells N d w s poly g rs z).
  assert (Strip : update a (Cell j (around H ys)) L = registration_cells P b l high ix).
  { unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
    now rewrite !NativeUnrTableTree.update_cons_ne by lia. }
  rewrite Strip in Through,Ready.
  specialize (After P l high ix m). destruct After as (OK & Failed).
  exists N.
  destruct result as [answer|err].
  - destruct Reply as [->|(msg & -> & Kind)].
    + exists (Normal CNext). split.
      * refine (wrapped_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
        refine (wrapped_control i u sigma own ret K _ _ P (Normal CNext)
          _ _ _ _ _ _ _ _ (S m) [] Path Cost Through Ready OK _).
        intros err Bad;discriminate Bad.
      * split; [exact I|]. split; [exact Only|]. intros _.
        destruct Held as (_ & _ & _ & _ & Rows & _).
        exact (limit_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Model Old Expr Rows Width (End eq_refl)).
    + exists (wrap_exception (actual i) m msg). split.
      * refine (wrapped_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
        refine (wrapped_control i u sigma own ret K _ _ P (wrap_exception (actual i) m msg)
          _ _ _ _ _ _ _ _ (S (S m)) _ Path Cost Through Ready
          (Failed msg ltac:(destruct Kind as [->| ->];discriminate)) _).
        unfold wrap_exception. destruct (serve (actual i) (S m) 0 _) eqn:Denied.
        -- intros err Bad _. injection Bad as <-. do 3 eexists.
           split; [apply in_or_app;right;now left|exact Denied].
        -- intros err Bad. discriminate Bad.
      * split.
        -- unfold wrap_exception. destruct (serve (actual i) (S m) 0 _);[exact I|].
           exists msg. now split.
        -- split;[exact Only|]. unfold wrap_exception. destruct (serve (actual i) (S m) 0 _);discriminate.
  - exists (Thrown err). split.
    + refine (wrapped_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
      refine (wrapped_control i u sigma own ret K _ _ P (Thrown err)
        _ _ _ _ _ _ _ _ m [] Path Cost Through Ready _ _).
      * apply pass_drop,pass_drop,resting.
      * rewrite app_nil_r. intros ex Eq Err. injection Eq as <-. exact (Paid err eq_refl Err).
    + split;[exact I|]. split;[exact Only|discriminate].
Qed.
