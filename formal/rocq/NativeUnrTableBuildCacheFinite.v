(* The machine-width branch of Builder::value from centered through
   the actual return of the expression and retirement of both locals. *)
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
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildCached NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapEnd NativeUnrTableBuildPush NativeUnrTableBuildWrapInsert.
From CppL Require NativeUnrTableBuildMonomials NativeUnrTablePathMove Semantics.
From CppL Require Import NativeUnrTableBuildCacheTail.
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

Local Abbreviation index St := (List.length (Linear.svars St)).

Lemma cache_time : forall i u own origin initial tau ret K N f result,
  cache_path i u own origin initial tau ret K N f result -> count origin <= f.
Proof.
  intros * (es & fs & last & _ & _ & _ & _ & _ & Run & _).
  destruct result; exact (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Run)
    ltac:(intros [Lost|Lost];discriminate Lost)))).
Qed.

Lemma cache_preserved : forall a M P B m cq gq t,
  NativeUnrTableValueLookup.cache_link a M B m cq gq t ->
  published_constraints a M P ->
  NativeUnrTableValueLookup.cache_link a P B m cq gq t.
Proof.
  intros * (Table & Below & rows & Kept & Values) Published.
  split; [exact Table|]. split; [exact Below|]. exists rows. split; [exact Kept|].
  unfold values_field. rewrite (published_field _ _ _ F_values_ Published ltac:(now left)). exact Values.
Qed.

Definition finite_update i a M N ds limits G r St cq gq w s v e rs z cq_terms result :=
  let Zs := finite_rows rs (index St) w in
  let S1 := wrapped_state St w s v e in let out := wrapped_expr e (index St) w in
  (result <> Normal CNext /\ wrap_finished result /\ (N = M \/ published_constraints a M N) /\
   exists old tree keys ys, natural_table T_terms old cq_terms 0 tree keys /\
     holds_terms (memory (blocks old)) tree ys /\
     forall pending, NativeUnrTableSubtractRelease.released (actual i) old cq_terms tree pending) \/
  (exists P full tree t' answer,
    result = saved_return Zs z answer /\ published_constraints a M P /\
    NativeKernelLinear.builder_at P a ds limits G r S1 /\
    cache_record i a P N ds limits G r S1 w s v Zs z cq gq t' full tree answer /\
    (forall x, answer = Normal x -> expr_same rs z e ->
       LinearConsistency.described S1 w s v out ->
       NativeKernelLinear.builder_at N a ds limits G r (Linear.with_value S1 w s v out))).

Theorem finite_saved : forall i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D cq_terms donor v e extra B m (op part : nat) cq gq t,
  let env := prepared_env a term ty n f key in
  let cont := NativeUnrTableBuildMonomials.after_range env ret d in
  let cmd := finite_store env d cont (RVal (V_wide z)) in
  let F := expression_stack d K in
  let first := at_host i sigma own h cmd F in
  let origin := (sigma,Running cmd F (State (expression_cells M d w s poly g rs 0) c)) in
  NativeCxxLogic.below d M -> S d < c -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ok w = true -> fits_wide z ->
  natural_table T_terms D cq_terms 0 donor (map fst rs) -> rows donor = enc_terms rs -> rows_fit rs ->
  every (fun x => fst x < index St) rs -> fetch M (at_cell f) = Some (norm_value v) ->
  NativeKernelTrees.term_fits v -> expr_equiv rs z e ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  fetch M (at_cell key) = Some (enc_typed w s v) ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i first origin ->
  exists policy tau N nextc result,
    NativeUnrTableTurns.outside c nextc u policy /\ c <= nextc /\
    cache_path i policy own origin first tau ret K N nextc result /\
    NativeKernelLinearMembers.moved a M N /\
    finite_update i a M N ds limits G r St cq gq w s v e rs z cq_terms result.
Proof.
  intros i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D cq_terms donor v e extra B m op part cq gq t
    env cont cmd F first origin
    Below Fresh Model Ty Other Width Wide Table Rows Fit Small Norm VF Expr Room Bound Key Link At.
  destruct (NativeUnrTableBuildWrapEnd.finite_tail i u sigma own h F M a term ty n f key d
      w s poly g rs c cont z ds limits G r St D cq_terms donor v e
      Below Fresh Model Ty Other Width Wide Table Rows Fit Small Norm VF Expr At)
    as (full & tree & keys & tag & ys & P & answer & Steps & Kind & Moved & Changes & Natural & Held & More).
  assert (Next : answer = Normal CNext \/ answer <> Normal CNext).
  { destruct answer as [out|error]; [destruct out|];first [left;reflexivity|right;discriminate]. }
  destruct Next as [->|Stop].
  - destruct (More eq_refl) as (-> & Same & Published & After).
    assert (Apart : key <> a).
    { intros ->. destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
        as (gen & pc & pl & lv & hints & vt & xt & dt & rt & Obj & _).
      unfold fetch in Key. change (root _) with a in Key. rewrite Obj in Key. discriminate Key. }
    assert (Base : NativeCxxLogic.below d P /\ fetch P (at_cell key) = Some (enc_typed w s v)).
    { destruct Moved as [cell ->]. split; [now apply NativeCxxHeapLogic.below_update|].
      unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. }
    assert (OK : Syntax.int_ty_ok w s = true) by (unfold Syntax.int_ty_ok;now rewrite Width).
    pose proof (NativeKernelLinearConstraints.type_width _ _ OK) as W.
    destruct (stored_range i u sigma own K P a term ty n f key ret d w s v poly tag
      (finite_rows rs (index St) w) z ds limits G r (wrapped_state St w s v e) extra
      (memory (blocks full)) (next (blocks full)) tree B m op part cq gq t origin first
      (proj1 Base) After (wrapped_room _ _ _ _ _ _ Room) Bound (conj W VF) (proj2 Base)
      Held (proj2 (proj2 (proj2 (proj2 Natural)))) (cache_preserved _ _ _ _ _ _ _ _ Link Published) Steps)
      as (final & policy & tau & N & nextc & response & t' & Out & Time & Path & Record).
    exists policy,tau,N,nextc,(saved_return (finite_rows rs (index St) w) z response).
    split; [exact Out|]. split; [exact Time|]. split; [exact Path|]. split.
    + destruct (proj1 (proj1 Record)) as [cl ->]. now apply NativeKernelLinearMembers.moved_step.
    + right. exists P,final,(term_image m tree),t',response. split; [reflexivity|].
      split; [exact Published|]. split; [exact After|]. split; [exact Record|].
      intros x -> (_ & Perm & _) Desc.
      destruct Record as (_ & _ & _ & _ & _ & Completed).
      apply Completed; [|exact Desc|exact OK|exact Wide].
      destruct Same as (Inc & _ & Const). split; [exact Inc|]. split; [|exact Const].
      unfold finite_rows,wrapped_expr. cbn [Linear.eplus Linear.eterms].
      apply Permutation_app_tail. exact Perm.
  - destruct (no_store i u sigma own ret K origin first P d w s poly tag ys z env answer Steps Stop)
      as (endc & Finished).
    exists u,sigma,P,endc,answer. split; [intros z' _;reflexivity|]. split.
    + exact (cache_time _ _ _ _ _ _ _ _ _ _ _ Finished).
    + split; [exact Finished|]. split; [exact Moved|]. left.
      split; [exact Stop|]. split; [exact Kind|]. split; [exact Changes|]. exists full,tree,keys,ys.
      split; [exact Natural|]. split; [exact Held|]. intro pending. exact (NativeUnrTableSubtractRelease.release_result _ _ _ _ _ _ _ Natural Held).
Qed.
