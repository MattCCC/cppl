(* Finish Builder::value at the actual range continuation. The loop
   and the copy can select independently ordered comparisons. *)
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
From CppL Require Import NativeUnrTableBuildReturn NativeUnrTableBuildCacheFinite.
From CppL Require Import NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableBuildCacheScalar NativeUnrTableBuildCacheExact.
Module Monomial := NativeUnrTableBuildMonomials.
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

Lemma join_cache : forall i base sigma own h cmd F M c next_policy origin initial
    tau ret K N f result es events,
  let node := at_host i sigma own h cmd F in
  let next := (sigma,Running cmd F (State M c)) in
  physical_path initial events node -> requests events = requests es ->
  through_call i origin (table_reply i base) es next ->
  cache_path i next_policy own next node tau ret K N f result ->
  exists policy, cache_path i policy own origin initial tau ret K N f result.
Proof.
  intros * Path Cost Run (ns & fs & final & Rest & Copy & _ & Paid & Real & Through & Ready).
  destruct (NativeUnrTablePathRepeat.join_choices _ _ _ _ _ _ _ _ Run Through
    ltac:(destruct result;intros [Lost|Lost];discriminate Lost)) as [policy Joined].
  assert (Price : copy_cost (actual i) (es ++ ns) (events ++ fs)).
  { destruct Copy as (before & copies & Logical & Physical).
    exists (requests es ++ before),copies.
    unfold requests in *. now rewrite !flat_map_app,Cost,Logical,Physical,!app_assoc. }
  exists policy,(es ++ ns),(events ++ fs),final.
  split; [eapply physical_join;eassumption|]. split; [exact Price|].
  split; [exact (refused_copy _ _ _ _ _ _ _ _ (course_runs _ _ _ _ _ _ _ (proj1 Joined)) Price)|].
  split; [now apply paid_tail|]. split; [now apply paid_tail|exact (conj Joined Ready)].
Qed.

Definition terms_return i a M N ds limits G r St cq gq w s v e rs z cq_terms status result :=
  match status with
  | Normal CNext =>
    NativeKernelLinearMembers.moved a M N /\
    if Nat.eqb w 0 then
      exists full t' tree answer,
        result = saved_return rs z answer /\
        cache_record i a M N ds limits G r St w s v rs z cq gq t' full tree answer
    else finite_update i a M N ds limits G r St cq gq w s v e rs (Linear.centered w z) cq_terms result
  | _ => N = M /\ result = status
  end.

Theorem completed_terms : forall i base sigma own K M a term ty n f key ret d w s v poly tag rs
    ds limits G r St D cq_terms donor e extra B m (op part : nat) cq gq t origin initial status,
  let env := prepared_env a term ty n f key in let z := snd poly in
  let cont := Monomial.after_terms env ret d (Nat.eqb w 0) in
  let F := expression_stack d K in let L := expression_cells M d w s poly tag rs 0 in
  bound_path i base sigma own cont F origin initial L status ->
  (status = Normal CNext ->
    owed i /\ fit (environment i) /\ NativeCxxLogic.below d M /\
    NativeKernelLinear.builder_at M a ds limits G r St /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\ Syntax.int_ty_ok w s = true /\ fits_wide z /\
    natural_table T_terms D cq_terms 0 donor (map fst rs) /\ rows donor = enc_terms rs /\ rows_fit rs /\
    NativeUnrTablePathCoverage.cache_room extra St /\ (Z.of_nat extra <= 3 * 2 ^ 63)%Z /\
    NativeKernelTrees.term_fits v /\ fetch M (at_cell key) = Some (enc_typed w s v) /\
    NativeUnrTableValueLookup.cache_link a M B m cq gq t /\
    (w <> 0 -> every (fun x => fst x < index St) rs /\ fetch M (at_cell f) = Some (norm_value v) /\
        expr_equiv rs (Linear.centered w z) e)) ->
  exists policy tau N nextc result,
    count origin <= nextc /\ cache_path i policy own origin initial tau ret K N nextc result /\
    terms_return i a M N ds limits G r St cq gq w s v e rs z cq_terms status result.
Proof.
  intros i base sigma own K M a term ty n f key ret d w s v poly tag rs
    ds limits G r St D cq_terms donor e extra B m op part cq gq t origin initial status
    env z cont F L Prefix Data.
  assert (Next : status = Normal CNext \/ status <> Normal CNext).
  { destruct status as [out|error]; [destruct out|];first [left;reflexivity|right;discriminate]. }
  destruct Next as [->|Fail].
  2: { destruct (failed_terms i base sigma own ret K origin initial M d w s poly tag rs 0 env
         (Nat.eqb w 0) status Prefix Fail) as [endc Exit].
       exists base,sigma,M,endc,status. split; [exact (cache_time _ _ _ _ _ _ _ _ _ _ _ Exit)|].
       split; [exact Exit|]. destruct status as [out|error]; [destruct out|];first [contradiction|now split]. }
  destruct (Data eq_refl) as (Ow & Fit & Below & Builder & Ty & Other & OK & Wide & Table &
    Rows & Size & Room & Bound & VF & Key & Link & Finite).
  destruct Prefix as (c & es & events & last & Path & Cost & Run & Here & _).
  unfold terms_return,cont in *. destruct (Nat.eqb w 0) eqn:Test.
  - pose proof (held_table _ _ _ _ _ _ Table Rows Size) as Held.
    pose proof (NativeKernelLinearConstraints.type_width _ _ OK) as W.
    destruct (exact_saved i base sigma own last K M a term ty n f key ret d w s v poly tag rs c
      ds limits G r St extra (memory (blocks D)) (next (blocks D)) donor B m op part cq gq t
      Below Builder Room Bound (conj W VF) Key Held (proj2 (proj2 (proj2 (proj2 Table)))) Wide Link Here)
      as (full & next_policy & tau & N & nextc & answer & t' & _ & _ & Suffix & Update).
    destruct (join_cache i base sigma own last (Monomial.after_terms env ret d true CNext)
      F L c next_policy origin initial tau ret K N nextc (saved_return rs z answer)
      es events Path Cost Run Suffix) as [policy Joined].
    exists policy,tau,N,nextc,(saved_return rs z answer).
    split; [exact (cache_time _ _ _ _ _ _ _ _ _ _ _ Joined)|]. split; [exact Joined|].
    split; [exact (proj1 (proj1 Update))|].
    exists full,t',(term_image m donor),answer. exact (conj eq_refl Update).
  - destruct (Finite (proj1 (Nat.eqb_neq _ _) Test)) as (Small & Norm & Expr).
    assert (Width : Syntax.int_ok w = true)
      by (unfold Syntax.int_ty_ok in OK;now rewrite Test,andb_false_l,orb_false_r in OK).
    destruct (centered_saved i sigma own last K M a term ty n f key d w s poly tag rs c ret
      ds limits G r St D cq_terms donor v e extra B m op part cq gq t
      Ow Fit Below Builder Ty Other Width Wide Table Rows Size Small Norm VF Expr Room Bound Key Link Here)
      as (next_policy & tau & N & nextc & result & _ & _ & Suffix & Update).
    destruct (join_cache i base sigma own last (Monomial.after_terms env ret d false CNext)
      F L c next_policy origin initial tau ret K N nextc result es events Path Cost Run Suffix)
      as [policy Joined].
    exists policy,tau,N,nextc,result.
    split; [exact (cache_time _ _ _ _ _ _ _ _ _ _ _ Joined)|exact (conj Joined Update)].
Qed.

(* The single-factor branch skips both loops.  Its after_case is the
   same continuation as after_range once the status is known. *)
Theorem single_saved : forall i base sigma own K M a term ty n f key ret d w s v poly tag ix
    ds limits G r St extra D b donor B m (op part : nat) cq gq t origin initial,
  let env := prepared_env a term ty n f key in let rs := [(ix,1%Z)] in
  let L := expression_cells M d w s poly tag rs 0 in
  bound_path i base sigma own (Monomial.after_case env ret d) (expression_stack d K)
      origin initial L (Normal CNext) ->
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits v ->
  fetch M (at_cell key) = Some (enc_typed w s v) ->
  holds_terms D donor rs -> NativeCxxLogic.below b D ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t ->
  exists full policy tau N nextc answer t',
    count origin <= nextc /\
    cache_path i policy own origin initial tau ret K N nextc (saved_return rs 0 answer) /\
    cache_record i a M N ds limits G r St w s v rs 0 cq gq t' full (term_image m donor) answer /\
    (forall x, answer = Normal x -> LinearConsistency.described St w s v (Linear.evar ix) ->
      NativeKernelLinear.builder_at N a ds limits G r
        (Linear.with_value St w s v (Linear.evar ix))).
Proof.
  intros i base sigma own K M a term ty n f key ret d w s v poly tag ix
    ds limits G r St extra D b donor B m op part cq gq t origin initial env rs L
    Path Below Builder Room Bound OK VF Key Held Small Link.
  pose proof (NativeKernelLinearConstraints.type_width _ _ OK) as W.
  destruct (stored_range i base sigma own K M a term ty n f key ret d w s v poly tag rs 0
    ds limits G r St extra D b donor B m op part cq gq t origin initial
    Below Builder Room Bound (conj W VF) Key Held Small Link Path)
    as (full & policy & tau & N & nextc & answer & t' & _ & Time & Exit & Record).
  exists full,policy,tau,N,nextc,answer,t'.
  split; [exact Time|]. split; [exact Exit|]. split; [exact Record|].
  intros x -> Desc. destruct Record as (_ & _ & _ & _ & _ & Model).
  apply Model; [repeat constructor|exact Desc|exact OK|unfold fits_wide;lia].
Qed.
