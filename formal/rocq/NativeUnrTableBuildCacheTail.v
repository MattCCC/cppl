(* Follow the wrap and the actual unbounded branch through the common
   emplace, return or unwind. *)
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

(* Walks before the copy have the same requests.  The newly chosen
   emplace policy is unchanged at all earlier clocks. *)
Lemma before_copy : forall i base sigma own h cmd F M c policy origin initial
    tau ret K N f result es events,
  let node := at_host i sigma own h cmd F in
  let next := (sigma,Running cmd F (State M c)) in
  physical_path initial events node -> requests events = requests es ->
  through_call i origin (table_reply i base) es next ->
  NativeUnrTableTurns.outside c f base policy ->
  cache_path i policy own next node tau ret K N f result ->
  cache_path i policy own origin initial tau ret K N f result.
Proof.
  intros * Path Cost Run Out (ns & fs & final & Rest & Copy & Cause & Paid & Real & Through & Ready).
  assert (Reached : course drawing reply event count (stepping i) (table_reply i policy) origin es next).
  { eapply (proj2 (proj2 (course_interval _ _ _ _ _ (proj1 Run)
      ltac:(intros [Bad|Bad];discriminate Bad)))).
    intros z [_ Bound]. unfold table_reply,reply_at. cbn [NativeCxxOrderBridge.turning turn].
    rewrite Out; [reflexivity|left;exact Bound]. }
  exists (es ++ ns),(events ++ fs),final.
  split; [eapply physical_join;eassumption|]. split.
  { destruct Copy as (before & copies & Logical & Physical).
    exists (requests es ++ before),copies.
    unfold requests in *. now rewrite !flat_map_app,Cost,Logical,Physical,!app_assoc. }
  split.
  { intros e (d & j & ask & In' & Reply). apply in_app_or in In' as [Prefix|Suffix].
    - destruct (causes_transfer events es Cost (actual i) e
        (ex_intro _ d (ex_intro _ j (ex_intro _ ask (conj Prefix Reply)))))
        as (l & p & need & Found & Answer).
      exists l,p,need. split; [apply in_or_app;now left|exact Answer].
    - destruct (Cause e (ex_intro _ d (ex_intro _ j (ex_intro _ ask (conj Suffix Reply)))))
        as (l & p & need & Found & Answer).
      exists l,p,need. split; [apply in_or_app;now right|exact Answer]. }
  split; [now apply paid_tail|]. split; [now apply paid_tail|].
  split; [apply keep_course|exact Ready].
  - eapply course_app; [exact Reached|exact (proj1 Through)].
  - destruct result;intros [Bad|Bad];discriminate Bad.
Qed.

Lemma no_store : forall i base sigma own ret K origin initial N d w s poly tag ys x env result,
  let F := expression_stack d K in
  let L := expression_cells N d w s poly tag ys x in
  let cont := NativeUnrTableBuildMonomials.after_range env ret d in
  bound_path i base sigma own cont F origin initial L result ->
  result <> Normal CNext ->
  exists f, cache_path i base own origin initial sigma ret K N f result.
Proof.
  intros * (f & es & events & last & Path & Cost & Run & Here & Price) Fail.
  exists f.
  refine (cache_retire i base own origin initial sigma ret K N f result es events last F cont L
    Path _ _ Price _ Run Here _).
  - exists (requests es),[]. rewrite app_nil_r. cbn [flat_map]. now rewrite app_nil_r.
  - exact (causes_transfer _ _ Cost _).
  - now rewrite Cost.
  - destruct result as [out|err].
    + destruct out;first [exfalso;apply Fail;reflexivity|apply pass_leave;apply pass_leave;apply resting].
    + apply pass_drop. apply pass_drop. apply resting.
Qed.

Lemma stored_range : forall i base sigma own K M a term ty n f key ret d w s v poly tag ys x
    ds limits G budget St extra D b te B m (op part : nat) cq gq t origin initial,
  let env := prepared_env a term ty n f key in
  let L := expression_cells M d w s poly tag ys x in
  let cont := NativeUnrTableBuildMonomials.after_range env ret d in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  holds_terms D te ys -> NativeCxxLogic.below b D ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t ->
  bound_path i base sigma own cont (expression_stack d K) origin initial L (Normal CNext) ->
  exists full policy tau N nextc r t',
    NativeUnrTableTurns.outside (count origin) nextc base policy /\ count origin <= nextc /\
    cache_path i policy own origin initial tau ret K N nextc (saved_return ys x r) /\
    cache_record i a M N ds limits G budget St w s v ys x cq gq t' full (term_image m te) r.
Proof.
  intros i base sigma own K M a term ty n f key ret d w s v poly tag ys x
    ds limits G budget St extra D b te B m op part cq gq t origin initial env L cont
    Below Builder Room Bound Good Key Held Small Link
    (c & es & events & last & Path & Cost & Run & Here & _).
  destruct (store_after_read i base sigma own last K M a term ty n f key ret d w s v poly tag
    ys x c ds limits G budget St extra D b te B m op part cq gq t
    Below Builder Room Bound Good Key Held Small Link Here)
    as (full & policy & tau & N & nextc & r & t' & Out & Time & Suffix & Update).
  assert (Prev : count origin <= c).
  { exact (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Run)
      ltac:(intros [Bad|Bad];discriminate Bad)))). }
  exists full,policy,tau,N,nextc,r,t'.
  split; [intros z Gap;apply Out;lia|]. split; [lia|]. split; [|exact Update].
  exact (before_copy i base sigma own last (after_read env ret d) (expression_stack d K) L c
    policy origin initial tau ret K N nextc (saved_return ys x r) es events Path Cost Run Out Suffix).
Qed.
