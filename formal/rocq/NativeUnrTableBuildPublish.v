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
From CppL Require Import NativeUnrTableBuildWrapInsert.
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


Lemma drop_published : forall a M j v N ds L G budget St w s t e result,
  a < j -> wrap_outcome a ((j,v)::M) N ds L G budget St w s t e result ->
  exists Q, N = (j,v)::Q /\ wrap_outcome a M Q ds L G budget St w s t e result.
Proof.
  intros * Below H.
  destruct result as [[value|p|p]|err].
  1: destruct value.
  all: try solve [destruct H as [-> Reason];exists M;exact (conj eq_refl (conj eq_refl Reason))].
  destruct H as (Index & (cell & ->) & Builder & vec & Write).
  cbn [update] in Builder,Write |- *.
  rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Below)) in Builder,Write |- *.
  exists (update a cell M). split; [reflexivity|]. split; [exact Index|].
  split; [now exists cell|]. split.
  - exact (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Builder Below).
  - assert (Other : root (variables_at a) <> j) by exact (Nat.lt_neq _ _ Below).
    destruct (NativeKernelLinearRanges.assign_below _ _ _ _ _ _ _ Other Write) as (Q & Put & Eq).
    injection Eq as <-. now exists vec.
Qed.

Local Abbreviation index St := (List.length (Linear.svars St)).

(* On a successful call to centered, the constant assignment, wrap_range
   execution and binding of its result precede the variable push. Neither
   the read nor the expression cell belongs to the modified builder. *)
Theorem centered_published : forall i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D donor v e,
  let env := prepared_env a term ty n f key in
  let cmd := finite_store env d ret (RVal (V_wide z)) in
  let first := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State (expression_cells M d w s poly g rs 0) c)) in
  NativeCxxLogic.below d M -> S d < c -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ok w = true -> fits_wide z ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  every (fun x => fst x < index St) rs -> fetch M (at_cell f) = Some (norm_value v) ->
  NativeKernelTrees.term_fits v -> client_at i first origin ->
  exists b low high endc result N es events final,
    let k := wrap_answer env d b ret in let F := wrap_stack b K result in
    let finish := response_point (actual i) sigma own final k F result 0 in
    let P := expression_cells N d w s poly g rs z in
    let target := (sigma,ends k F (State (wrap_heap P b low high (index St) result) endc) result) in
    c <= b /\ wrap_index b <= endc /\ fits_wide low /\ fits_wide high /\
    wrap_outcome a M N ds limits G r St w s v e result /\
    physical_path first events finish /\ requests es = requests events /\ charged (actual i) result (requests es) /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target.
Proof.
  intros * Below Fresh Model Ty Width Zfit Held Small Bounds Norm Fit At.
  assert (OK : Syntax.int_ty_ok w s = true) by (unfold Syntax.int_ty_ok;now rewrite Width).
  destruct (centered_range i u sigma own h K M a term ty n f key d w s poly g rs c ret z
     ds limits G r St D donor Below Model Ty Width Zfit Held Small Bounds At)
    as (b & low & high & pre & out & start & Later & L & H & Path & No & Free & Through & Begin).
  set (P := expression_cells M d w s poly g rs z).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early. change (a < d) in Early.
  assert (Builder : NativeKernelLinear.builder_at P a ds limits G r St).
  { unfold P,expression_cells. apply builder_above; [apply builder_above; [exact Model|lia]|lia]. }
  assert (Ext : NativeCxxLogic.extends M P).
  { unfold P,expression_cells. do 2 (eapply NativeCxxLogic.extends_cons; [|exact Below|lia]).
    apply NativeCxxLogic.extends_refl. }
  assert (Low : NativeCxxLogic.below b P).
  { unfold P,expression_cells. do 2 (apply NativeCxxLogic.below_cons; [|lia]).
    eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  destruct (publish_wrap (actual i) P n a term ty f key d b ret K w s v low high ds limits G r St e
    Low Builder (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext)
    (NativeCxxLogic.fetch_extends _ _ _ _ Norm Ext) OK Fit L H)
    as (price & endc & result & U & Time & Charge & Changed & Passage).
  destruct (drop_published _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_lt_succ_r _ _ Early) Changed)
    as (V & -> & Next).
  destruct (drop_published _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Early Next) as (N & -> & Post).
  destruct (client_progress i origin pre u sigma own start _ _ _ _ _ _ _ _ _ Through Begin Passage)
    as (more & tail & final & Priced & Cost & Walk & Trace & Linked).
  exists b,low,high,endc,result,N,(pre ++ more),(out ++ tail),final.
  split; [exact Later|]. split; [exact Time|]. split; [exact L|]. split; [exact H|].
  split; [exact Post|]. split; [exact (physical_join _ _ _ _ _ Path (physical_client _ _ _ Walk))|].
  split; [unfold requests in *; now rewrite !flat_map_app,No,Free,Priced,Cost|].
  split; [unfold requests in *; now rewrite flat_map_app,No,Priced|]. exact (conj Trace Linked).
Qed.
