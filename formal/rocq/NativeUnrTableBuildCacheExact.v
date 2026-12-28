(* The exact tail reads the polynomial's own constant.  Other exits
   without a value to store retire the two active locals. *)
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
From CppL Require Import NativeUnrTableBuildCacheFinite.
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
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Lemma failed_terms : forall i base sigma own ret K origin initial N d w s poly tag ys x env exact result,
  let F := expression_stack d K in let L := expression_cells N d w s poly tag ys x in
  bound_path i base sigma own (Monomial.after_terms env ret d exact) F origin initial L result ->
  result <> Normal CNext ->
  exists f, cache_path i base own origin initial sigma ret K N f result.
Proof.
  intros * Path Fail.
  refine (no_store i base sigma own ret K origin initial N d w s poly tag ys x env result _ Fail).
  destruct result as [out|error]; [destruct out|];first [exact Path|contradiction].
Qed.

Lemma exact_stored : forall E M n a term ty f key d K w s poly tag ys c ret,
  let z := snd poly in
  let L := expression_cells M d w s poly tag ys 0 in let env := prepared_env a term ty n f key in
  fits_wide z ->
  passage E [] (Running (Monomial.after_terms env ret d true CNext) K (State L c))
    (Running (after_read env ret d) K (State (expression_cells M d w s poly tag ys z) c)).
Proof.
  intros * Wide.
  assert (Read : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w s poly))).
  { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  assert (Const : fetch L (constant_at d) = Some (V_wide z)).
  { unfold fetch. change (root _) with d. rewrite Read. reflexivity. }
  assert (Root : fetch L (at_cell (S d)) = Some (enc_expression ys 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Root eq_refl) as Old.
  assert (Arrow : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "read" []) = false)
    by (vm_compute;reflexivity).
  expose_source. rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  eapply pass_load; [exact Const|reflexivity|reflexivity|expose_source].
  eapply pass_peek; [exact Old|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide)).
  eapply pass_write; [exact Root|reflexivity|apply NativeCxxLogic.assign_here;reflexivity|apply resting].
Qed.

Theorem exact_saved : forall i base sigma own h K M a term ty n f key ret d w s v poly tag ys c
    ds limits G budget St extra D b te B m (op part : nat) cq gq t,
  let env := prepared_env a term ty n f key in let z := snd poly in
  let code := Monomial.after_terms env ret d true CNext in let F := expression_stack d K in
  let P := expression_cells M d w s poly tag ys 0 in
  let origin := (sigma,Running code F (State P c)) in
  let initial := at_host i sigma own h code F in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  holds_terms D te ys -> NativeCxxLogic.below b D -> fits_wide z ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i initial origin ->
  exists full policy tau N nextc r t',
    NativeUnrTableTurns.outside c nextc base policy /\ c <= nextc /\
    cache_path i policy own origin initial tau ret K N nextc (saved_return ys z r) /\
    cache_record i a M N ds limits G budget St w s v ys z cq gq t' full (term_image m te) r.
Proof.
  intros i base sigma own h K M a term ty n f key ret d w s v poly tag ys c
    ds limits G budget St extra D b te B m op part cq gq t env z code F P origin initial
    Below Builder Room Bound Good Key Held Small Wide Link At.
  set (L := expression_cells M d w s poly tag ys z).
  destruct (reads_client i base sigma own code F (State P c) (after_read env ret d) F (State L c)
    (exact_stored _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Wide) h At)
    as (es & fs & last & Path & No & Free & Run & Here).
  destruct (store_after_read i base sigma own last K M a term ty n f key ret d w s v poly tag ys
    z c ds limits G budget St extra D b te B m op part cq gq t Below Builder Room Bound Good
    Key Held Small Link Here)
    as (full & policy & tau & N & nextc & r & t' & Out & Time & Suffix & Update).
  exists full,policy,tau,N,nextc,r,t'.
  split; [exact Out|]. split; [exact Time|]. split; [|exact Update].
  exact (before_copy i base sigma own last (after_read env ret d) F L c policy origin initial
    tau ret K N nextc (saved_return ys z r) es fs Path (eq_trans Free (eq_sym No)) Run Out Suffix).
Qed.
