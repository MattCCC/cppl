From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableSource NativeUnrTableRank NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators NativeUnrTablePathEmplace NativeUnrTableValuesPhysical NativeUnrTableValuesClient.
From CppL Require Import NativeUnrTableValuesReceipt NativeUnrTableRecorded NativeUnrTableValuesDispatch
  NativeUnrTableDelivery.
From CppL Require NativeUnrTablePathCoverage NativeUnrTableEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Module B := NativeUnrBufferEndpoint.
Module Host := NativeUnrTableEndpoint.

Theorem values_return : forall i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K limit init old,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room limit st -> (Z.of_nat limit <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv ->
  fetch M expr = Some ex -> holds_terms B te rows ->
  let first := at_host i sigma own h cmd K in
  ready i -> B.observes i first start ->
  reaches drawing reply event count (stepping i) old (begun i init) start ->
  exists full es fs tau saved N f r rs' t' g',
    let A := expression_locals M idx te x in
    let site_at := Site p cq (State A c) (State B m) op part in
    let after := Site p cq (State A c) (blocks full) (operation full) (asked full) in
    let target := (tau,ends k K (State N f) r) in
    let d := next (client full) in
    let last := response_point (actual i) tau own (at_clock saved f) k K r 0 in
    let emitted := fs ++ List.repeat Tick (f - d) in
    value_position t kv r /\
    through_call i start (table_reply i (answers site_at first fs)) es target /\
    receipt (AtSite site_at first) fs (f - d) /\
    (let back := response_point (actual i) tau own (at_clock saved d) k K r (f - d) in
      walk segment event segment_step (AtSite site_at first) fs (AtClient after back) /\
      walk B.point event non_table_step back (List.repeat Tick (f - d)) last) /\
    copy_cost (actual i) es emitted /\ NativeUnrTableStack.charged (actual i) r (requests emitted) /\
    table_in (memory (blocks full)) cq gq t' /\ values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    Host.returns_to i (Host.outside false site_at first) emitted after last target.
Proof.
  intros * Builder Room Bound Table Kept Map Small Fit Key Expr Terms first Ready View Past.
  assert (At : client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (values_insert_segment_ranked i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K (turn (actual i)) limit
    Builder Room Bound Table Kept Map Small Fit Key Expr Terms At)
    as (full & physical & policy & es & fs & tau & saved & N & f & r & rs' & t' & g' &
        Position & Due & Recorded & Walk & Wait & Safe & Cost & Cause & Same & Autos & Later & Below &
        Keep & Out & Time & Charged & Paid & Call & Back & Table' & Kept' & Map' & Store).
  set (d := next (client full)) in *.
  assert (Expand : (fs ++ [exit_event physical]) ++ List.repeat Tick (f - d) =
          fs ++ exit_event physical :: List.repeat Tick (f - d)) by now rewrite <- app_assoc.
  rewrite <- Expand in Cost,Paid.
  exists full,es,(fs ++ [exit_event physical]),tau,saved,N,f,r,rs',t',g'.
  split;[exact Position|]. split;[exact Recorded|]. split;[exact Due|].
  split;[exact (conj Walk Wait)|]. split;[exact Cost|]. split;[exact Paid|].
  split;[exact Table'|]. split;[exact Kept'|]. split;[exact Map'|].
  eapply inserted_return;[exact Ready|exact View|exact Past|reflexivity|exact Walk|exact Wait|
    exact Cost|exact Recorded|exact Back|exact Charged].
Qed.
