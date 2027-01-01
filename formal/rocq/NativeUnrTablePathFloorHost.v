(* Both floor helper invocations run their actual divide and remainder
   bodies. The client's scalar prefix therefore needs no policy change
   or allocator request, even on the long-division path. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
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
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
From CppL Require Import NativeUnrTablePathWrapIndex.
From CppL Require NativeKernelModulusClock NativeKernelFloorTotal NativeKernelLinearWrap
  NativeKernelSpanArithmetic NativeKernelConversionSites NativeKernelConversionWitness.
From CppL Require Import NativeUnrTablePathFloor.
From CppL Require NativeUnrTableBuildWrapFloor.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).

Definition floor_out a n p f d first lo K M w s fw fs b :=
  Running (after_floor a n p f d first lo b) (Automatic b::K)
    (State (floor_heap M b (limit_value first w s fw fs)) (S b)).

Theorem run_floor : forall i policy sigma own h K M a n p f d first lo c w s fw fs ds limits G r U,
  let cmd := pending_floor a n p f d first lo in let node := at_host i sigma own h cmd K in
  let site := (sigma,Running cmd K (State M c)) in
  fetch M (target_place p) = Some (type_value w s) ->
  fetch M (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  client_at i node site ->
  exists es tau b saved,
    let target := (tau,floor_out a n p f d first lo K M w s fw fs b) in
    let final := at_host i tau own saved (after_floor a n p f d first lo b) (Automatic b::K) in
    S (S c) <= b /\ through_call i site (table_reply i policy) es target /\ client_at i final target /\
    requests es = [] /\ followed node es final /\ tau = sigma /\
    exists path, walk NativeUnrBufferEndpoint.point event non_table_step node path final.
Proof.
  intros * Target From Width Source Builder At.
  destruct (issue_floor (actual i) a n p f d first lo K M c w s fw fs Target From Width Source)
    as (call & Prefix & Suffix).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Old.
  pose proof (NativeCxxLogic.below_later _ (S (S c)) _ Old ltac:(lia)) as Shift.
  destruct (floor_range first w s fw fs Width Source) as (Span & Mod & Den & Quot & Limit).
  destruct (NativeUnrTableBuildWrapFloor.divide_floor (actual i) M (S (S c)) _ _ Shift Span Mod Den)
    as (b & Later & Floor).
  pose proof (passage_join _ _ _ _ _ _ Prefix (Floor call K)) as Enter.
  pose proof (passage_join _ _ _ _ _ _ Enter (Suffix b)) as Text.
  assert (Start : through_call i site (table_reply i policy) [] site) by
    (apply keep_course; [constructor|intros [Lost|Lost];discriminate]).
  set (next := after_floor a n p f d first lo b). set (N := floor_heap M b (limit_value first w s fw fs)).
  destruct (client_progress i site [] policy sigma own h cmd K M c
    (fun _ => next) (Automatic b::K) (State N (S b)) settled [] Start At Text)
    as (es & path & final & Quiet & Free & Walk & Through & End).
  exists es,sigma,b,final. split; [exact Later|]. split; [exact Through|]. split; [exact End|].
  split; [exact Quiet|]. split.
  - exists path. split; [exact (physical_client _ _ _ Walk)|now rewrite Quiet].
  - split;[reflexivity|]. exists path. exact Walk.
Qed.

Definition limit_cell w s fw fs first M b := floor_heap M b (limit_value first w s fw fs).
Definition limit_store w s fw fs M lo hi :=
  limit_cell w s fw fs false (limit_cell w s fw fs true M lo) hi.
Definition limit_stack lo hi F := Automatic hi :: Automatic lo :: F.
Definition ready_limits a n p f d lo hi :=
  wrap_start a n p f d true lo hi (limits_leave n).

Theorem both_limits : forall i policy sigma own h K M a n p f d c w s fw fs ds limits G r U,
  let cmd := converted_tail a n p f d with_limits in let node := at_host i sigma own h cmd K in
  let site := (sigma,Running cmd K (State M c)) in
  fetch M (target_place p) = Some (type_value w s) ->
  fetch M (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  client_at i node site ->
  exists es tau lo hi saved,
    let send := ready_limits a n p f d lo hi in let F := limit_stack lo hi K in
    let N := limit_store w s fw fs M lo hi in
    let target := (tau,Running send F (State N (S hi))) in
    let final := at_host i tau own saved send F in
    c < lo /\ lo < hi /\ through_call i site (table_reply i policy) es target /\ client_at i final target /\
    requests es = [] /\ followed node es final /\ tau = sigma /\
    exists path, walk NativeUnrBufferEndpoint.point event non_table_step node path final.
Proof.
  intros * Target From Width Source Builder At.
  destruct (run_floor i policy sigma own h K M a n p f d true 0 c w s fw fs ds limits G r U
    Target From Width Source Builder At)
    as (low & rho & lo & held & Later & Run & Ready & Small & First & Same & before & Beg).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Read).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below) as Old.
  set (L := limit_cell w s fw fs true M lo).
  assert (Kept : forall q v, fetch M q = Some v -> fetch L q = Some v).
  { intros q v Get. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below) as Bound.
    unfold L,limit_cell,floor_heap. rewrite NativeCxxLogic.fetch_there by lia. exact Get. }
  assert (More : NativeKernelLinear.builder_at L a ds limits G r U)
    by (apply builder_above; [exact Builder|change (a < c) in Old;lia]).
  destruct (run_floor i policy rho own held (Automatic lo::K) L a n p f d false lo (S lo) w s fw fs
    ds limits G r U (Kept _ _ Target) (Kept _ _ From) Width Source More Ready)
    as (high & tau & hi & saved & Last & Suffix & End & Quiet & (path & Next & Price) & LastChoice & after & Finish).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Run) (proj1 Suffix)) as Combined.
  exists (low ++ high),tau,lo,hi,saved. split; [lia|]. split; [lia|].
  split; [exact (keep_course _ _ _ _ _ Combined ltac:(intros [Lost|Lost]; discriminate))|].
  split; [exact End|]. split; [unfold requests in *; now rewrite flat_map_app,Small,Quiet|].
  split;[eapply follow_part; [exact First|exact Next|exact Price]|].
  split;[exact (eq_trans LastChoice Same)|].
  exists (before ++ after). exact (NativeUnrTableArguments.walks_together _ _ _ Beg _ _ Finish).
Qed.
