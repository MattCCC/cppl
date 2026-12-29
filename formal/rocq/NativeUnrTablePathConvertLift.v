(* Carry the active conversion through the Builder's ranges_ operation
   and its equality continuation. Both member names use this site. *)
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
From CppL Require Import NativeUnrTablePathConvertTarget.
From CppL Require NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTablePathConvertEqual NativeUnrTablePathConvertInsert
  NativeUnrTablePathRangeWrite.
From CppL Require NativeKernelLinearWrap.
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

Definition keep_bounds pair a n p f d fw fs := range_call pair a (at_cell n)
  (lo_bound fw fs) (hi_bound fw fs) (fun _ => converted_tail a n p f d equal_result).

Definition ranges_to_equal i entry plan head sigma own h k K a N n ix r f fw fs d v p c expr
    ds limits G St (done : closing) pair :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let cmd := keep_bounds pair a n p f d fw fs in
  let site := (sigma,Running cmd F (State M c)) in
  let first := at_host i sigma own h cmd F in
  let ret := fun _ : rv => converted_tail a n p f d equal_result in
  forall A B m op part cq gq t,
    range_link a M B m cq gq t ->
    exists es path held H tick result full t',
      let R := completed_heap (read_heap a H n ix r f fw fs) ix d v in
      let target := (sigma,ends ret F (State R tick) result) in
      let final := response_point (actual i) sigma own held ret F result 0 in
      let prefix := head ++ es in
      let before := Site (ranges a) cq A (State B m) op part in
      let after := Site (ranges a) cq A (blocks full) (operation full) (asked full) in
      walk segment event segment_step (AtSite before first) path (AtClient after final) /\
      Forall defined path /\ requests path = requests es /\
      through_call i site (table_reply i plan) es target /\
      through_call i entry (table_reply i plan) prefix target /\ client_at i final target /\
      range_link a R (memory (blocks full)) (next (blocks full)) cq gq t' /\
      NativeUnrTableStack.charged (actual i) result (requests es) /\
      done plan prefix target /\
      NativeKernelLinear.builder_at R a ds limits G r (ranged St ix (lo_bound fw fs) (hi_bound fw fs) result) /\
      match result with
      | Normal _ => equal_delivery i entry plan prefix sigma own held k K a H n ix r f fw fs d v p tick expr
          ds limits G (Linear.with_range St ix (lo_bound fw fs,hi_bound fw fs)) done
      | Thrown e => operand_exit i entry plan prefix sigma own held ret F R tick result k K a r [] tick (Thrown e)
      end.

Theorem ranges_equality : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p c expr
    ds limits G St done pair,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let cmd := keep_bounds pair a (S n) p f d fw fs in
  let start := (sigma,Running cmd F (State M c)) in
  a < S n -> S n < f -> f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  operand_is v expr -> Syntax.int_ty_ok fw fs = true ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  through_call i entry (table_reply i plan) head start ->
  client_at i (at_host i sigma own h cmd F) start ->
  resumes i entry n done ->
  ranges_to_equal i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p c expr ds limits G St done pair.
Proof.
  intros * Low Fresh Old Small Fit Value OK Model Before At Finish A B m op part cq gq t Link.
  set (ret := fun _ : rv => converted_tail a (S n) p f d equal_result).
  pose proof (NativeKernelLinearWrap.admitted_bounds _ _ OK) as Bounds.
  assert (Min : narrow (lo_bound fw fs)) by (unfold narrow,lo_bound; lia).
  assert (Max : narrow (hi_bound fw fs)) by (unfold narrow,hi_bound; lia).
  assert (Read : fetch M (at_cell (S n)) = Some (V_index ix)).
  { unfold M,completed_heap,operand_store,L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at.
    cbn [tick born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (range_segment i plan A sigma own h ret F M c B m op part cq gq t a (at_cell (S n)) ix pair
    _ _ ds limits G r St Model Link Read Fit Min Max At) as
    (full & physical & es & path & ns & held & R & tick & result & t' & gen & keys &
      Walk & Safe & Cost & _ & _ & _ & _ & _ & Charged & Step & End & New & Store & Builder).
  destruct (completed_update _ _ _ _ _ _ _ _ _ _ _ Low Fresh Old Store) as (H & -> & _).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Before) (proj1 Step)) as Run.
  pose proof (keep_course _ _ _ _ _ Run ltac:(destruct result; intros [Lost|Lost]; discriminate)) as Whole.
  exists es,path,held,H,tick,result,full,t'.
  split; [exact Walk|]. split; [exact Safe|]. split; [exact Cost|]. split; [exact Step|].
  split; [exact Whole|]. split; [exact End|]. split; [exact New|]. split; [exact Charged|].
  split; [apply (Finish _ _ _ Whole); destruct result;
    exact (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))|].
  split; [exact Builder|].
  destruct result as [x|e].
  - exact (equality_return i entry plan (head ++ es) sigma own held k K a H n ix r f fw fs d v p tick expr
      ds limits G _ done Low Fresh Old Small Fit Value Builder Whole End Finish).
  - exact (finish_converted i entry plan (head ++ es) sigma own held k K a H (S n) ix r f fw fs d v ret
      tick (Thrown e) Low Fresh Old Small Whole End
      (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) I).
Qed.
