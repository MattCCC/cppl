From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTablePathWrite.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTablePathMove.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require Import NativeUnrBufferReview.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.


Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathContinuation NativeUnrTablePathSingleton NativeUnrTableVariableLayout.
Local Abbreviation ranges_field a := (NativeCxxValue.member (at_cell a) F_ranges_) (only parsing).
Import BodySteps.
From CppL Require NativeKernelLinearVariable.
From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTablePathConversion.

Lemma returned_temporary : forall E a L n r V f key c index b term sf single d v q vec,
  let N := (sf,single) :: (b,term) :: (c,index) :: (f,key) :: frame_heap a ((q,vec) :: L) n in
  let F := Automatic sf :: Automatic b :: Automatic c :: Automatic f :: short_stack n [Automatic q] in
  let cmd := Leave (Leave (index_exit (fun z => Leave (Return z)) n (CReturn v))) in
  a < n -> NativeKernelLinear.level_at ((q,vec) :: L) a r ->
  assign false ((q,vec) :: L) (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) =
    Some ((q,vec) :: V) ->
  passage E [] (Running cmd F (State N d)) (Stopped (Returned (State V d) v)).
Proof.
  intros * Low Level Undo. unfold cmd,F,N,index_exit,short_stack.
  do 4 apply pass_leave. expose_source. step_control. step_control. unfold close_scope.
  refine (passage_join E [] _ _ [] _ (release_fuel E a _ n _ r _ _ _ Low Level Undo) _).
  step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
  expose_source. apply pass_leave. step_control. apply resting.
Qed.

Definition refused_index E d err : ending rv :=
  match refusal E err (S d) with
  | Some e => Thrown e
  | None => Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err))
  end.

Lemma handle_rejected : forall E a index key frame t ty factors tail cont ret b sf d K M err,
  let c := handle_error a index key frame t ty factors variable_kind None tail cont ret b sf d in
  let v := born (VExp RUnit (RClass C_CoreError) false err) (State M d) in
  core_error err ->
  passage E (copy_request err (S d))
    (Running c (Automatic d :: K) v)
    (ends (fun v => Leave (Leave (ret (CReturn v)))) K
      (State M (after err (S d))) (refused_index E d err)).
Proof.
  intros * (tag & detail & Bounds & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind tag);(F_detail,VStr detail)]).
  unfold c,v. expose_source. error_member "bounded".
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=err);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  unfold copy_request, after, refused_index, refusal; destruct detail; expose_source; cbn [err owns_storage orb].
  - apply pass_leave. apply resting.
  - apply pass_acquire. cbn [born memory next].
    lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
      destruct (serve platform stamp 0 needs)
    end.
    + apply pass_drop. apply resting.
    + expose_source. apply pass_leave. apply resting.
Qed.

Lemma returned_scope : forall n f c b sf v,
  let F := Automatic sf :: Automatic b :: Automatic c :: Automatic f :: short_stack n [] in
  @NativeUnrBufferStack.scoped ClientRegion unobserved F NativeUnrBufferStack.closed
    (Leave (Leave (index_exit Return n (CReturn v)))).
Proof.
  intros n f c b sf v F. split; [exact I|]. split; [exact I|]. split; [discriminate|].
  split; [discriminate|]. apply calling_valid.
  - vm_compute. reflexivity.
  - intros. reflexivity.
  - intros P. discriminate.
  - split; [discriminate|intro; exact I].
Qed.

Lemma variable_bound_rejection : forall i origin first pre base sigma own held H d a index key frame t ty factors
    tail cont ret b sf K err,
  let cmd := handle_error a index key frame t ty factors variable_kind None tail cont ret b sf d in
  let v := born (VExp RUnit (RClass C_CoreError) false err) (State H d) in
  let start := (sigma,Running cmd (Automatic d :: K) v) in
  let point := at_host i sigma own held cmd (Automatic d :: K) in
  let resume := fun v => Leave (Leave (ret (CReturn v))) in
  let result := refused_index (actual i) d err in
  let target := (sigma,ends resume K (State H (after err (S d))) result) in
  core_error err -> followed first pre point -> through_call i origin (table_reply i base) pre start ->
  client_at i point start ->
  exists es saved,
    let final := response_point (actual i) sigma own saved resume K result 0 in
    followed first es final /\ through_call i origin (table_reply i base) es target /\ client_at i final target.
Proof.
  intros * Err Prior Run Seen.
  destruct (client_progress i origin pre base sigma own held cmd (Automatic d :: K)
    (memory v) (next v) resume K (State H (after err (S d))) result _
    Run Seen (handle_rejected (actual i) a index key frame t ty factors tail cont ret b sf d K H err Err))
    as (es & events & saved & Cost & Paid & Walk & Through & At).
  exists (pre ++ es),saved. split; [|exact (conj Through At)].
  eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost].
Qed.
