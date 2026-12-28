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
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathContinuation.
Local Abbreviation ranges_field a := (NativeCxxValue.member (at_cell a) F_ranges_) (only parsing).
Import BodySteps.

Lemma assignment_root : forall M q b v N,
  assign b M q v = Some N -> NativeKernelLinearMembers.moved (root q) M N.
Proof.
  intros * Put. unfold assign in Put.
  destruct (lookup _ M) as [cl|]; [|discriminate].
  destruct (current _ cl); [|discriminate].
  destruct (path_set _ _ _) as [cell|]; [|discriminate].
  injection Put as <-. eexists. reflexivity.
Qed.

(* Both the borrowed and temporary factors execute the same registration.
   Move may write only the local key, while push and emplace write different
   fields of the Builder. Keep the four local cells for the real return. *)
Lemma recorded_layout : forall a M n r L f c key idx P rows b term vt kv ix N,
  a < n -> n < f -> f < c -> a <> b -> took_level a M (S r) L ->
  assign true ((c,idx) :: (f,key) :: frame_heap a L n) (variables_at a) rows = Some P ->
  recorded a f vt kv ix ((b,term) :: P) N ->
  exists Z x y z, N = (b,x) :: (c,y) :: (f,z) :: frame_heap a Z n /\
    fetch Z (values_field a) = fetch M (values_field a) /\
    fetch Z (ranges_field a) = fetch M (ranges_field a) /\
    NativeKernelLinearMembers.moved a M Z.
Proof.
  intros * Low Fresh Last Away Level Put Change.
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L) in Level.
  unfold frame_at in Put. cbn [born memory next] in Put.
  rewrite !assign_beside in Put by (cbn [variables_at vars member root at_cell extend]; lia).
  destruct (assign true L (variables_at a) rows) as [Q|] eqn:Push; [|discriminate].
  injection Put as <-.
  assert (Moved : NativeKernelLinearMembers.moved a M Q).
  { destruct (assignment_root _ _ _ _ _ Push) as [cl ->].
    apply NativeKernelLinearMembers.moved_step. exact (assignment_root _ _ _ _ _ Level). }
  assert (Spare : fetch Q (values_field a) = fetch M (values_field a) /\
    fetch Q (ranges_field a) = fetch M (ranges_field a)).
  { split.
    - rewrite (plain_sibling (values_field a) (variables_at a) _ _ _ _ eq_refl eq_refl eq_refl Push).
      exact (plain_sibling (values_field a) (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl eq_refl Level).
    - rewrite (plain_sibling (ranges_field a) (variables_at a) _ _ _ _ eq_refl eq_refl eq_refl Push).
      exact (plain_sibling (ranges_field a) (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl eq_refl Level). }
  destruct Spare as [OldMap OldRanges].
  destruct Change as [->|(U & j & Move & Bind)].
  { exists Q,term,idx,key. exact (conj eq_refl (conj OldMap (conj OldRanges Moved))). }
  assert (Same : exists v w, U = (b,v) :: (c,idx) :: (f,w) :: frame_heap a Q n).
  { destruct term as [gt val], key as [gk value].
    destruct (Nat.eq_dec f b) as [->|Diff].
    - rewrite NativeCxxHeapLogic.assign_cell_here in Move. injection Move as <-.
      do 2 eexists. reflexivity.
    - rewrite assign_beside in Move by exact Diff.
      rewrite assign_beside in Move by (change (f <> c); lia).
      rewrite NativeCxxHeapLogic.assign_cell_here in Move. injection Move as <-.
      do 2 eexists. reflexivity. }
  destruct Same as (x & z & ->).
  unfold frame_at in Bind. cbn [born memory next] in Bind.
  rewrite !assign_beside in Bind by (cbn [variables_at vars member root at_cell extend]; lia).
  destruct (assign true Q _ _) as [Z|] eqn:Map; [|discriminate].
  injection Bind as <-. exists Z,x,idx,z. split; [reflexivity|].
  rewrite (plain_sibling (values_field a) (vars a) _ _ _ _ eq_refl eq_refl eq_refl Map).
  rewrite (plain_sibling (ranges_field a) (vars a) _ _ _ _ eq_refl eq_refl eq_refl Map).
  split; [exact OldMap|]. split; [exact OldRanges|].
  destruct (assignment_root _ _ _ _ _ Map) as [cl ->]. now apply NativeKernelLinearMembers.moved_step.
Qed.

Lemma completed_layout : forall a Z n f c b sf x y z single H d h g cs t,
  let N := (b,x) :: (c,y) :: (f,z) :: frame_heap a Z n in
  a < n -> n < f -> f < c -> a <> b -> a <> sf ->
  lookup a N = Some (Cell g (around h cs)) ->
  completed a h ((sf,single) :: N) t (State H d) ->
  exists R, H = (sf,single) :: (b,x) :: (c,y) :: (f,z) :: frame_heap a R n /\
    fetch R (values_field a) = fetch Z (values_field a) /\
    fetch R (ranges_field a) = fetch Z (ranges_field a) /\
    (forall M, NativeKernelLinearMembers.moved a M Z -> NativeKernelLinearMembers.moved a M R).
Proof.
  intros * Below Less Last Diff Away Here (new & cs' & M & _).
  unfold N,frame_at in Here,M. cbn [born memory next] in Here,M.
  rewrite !NativeCxxHeapLogic.lookup_cons_ne in Here by lia.
  rewrite !NativeCxxHeapLogic.update_cons_ne in M by lia.
  exists (update a (Cell new (around h cs')) Z). split; [exact M|].
  unfold fetch. change (root (values_field a)) with a.
  change (root (ranges_field a)) with a.
  rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here), Here.
  split; [reflexivity|]. split; [reflexivity|]. intros. now apply NativeKernelLinearMembers.moved_step.
Qed.

Lemma returned_locals : forall E a L n r V f key c index b term sf single d v,
  let N := (sf,single) :: (b,term) :: (c,index) :: (f,key) :: frame_heap a L n in
  let F := Automatic sf :: Automatic b :: Automatic c :: Automatic f :: short_stack n [] in
  let cmd := Leave (Leave (index_exit Return n (CReturn v))) in
  a < n -> NativeKernelLinear.level_at L a r ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V ->
  passage E [] (Running cmd F (State N d)) (Stopped (Returned (State V d) v)).
Proof.
  intros * Low Level Undo. unfold cmd,F,N,index_exit,short_stack.
  do 4 apply pass_leave. expose_source. step_control. step_control. unfold close_scope.
  refine (passage_join E [] _ _ [] _ (release_fuel E a _ n _ r _ _ _ Low Level Undo) _).
  step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
  expose_source. step_control. apply resting.
Qed.

Lemma no_later_stop : forall i pi sigma o es tau other,
  source i pi (sigma,Stopped o) es (tau,Stopped other) ->
  sigma = tau /\ o = other /\ es = [].
Proof.
  intros * Run. inversion Run as [|? tag next fs ? First Steps]; subst; [auto|].
  unfold stepping in First. rewrite pace_on in First. discriminate.
Qed.

Lemma local_path_result : forall i base sigma x es tau u r price t result,
  source i (table_reply i base) (sigma,x) es (tau,Stopped (NativeUnrTableStack.returned u r)) ->
  passage (actual i) price x (Stopped (NativeUnrTableStack.returned t result)) ->
  tau = sigma /\ u = t /\ r = result /\ requests es = price.
Proof.
  intros * Run Passage. destruct (Passage base) as (ns & Trace & Cost).
  pose proof (trace_course _ _ _ _ _ Trace sigma) as Steps.
  destruct (common_prefix _ _ _ _ _ Run _ _ Steps) as [(qs & Same & Later)|(qs & Same & Later)];
    destruct (no_later_stop _ _ _ _ _ _ _ Later) as [-> [Out ->]];
    rewrite app_nil_r in Same; subst ns.
  all: destruct r,result; cbn [NativeUnrTableStack.returned] in Out; try discriminate Out;
    injection Out as -> ->; exact (conj eq_refl (conj eq_refl (conj eq_refl Cost))).
Qed.
