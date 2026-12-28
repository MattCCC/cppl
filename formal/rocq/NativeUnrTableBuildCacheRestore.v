(* Returning from Builder::value closes the three prepared objects
   and restores the level in the Builder cell as it stands at return. *)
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
From CppL Require Import NativeUnrTableBuildCacheFinish.
From CppL Require Import NativeUnrTableValueLookup NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTableDepth NativeUnrTablePathRanges NativeUnrTableBuilder.
From CppL Require NativeKernelProjectionApart.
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

Local Abbreviation fuel_place a := (NativeKernelLinearRanges.fuel_place a).
Local Abbreviation local_heap a M n f w s v :=
  (prepared_memory (memory (frame_at a M n true)) f w s v).
Local Abbreviation local_stack n f v k K :=
  (prepared_stack f (key_cell v f) (division_stack n k K)).

Definition retained a M N :=
  (forall B m cq gq t, cache_link a M B m cq gq t -> cache_link a N B m cq gq t) /\
  (forall B m cq gq t, range_link a M B m cq gq t -> range_link a N B m cq gq t) /\
  (forall B m cq gq t, variable_link a M B m cq gq t -> variable_link a N B m cq gq t) /\
  (forall t pending, registered a t M pending -> registered a t N pending) /\
  fetch N (divisions_field a) = fetch M (divisions_field a).

Lemma retain_fields : forall a M N,
  fetch N (values_field a) = fetch M (values_field a) ->
  fetch N (ranges a) = fetch M (ranges a) ->
  fetch N (vars a) = fetch M (vars a) ->
  fetch N (variables_at a) = fetch M (variables_at a) ->
  fetch N (divisions_field a) = fetch M (divisions_field a) ->
  retained a M N.
Proof.
  intros * Cache Ranges Vars Count Div.
  split.
  - intros B m cq gq t (Table & Low & rs & Kept & Read).
    split; [exact Table|]. split; [exact Low|]. exists rs. now rewrite Cache.
  - split; [unfold range_link;now rewrite Ranges|].
    split; [unfold variable_link;now rewrite Vars|].
    split; [unfold registered;intros;now rewrite Count|exact Div].
Qed.

Lemma retain_fuel : forall a M N level,
  assign false M (fuel_place a) level = Some N -> retained a M N.
Proof.
  intros * Put. apply retain_fields.
  all: lazymatch goal with |- fetch _ ?p = _ =>
      exact (plain_sibling p (fuel_place a) _ _ _ _ eq_refl eq_refl eq_refl Put) end.
Qed.

Lemma retain_next : forall a M P N, retained a M P -> retained a P N -> retained a M N.
Proof.
  intros * (C & R & V & T & D) (C' & R' & V' & T' & D').
  split; [intros;now apply C',C|]. split; [intros;now apply R',R|].
  split; [intros;now apply V',V|]. split; [intros;now apply T',T|]. now rewrite D',D.
Qed.

Lemma close_local : forall a n f w s v M,
  a < n -> S (S n) <= f ->
  retained a (local_heap a M n f w s v) M /\ retained a M (local_heap a M n f w s v).
Proof.
  intros * Low Later.
  assert (Last : f < key_cell v f) by (unfold key_cell,after;destruct (owns_storage _);lia).
  split;apply retain_fields.
  all: unfold prepared_memory,norm_memory,frame_at;cbn [memory next born].
  all: rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity.
Qed.

Lemma caller_cell : forall a n f w s v M Q,
  a < n -> S (S n) <= f ->
  NativeKernelLinearMembers.moved a (local_heap a M n f w s v) Q ->
  exists L, Q = local_heap a L n f w s v /\ NativeKernelLinearMembers.moved a M L.
Proof.
  intros * Low Later (cell & ->).
  assert (Last : f < key_cell v f) by (unfold key_cell,after;destruct (owns_storage _);lia).
  exists (update a cell M). split; [|now exists cell].
  unfold prepared_memory,norm_memory,frame_at. cbn [memory next born update].
  rewrite (proj2 (Nat.eqb_neq a (key_cell v f)) ltac:(lia)),
    (proj2 (Nat.eqb_neq a f) ltac:(lia)), (proj2 (Nat.eqb_neq a (S n)) ltac:(lia)).
  reflexivity.
Qed.

Lemma returned_level : forall a M n f w s v r, a < n -> S (S n) <= f ->
  NativeKernelLinear.level_at (local_heap a M n f w s v) a r ->
  NativeKernelLinear.level_at M a r.
Proof.
  intros * Low Later Level.
  assert (Last : f < key_cell v f) by (unfold key_cell,after;destruct (owns_storage _);lia).
  unfold prepared_memory,norm_memory,frame_at in Level. cbn [memory next born] in Level.
  now rewrite !NativeKernelLinearConstraints.level_there in Level by lia.
Qed.

Lemma returned_model : forall a M n f w s v ds limits G r St,
  a < n -> S (S n) <= f ->
  NativeKernelLinear.builder_at (local_heap a M n f w s v) a ds limits G r St ->
  NativeKernelLinear.builder_at M a ds limits G r St.
Proof.
  intros * Low Later Builder.
  assert (Last : f < key_cell v f) by (unfold key_cell,after;destruct (owns_storage _);lia).
  unfold prepared_memory,norm_memory,frame_at in Builder. cbn [memory next born] in Builder.
  do 3 (apply NativeKernelLinearConstraints.builder_at_pop in Builder; [|lia]). exact Builder.
Qed.

Definition value_replied i policy own origin first tau k K N f result :=
  exists es events final,
    let target := (tau,ends k K (State N f) result) in
    let finish := response_point (actual i) tau own final k K result 0 in
    physical_path first events finish /\ copy_cost (actual i) es events /\
    (forall e, caused (actual i) es e -> caused (actual i) events e) /\
    charged (actual i) result (requests es) /\ charged (actual i) result (requests events) /\
    through_call i origin (table_reply i policy) es target /\ client_at i finish target.

Lemma resume_prepared : forall i policy own origin first tau k K a M n N r f c w s v result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (fuel_place a) (raised_fuel r) = Some N ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    (local_heap a M n f w s v) c (cache_answer result) ->
  value_replied i policy own origin first tau k K N c result.
Proof.
  intros * Low Level Put (es & events & last & Path & Copy & Cause & Price & Paid & Run & Here).
  pose proof (release_prepared (actual i) a M n N r f c w s v k K result Low Level Put) as Tail.
  set (next_ret := fun u => NativeUnrSource.returned subtract_kind u k).
  destruct (cache_retire i policy own origin first tau next_ret K N c (cache_answer result)
    es events last (local_stack n f v k K) (prepared_exit n) (local_heap a M n f w s v)
    Path Copy Cause Price Paid Run Here ltac:(destruct result;exact Tail))
    as (qs & fs & final & Walk & Bill & Reason & Source & Client & Through & End).
  exists qs,fs,final. split; [destruct result;exact Walk|]. split; [exact Bill|].
  split; [exact Reason|].
  split; [intros e -> Bad;exact (Source e eq_refl Bad)|].
  split; [intros e -> Bad;exact (Client e eq_refl Bad)|].
  split; destruct result; [exact Through|exact Through|exact End|exact End].
Qed.

Theorem cache_to_caller : forall i policy own origin first tau k K a M n N Q r f c w s v result
    ds limits G St,
  let L := local_heap a N n f w s v in
  a < n -> S (S n) <= f ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a L Q ->
  NativeKernelLinear.level_at Q a r ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    Q c (cache_answer result) ->
  exists R, value_replied i policy own origin first tau k K R c result /\
    NativeKernelLinearMembers.moved a M R /\ NativeKernelLinear.level_at R a (S r) /\
    retained a Q R /\
    (forall U, NativeKernelLinear.builder_at Q a ds limits G r U ->
      NativeKernelLinear.builder_at R a ds limits G (S r) U).
Proof.
  intros * Low Later Builder Take Changed Level Path.
  destruct (caller_cell _ _ _ _ _ _ _ _ Low Later Changed) as (P & -> & Moved).
  pose proof (returned_level _ _ _ _ _ _ _ _ Low Later Level) as Lvl.
  destruct (level_raise _ _ _ Lvl) as (R & Restore).
  exists R. split.
  - exact (resume_prepared i policy own origin first tau k K a P n R r f c w s v result
      Low Lvl Restore Path).
  - pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) as Fuel.
    rewrite (fuel_restored r) in Restore by (unfold fuel_bound in Fuel;lia).
    destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Restore) as [[saved Put] Full].
    split.
    + rewrite Put. apply NativeKernelLinearMembers.moved_step.
      destruct Moved as [old ->]. apply NativeKernelLinearMembers.moved_step.
      exact (proj1 (NativeKernelLinearMembers.level_assigned M a r N Take)).
    + split; [exact Full|]. split.
      * exact (retain_next _ _ _ _ (proj1 (close_local _ _ _ _ _ _ _ Low Later))
          (retain_fuel _ _ _ _ Restore)).
      * intros U New.
        pose proof (returned_model _ _ _ _ _ _ _ _ _ _ _ _ Low Later New) as Bare.
        exact (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Bare Fuel Restore)).
Qed.

(* The Builder's generation may have advanced during publication.
   The receiver is re-read under the caller view at the actual return. *)
Lemma resumed_divisions : forall i tau k K own h N f result a B A cq gq t dt op part,
  client_at i (response_point (actual i) tau own h k K result 0)
    (tau,ends k K (State N f) result) ->
  table_in (memory B) cq gq t -> NativeCxxLogic.below (next B) (memory B) ->
  rows t = map division_row dt -> every NativeKernelLinearValues.key_fits dt ->
  fetch N (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  exists g, linked (Site (divisions_field a) cq A B op part) h gq t dt g.
Proof.
  intros * At Table Below Rows Keys Read.
  destruct (NativeUnrTableStable.current_map T_divisions (rows t) (State N f) (divisions_field a)
    eq_refl) as [[g Now]|Lost]; [|contradiction].
  exists g. split; [exact Table|]. split; [exact Below|]. split; [exact Rows|]. split; [exact Keys|].
  split; [|apply divisions_owner].
  pose proof (projected_view _ _ _ _ _ _ _ _ _ At) as View.
  destruct At as (_ & (_ & _ & _ & Tags) & _).
  assert (Tag : NativeUnrBufferTags.tagged own N) by (destruct result;exact Tags).
  exact (projected_map _ _ _ _ _ _ _ Now View
    (separate_map _ _ _ _ _ _ _ Tag Now (divisions_owner a))).
Qed.
