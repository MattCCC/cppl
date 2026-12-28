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

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableStaticInvocation.
From CppL Require Import NativeUnrTableStaticProductRanges NativeUnrTableCache NativeUnrTablePathFind
  NativeUnrTableBuildWrapTools NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableValueLookup NativeUnrTableRegistrationInput NativeUnrTableCompared.
From CppL Require NativeKernelOrderedTableCopy NativeKernelLinearMembers NativeKernelLinearLevels.
From CppL Require Import NativeUnrTableBuildEntry NativeUnrTableBuildText
  NativeUnrTableStaticProductEntry NativeUnrTableStaticProductHeader.
From CppL Require NativeUnrTableBirth Normalize NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTablePathRepeat.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Definition product_callback phase a p :=
  match phase with LeftValue => receive_lhs a p | RightValue l _ _ => receive_rhs a p l end.
Definition forwarded_product E n v :=
  match refusal E v (S n) with
  | Some err => Thrown err
  | None => Normal (RVal (VExp (RInt KBool) (RClass C_CoreError) false v))
  end.

Lemma product_rejected : forall E M n a p phase v ret K,
  core_error v ->
  passage E (copy_request v (S n)) (ends (product_callback phase a p) (value_frames phase ret K)
      (State (value_locals phase M) n) (value_error v))
    (ends ret K (State M (after v (S n))) (forwarded_product E n v)).
Proof.
  intros * (k & s & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind k);(F_detail,VStr s)]).
  destruct phase; cbn [ends value_error product_callback]; expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: first [value_error_member "lhs"|value_error_member "rhs"].
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  all: eapply pass_load with (v:=err);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  all: unfold copy_request, after, forwarded_product, refusal; destruct s; expose_source;
    cbn [err owns_storage orb].
  all: try solve [repeat (apply pass_leave; expose_source); step_control; apply resting].
  all: apply pass_acquire; cbn [born memory next].
  all: lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
    destruct (serve platform stamp 0 needs)
  end.
  all: first [drop_values | expose_source; repeat (apply pass_leave; expose_source); step_control; apply resting].
Qed.

Lemma product_failed : forall i u sigma own ret K M a p phase n prior h origin pre,
  let k := product_callback phase a p in let F := value_frames phase ret K in
  let N := value_locals phase M in let here := (sigma,ends k F (State N n) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  (early_value prior \/ exists e, prior = Thrown e) ->
  through_call i origin (table_reply i u) pre here -> client_at i initial here ->
  charged (actual i) prior (requests pre) ->
  exists es events final c result,
    let target := (sigma,ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) (pre ++ es) target /\ client_at i finish target /\
    charged (actual i) result (requests (pre ++ es)) /\ n <= c /\
    ((exists e, result = Thrown e) \/ exists v, core_error v /\
      result = Normal (RVal (VExp (RInt KBool) (RClass C_CoreError) false v))).
Proof.
  intros * Cases Through At Paid.
  destruct prior as [v|e].
  - destruct Cases as [(err & -> & Err)|(e & Bad)]; [|discriminate].
    pose proof (product_rejected (actual i) M n a p phase err ret K Err) as Text.
    destruct (response_progress i origin pre u sigma own h k F N n (value_error err) ret K
      (State M (after err (S n))) (forwarded_product (actual i) n err) _ Through At Text)
      as (es & events & final & No & Free & Walk & Done & Seen).
    exists es,events,final,(after err (S n)),(forwarded_product (actual i) n err).
    split; [now apply physical_client|]. split; [now rewrite No|]. split; [exact Done|]. split; [exact Seen|].
    assert (Later : n <= after err (S n)) by (unfold after; destruct (owns_storage err); lia).
    unfold forwarded_product. destruct (refusal (actual i) err (S n)) eqn:Denied.
    + split; [exact (proj1 (copied_error_charge _ _ _ _ _ _ Denied No))|].
      split; [exact Later|]. left. eexists. reflexivity.
    + split; [intros ? Bad; discriminate|]. split; [exact Later|]. right. now exists err.
  - assert (Unwind : passage (actual i) [] (ends k F (State N n) (Thrown e)) (ends ret K (State M n) (Thrown e))).
    { unfold k,F,N. destruct phase; cbn [ends value_frames value_locals]; drop_values. }
    destruct (response_progress i origin pre u sigma own h k F N n (Thrown e) ret K
      (State M n) (Thrown e) [] Through At Unwind) as (es & events & final & No & Free & Walk & Done & Seen).
    exists es,events,final,n,(Thrown e).
    split; [now apply physical_client|]. split; [now rewrite No|]. split; [exact Done|]. split; [exact Seen|].
    split; [unfold requests in *; now rewrite flat_map_app,No,app_nil_r|]. split; [lia|]. left. now exists e.
Qed.
