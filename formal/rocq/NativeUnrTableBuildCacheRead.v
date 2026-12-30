(* Resolve the real polynomial call on a cache miss.  A declined
   copy of the diagnostic and a throwing call retain their own exits. *)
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

Lemma same_cost : forall E es events,
  requests events = requests es -> copy_cost E es events.
Proof.
  intros * Cost. exists (requests es),[]. cbn [flat_map]. now rewrite app_nil_r.
Qed.

Lemma ordinary_cache_path : forall i u sigma own ret K origin initial N f result es events last,
  let target := (sigma,step_finish ret K (State N f) result) in
  let finish := step_client i sigma own last ret K result in
  physical_path initial events finish -> requests events = requests es ->
  through_call i origin (table_reply i u) es target -> client_at i finish target ->
  charged (actual i) result (requests es) ->
  cache_path i u own origin initial sigma ret K N f result.
Proof.
  intros * Path Cost Run Here Price. exists es,events,last.
  split; [exact Path|]. split; [now apply same_cost|].
  split; [exact (causes_transfer _ _ Cost _)|]. split; [exact Price|].
  split; [now rewrite Cost|exact (conj Run Here)].
Qed.

Definition miss_status (answer : ending rv) :=
  match answer with Normal reply => Normal (CReturn reply) | Thrown e => Thrown e end.

Definition read_failure i sigma own h M c a term ty n f key K :=
  let cmd := value_miss a term ty n f key in
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  exists tau nextc answer,
    S c <= nextc /\ early_value answer /\
    cache_path i (turn (actual i)) own origin first tau (prepared_exit n) K M nextc (miss_status answer).

Definition expression_started i sigma own h M c a term ty n f key K w s poly :=
  let cmd := value_miss a term ty n f key in
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  exists d tau es events last,
    let start := expression_body (prepared_env a term ty n f key) (prepared_exit n) d in
    let F := expression_stack d K in
    let target := (tau,Running start F (State (expression_cells M d w s poly 0 [] 0) (S (S d)))) in
    let final := at_host i tau own last start F in
    S c <= d /\ NativeCxxLogic.below d M /\
    physical_path first events final /\ requests events = requests es /\
    through_call i origin (table_reply i (turn (actual i))) es target /\ client_at i final target.

Theorem read_miss_on_client : forall i sigma own h M c a term ty n f key K v w s ds limits G r St,
  let cmd := value_miss a term ty n f key in
  let env := prepared_env a term ty n f key in
  let k := polynomial_after env (prepared_exit n) in let poly := Normalize.read w s v in
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w -> client_at i first origin ->
  (exists tau nextc answer events held,
    let result := miss_status answer in
    let final := step_client i tau own held (prepared_exit n) K result in
    S c <= nextc /\ early_value answer /\
    walk NativeUnrBufferEndpoint.point event non_table_step first events final /\
    client_at i final (tau,step_finish (prepared_exit n) K (State M nextc) result) /\
    cache_path i (turn (actual i)) own origin first tau (prepared_exit n) K M nextc result) \/
  (Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
  exists d tau es events last,
    let start := expression_body (prepared_env a term ty n f key) (prepared_exit n) d in
    let F := expression_stack d K in
    let target := (tau,Running start F (State (expression_cells M d w s poly 0 [] 0) (S (S d)))) in
    let final := at_host i tau own last start F in
    S c <= d /\ NativeCxxLogic.below d M /\
    walk NativeUnrBufferEndpoint.point event non_table_step first events final /\ requests events = requests es /\
    through_call i origin (table_reply i (turn (actual i))) es target /\ client_at i final target).
Proof.
  intros i sigma own h M c a term ty n f key K v w s ds limits G r St
    cmd env k poly origin first Ow Fit Builder Norm Size Ty Width At.
  destruct (polynomial_on_client i sigma own h M c a term ty n f key K v w s ds limits G r St
    Ow Fit Builder Norm Size Ty Width At)
    as (d & result & Time & Reply & tau & held & es & events & Path & Cost & Run & Here & Price).
  destruct result as [rv|err].
  2: { left. exists tau,d,(Thrown err),events,held. split; [exact Time|]. split; [exact Reply|].
       split;[exact Path|]. split;[exact Here|].
       exact (ordinary_cache_path i (turn (actual i)) tau own (prepared_exit n) K origin first
          M d (Thrown err) es events held (physical_client _ _ _ Path) (eq_sym Cost) Run Here
          ltac:(intros x Eq Reject;injection Eq as <-;exact (Price err eq_refl Reject))). }
  destruct Reply as [(q & -> & OK & -> & Items)|(err & -> & Bad)].
  - right. split; [exact OK|]. split; [exact Items|].
    set (start := expression_body env (prepared_exit n) d).
    set (L := expression_cells M d w s poly 0 [] 0).
    destruct (response_progress i origin es (turn (actual i)) tau own held k K M d
      (Normal (RVal (NativeUnrTablePathValue.read_object w s poly)))
      (fun _ => start) (expression_stack d K) (State L (S (S d))) (Normal (RVal VUnit)) []
      Run Here (polynomial_ready _ _ _ _ _ _ _ _ _ _ _ _ _))
      as (ns & fs & final & No & Free & Walk & Through & Ready).
    exists d,tau,(es ++ ns),(events ++ fs),final.
    split; [exact Time|]. split.
    + exact (NativeCxxLogic.below_later _ d _ (running_below _ _ _ _ _ _ _ _ At) ltac:(lia)).
    + split; [exact (NativeUnrTableArguments.walks_together _ _ _ Path _ _ Walk)|].
      split; [unfold requests in *;now rewrite !flat_map_app,Cost,No,Free|exact (conj Through Ready)].
  - left.
    destruct (response_progress i origin es (turn (actual i)) tau own held k K M d
      (Normal (polynomial_error err)) (fun v => prepared_exit n (CReturn v)) K
      (State M (after err (S d))) (rejected_answer (actual i) d err) (copy_request err (S d))
      Run Here (polynomial_rejected _ _ _ _ _ _ _ _ _ _ _ Bad))
      as (ns & fs & final & Bill & Same & Rest & Through & Ready).
    exists tau,(after err (S d)),(rejected_answer (actual i) d err),(events ++ fs),final.
    split; [unfold after;destruct (owns_storage err);lia|].
    assert (Good : early_value (rejected_answer (actual i) d err) /\
      charged (actual i) (miss_status (rejected_answer (actual i) d err)) (requests (es ++ ns))).
    { unfold rejected_answer. destruct (refusal (actual i) err (S d)) as [ex|] eqn:Denied.
      - destruct (copied_error_charge _ es ns _ _ _ Denied Bill) as [Paid Raise].
        split; [exact Raise|]. intros x Eq Reject. injection Eq as <-. exact (Paid ex eq_refl Reject).
      - split; [exists err;now split|intros x Eq;discriminate Eq]. }
    pose proof (NativeUnrTableArguments.walks_together _ _ _ Path _ _ Rest) as Walk.
    split; [exact (proj1 Good)|].
    split;[destruct (rejected_answer _ _ _);exact Walk|].
    split;[destruct (rejected_answer _ _ _);exact Ready|].
    refine (ordinary_cache_path i (turn (actual i)) tau own (prepared_exit n) K origin first
      M (after err (S d)) _ (es ++ ns) (events ++ fs) final _ _ _ _ (proj2 Good)).
    + destruct (rejected_answer _ _ _);exact (physical_client _ _ _ Walk).
    + unfold requests in *. now rewrite !flat_map_app,Cost,Bill,Same.
    + destruct (rejected_answer _ _ _);exact Through.
    + destruct (rejected_answer _ _ _);exact Ready.
Qed.

Theorem read_miss : forall i sigma own h M c a term ty n f key K v w s ds limits G r St,
  let cmd := value_miss a term ty n f key in
  let env := prepared_env a term ty n f key in
  let k := polynomial_after env (prepared_exit n) in let poly := Normalize.read w s v in
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w -> client_at i first origin ->
  read_failure i sigma own h M c a term ty n f key K \/
  (Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    expression_started i sigma own h M c a term ty n f key K w s poly).
Proof.
  intros i sigma own h M c a term ty n f key K v w s ds limits G r St
    cmd env k poly origin first Ow Fit Builder Norm Size Ty Width At.
  destruct (read_miss_on_client i sigma own h M c a term ty n f key K v w s ds limits G r St
    Ow Fit Builder Norm Size Ty Width At)
    as [(tau & nextc & answer & events & held & Time & Early & _ & _ & Path)|
        (Ok & Fits & d & tau & es & events & last & Time & Low & Walk & Rest)].
  - left. exists tau,nextc,answer. exact (conj Time (conj Early Path)).
  - right. split;[exact Ok|]. split;[exact Fits|]. exists d,tau,es,events,last.
    exact (conj Time (conj Low (conj (physical_client _ _ _ Walk) Rest))).
Qed.
