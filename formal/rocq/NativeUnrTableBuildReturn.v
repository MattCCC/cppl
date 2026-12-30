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
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
From CppL Require NativeUnrBufferReview.
From CppL Require Import NativeUnrTableClientCalls NativeUnrTableBuildRead.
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


Local Abbreviation choices i := (table_reply i (turn (actual i))).

Definition helper_reply i sigma own h cmd K M c k f result :=
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  exists tau held es events,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    physical_path first events final /\ requests es = requests events /\
    through_call i origin (choices i) es target /\ client_at i final target /\
    charged (actual i) result (requests es).

Definition helper_client i sigma own h cmd K M c k f result :=
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  exists tau held es events,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    walk NativeUnrBufferEndpoint.point event non_table_step first events final /\ requests es = requests events /\
    through_call i origin (choices i) es target /\ client_at i final target /\
    charged (actual i) result (requests es).

Lemma helper_physical : forall i sigma own h cmd K M c k f result,
  helper_client i sigma own h cmd K M c k f result ->
  helper_reply i sigma own h cmd K M c k f result.
Proof.
  intros * (tau & held & es & events & Walk & Rest).
  exists tau,held,es,events. exact (conj (physical_client _ _ _ Walk) Rest).
Qed.

(* The prefix evaluates only the arguments. The helper is an actual
   reviewed callee, so the complete response, including exceptions, has
   the same trace as the physical client. *)
Lemma client_from_trace : forall i tau own h cmd K M n events next J L d,
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M n)) ->
  @client_trace_in ClientOnly (actual i) (Running cmd K (State M n)) events (Running next J (State L d)) ->
  exists final, walk NativeUnrBufferEndpoint.point event non_table_step
    (at_host i tau own h cmd K) events (at_host i tau own final next J) /\
    client_at i (at_host i tau own final next J) (tau,Running next J (State L d)).
Proof.
  intros * ((_ & Seen) & (G & Lead & Accounts & Tags) & _) Run.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen;assumption).
  assert (Early : forall a, own a = true -> a < n).
  { assert (Eq : n = NativeCxxValue.next (client h)) by (inversion Seen;reflexivity).
    rewrite Eq. exact (proj2 Tidy). }
  pose proof Run as Trace.
  assert (Same : actual i = NativeCxxOrderBridge.turning (actual i) (turn (actual i)))
    by (generalize (actual i);intros [];reflexivity).
  rewrite Same in Trace.
  destruct (trace_grants i (turn (actual i)) _ _ _ Trace I own G tau Lead Accounts Tags Early)
    as (F & Path & Keeps).
  destruct (replayed _ _ _ _ Run I tau own h Seen Tags)
    as (final & Walk & _ & Visible & Marked).
  exists final. split;[exact Walk|]. split;[exact (conj eq_refl Visible)|].
  split;[exists F;exact (conj Path (conj Keeps Marked))|exact I].
Qed.

Lemma helper_synchronized : forall i sigma own h cmd K M c k f result a ds limits G r St j args,
  let origin := (sigma,Running cmd K (State M c)) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  client_at i (at_host i sigma own h cmd K) origin -> S c <= f ->
  passage (actual i) [] (Running cmd K (State M c)) (Running (Invoke j args k) K (State M (S c))) ->
  NativeUnrBufferReview.client_number j = true ->
  reports (replying (environment i) (choices i)) (Invoke j args) (State M (S c))
    (charged (actual i) result) (State M f) result ->
  exists tau held es,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    walk NativeUnrBufferEndpoint.point event non_table_step (at_host i sigma own h cmd K) es final /\
    through_call i origin (choices i) es target /\ client_at i final target /\
    charged (actual i) result (requests es).
Proof.
  intros * Ow Fit Builder At Time Start Number Evaluated.
  destruct (Start (turn (actual i))) as (pre & Steps & No).
  pose proof (trace_course _ _ _ _ _ Steps sigma) as Trace.
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (client_from_trace _ _ _ _ _ _ _ _ _ _ _ _ _ At Steps) as (entry & Walk & Link).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Same.
  destruct (project_client i (choices i) sigma own entry j args k K M (S c) _ a _ _ M f result
     Link Obj Same Time Number Evaluated)
    as (es & tau & cl & Paid & Run & Back & Path).
  exists tau,(replaced a cl f entry),(pre ++ es).
  split; [exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ (Path Ow Fit eq_refl))|].
  split.
  { apply keep_course; [eapply course_app; [exact Trace|exact (proj1 Run)]|].
    destruct result;intros [Bad|Bad];discriminate Bad. }
  split; [exact Back|]. now apply paid_tail.
Qed.

Lemma helper_on_client : forall i sigma own h cmd K M c k f result a ds limits G r St j args,
  let origin := (sigma,Running cmd K (State M c)) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  client_at i (at_host i sigma own h cmd K) origin -> S c <= f ->
  passage (actual i) [] (Running cmd K (State M c)) (Running (Invoke j args k) K (State M (S c))) ->
  NativeUnrBufferReview.client_number j = true ->
  reports (replying (environment i) (choices i)) (Invoke j args) (State M (S c))
    (charged (actual i) result) (State M f) result ->
  helper_client i sigma own h cmd K M c k f result.
Proof.
  intros * Ow Fit Builder At Time Start Number Evaluated.
  destruct (helper_synchronized i sigma own h cmd K M c k f result a ds limits G r St j args
    Ow Fit Builder At Time Start Number Evaluated) as (tau & held & es & Walk & Run).
  exists tau,held,es,es. exact (conj Walk (conj eq_refl Run)).
Qed.

Lemma helper_evaluated : forall i sigma own h cmd K M c k f result a ds limits G r St j args,
  let origin := (sigma,Running cmd K (State M c)) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  client_at i (at_host i sigma own h cmd K) origin -> S c <= f ->
  passage (actual i) [] (Running cmd K (State M c)) (Running (Invoke j args k) K (State M (S c))) ->
  NativeUnrBufferReview.client_number j = true ->
  reports (replying (environment i) (choices i)) (Invoke j args) (State M (S c))
    (charged (actual i) result) (State M f) result ->
  helper_reply i sigma own h cmd K M c k f result.
Proof.
  intros * Ow Fit Builder At Time Start Number Evaluated.
  exact (helper_physical _ _ _ _ _ _ _ _ _ _ _
    (helper_on_client i sigma own h cmd K M c k f result a ds limits G r St j args
      Ow Fit Builder At Time Start Number Evaluated)).
Qed.

Theorem polynomial_on_client : forall i sigma own h M c a term ty n f key K v w s ds limits G r St,
  let cmd := value_miss a term ty n f key in
  let k := polynomial_after (prepared_env a term ty n f key) (prepared_exit n) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M c)) ->
  exists d result, S c <= d /\ polynomial_reply w s v result /\
    helper_client i sigma own h cmd K M c k d result.
Proof.
  intros * Ow Fit Builder Norm Size Ty Width At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
  destruct (polynomial_report (replying (environment i) (choices i)) M c a term ty n f key K
    v w s ds limits G r St Small Builder Norm Size Ty Width)
    as (g & p & d & result & Enter & Time & Good & Report).
  exists d,result. split; [exact Time|]. split; [exact Good|].
  exact (helper_on_client i sigma own h cmd K M c k d result a ds limits G r St 310
    (polynomial_args f g w s p) Ow Fit Builder At Time (Enter _) ltac:(vm_compute;reflexivity) Report).
Qed.

Theorem polynomial_invoked : forall i sigma own h M c a term ty n f key K v w s ds limits G r St,
  let cmd := value_miss a term ty n f key in
  let k := polynomial_after (prepared_env a term ty n f key) (prepared_exit n) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M c)) ->
  exists d result, S c <= d /\ polynomial_reply w s v result /\
    helper_reply i sigma own h cmd K M c k d result.
Proof.
  intros * Ow Fit Builder Norm Size Ty Width At.
  destruct (polynomial_on_client i sigma own h M c a term ty n f key K v w s ds limits G r St
    Ow Fit Builder Norm Size Ty Width At) as (d & result & Time & Good & Hit).
  exists d,result. exact (conj Time (conj Good (helper_physical _ _ _ _ _ _ _ _ _ _ _ Hit))).
Qed.

Lemma scalar_invoked : forall i sigma own h cmd K M c k a ds limits G r St ty w s z center,
  let origin := (sigma,Running cmd K (State M c)) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> fits_wide z ->
  client_at i (at_host i sigma own h cmd K) origin ->
  passage (actual i) [] (Running cmd K (State M c))
    (Running (Invoke (scalar_member center) (centered_args ty z) k) K (State M (S c))) ->
  exists f result, S c <= f /\ scalar_reply center w s z result /\
    helper_reply i sigma own h cmd K M c k f result.
Proof.
  intros * Ow Fit Builder Ty OK Wide At Enter.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
  destruct (scalar_report (replying (environment i) (choices i)) center M (S c) ty w s z
    (NativeCxxLogic.below_later _ (S c) _ Small (Nat.le_succ_diag_r _)) Ty OK Wide)
    as (f & result & Time & Good & Report).
  exists f,result. split; [exact Time|]. split; [exact Good|].
  refine (helper_evaluated i sigma own h cmd K M c k f result a ds limits G r St
    (scalar_member center) _ Ow Fit Builder At Time Enter _ Report).
  destruct center;vm_compute;reflexivity.
Qed.

Lemma expression_builder : forall M a d ds limits G r St ty w s poly g rs z,
  let P := expression_cells M d w s poly g rs z in
  NativeCxxLogic.below d M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) ->
  NativeKernelLinear.builder_at P a ds limits G r St /\ fetch P ty = Some (type_value w s).
Proof.
  intros * Below Builder Ty.
  assert (Ext : NativeCxxLogic.extends M P).
  { unfold P,expression_cells. do 2 (eapply NativeCxxLogic.extends_cons; [|exact Below|lia]).
    apply NativeCxxLogic.extends_refl. }
  split; [exact (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext)
        |exact (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext)].
Qed.

Theorem centered_invoked : forall i sigma own h M c a term ty n f key d K w s poly g rs ret ds limits G r St,
  let env := prepared_env a term ty n f key in let cmd := finite_end env d ret in
  let k := finite_store env d ret in let P := expression_cells M d w s poly g rs 0 in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St -> fetch M ty = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> fits_wide (snd poly) ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State P c)) ->
  exists t result, S c <= t /\ scalar_reply true w s (snd poly) result /\
    helper_reply i sigma own h cmd K P c k t result.
Proof.
  intros * Ow Fit Below Builder Ty OK Wide At.
  destruct (expression_builder M a d ds limits G r St ty w s poly g rs 0 Below Builder Ty) as [Model Read].
  exact (scalar_invoked i sigma own h cmd K P c k a ds limits G r St ty w s (snd poly) true
    Ow Fit Model Read OK Wide At (begin_centered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Wide)).
Qed.

Theorem literal_invoked : forall i sigma own h M c a term ty n f key d K w s z ret ds limits G r St,
  let env := prepared_env a term ty n f key in let cmd := expression_body env ret d in
  let k := literal_store env ret d in let P := expression_cells M d w s ([],z) 0 [] 0 in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St -> fetch M ty = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> fits_wide z ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State P c)) ->
  exists t result, S c <= t /\ scalar_reply false w s z result /\
    helper_reply i sigma own h cmd K P c k t result.
Proof.
  intros * Ow Fit Below Builder Ty OK Wide At.
  destruct (expression_builder M a d ds limits G r St ty w s ([],z) 0 [] 0 Below Builder Ty) as [Model Read].
  exact (scalar_invoked i sigma own h cmd K P c k a ds limits G r St ty w s z false
     Ow Fit Model Read OK Wide At (begin_literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Wide)).
Qed.
