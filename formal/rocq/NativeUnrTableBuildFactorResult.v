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
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableStaticTypes.
From CppL Require NativeKernelLinearValueModel.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathState.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTablePathConvertText NativeUnrTableSubtractLoop.
From CppL Require NativeUnrTablePathFind NativeUnrTableValueLookup.
From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableBuildFactor
  NativeUnrTableBuildFactorCalls NativeUnrTableBuildFactorFlow NativeUnrTableBuildReturn NativeUnrTableBuildWrapBound NativeUnrScope.
From CppL Require NativeUnrTableClientRoute NativeUnrTablePathGuard NativeKernelLinearMembers.
Module P := NativeUnrTablePathValue.
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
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
Local Abbreviation choices i := (turn (actual i)).

(* A division lookup may have drawn a different sequence of comparisons.
   At the call boundary the two clock intervals are disjoint. *)
Lemma join_terms : forall i before after sigma own ret K origin initial N result
    middle point es,
  NativeUnrTablePathGuard.followed initial es point ->
  through_call i origin (table_reply i before) es middle ->
  bound_path i after sigma own ret K middle point N result ->
  bound_path i (NativeUnrTablePathRepeat.combine_turns middle before after)
    sigma own ret K origin initial N result.
Proof.
  intros * (events & Path & Cost) Run (f & ns & fs & final & Rest & Same & Through & Ready & Paid).
  exists f,(es ++ ns),(events ++ fs),final.
  split; [eapply physical_join; eassumption|].
  split; [unfold requests in *;now rewrite !flat_map_app,Cost,Same|].
  split.
  - refine (NativeUnrTablePathRepeat.join_same _ _ _ _ _ _ _ _ Run Through _).
    destruct result;intros [Bad|Bad];discriminate Bad.
  - split; [exact Ready|]. now apply paid_tail.
Qed.

Definition factor_exit env ret d w (route : option (list place)) :=
  match route with
  | None => after_case env ret d
  | Some _ => after_terms env ret d (Nat.eqb w 0)
  end.

Definition factor_error err := RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err).

Lemma factor_rejected : forall E M n a term ty f key d K w j route b err ret,
  let env := prepared_env a term ty n f key in
  let k := factor_callback env ret d w j route in
  let exit := factor_exit env ret d w route in
  core_error err ->
  passage E (copy_request err (S b)) (Running (k (factor_error err)) K (State M b))
    (ends (fun v => exit (CReturn v)) K (State M (after err (S b))) (rejected_answer E b err)).
Proof.
  intros * (kind & detail & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind kind);(F_detail,VStr detail)]).
  unfold k,exit,factor_callback,factor_exit,factor_error.
  destruct route as [ps|]; [destruct (Nat.eqb w 0)|]; forward_error "factor" err detail.
Qed.

Lemma factor_failed : forall i base sigma own held M n a term ty f key d K w j route b prior ret
    origin initial es,
  let env := prepared_env a term ty n f key in
  let k := factor_callback env ret d w j route in
  let exit := factor_exit env ret d w route in
  let node := response_point (actual i) sigma own held k K prior 0 in
  let endset := (sigma,ends k K (State M b) prior) in
  ((exists v, prior = Normal (factor_error v) /\ core_error v) \/
    (exists e, prior = Thrown e /\ caused (actual i) es e)) ->
  NativeUnrTablePathGuard.followed initial es node ->
  through_call i origin (table_reply i base) es endset -> client_at i node endset ->
  exists status, bound_path i base sigma own exit K origin initial M status /\
    status <> Normal CNext /\ (exists answer, status = NativeUnrTableValueLookup.cache_answer answer /\
      (early_value answer \/ exists e, answer = Thrown e)).
Proof.
  intros * [(v & -> & Err)|(e & -> & c & part & ds & Used & Serve)] (events & Path & Cost) Run At.
  - pose proof (factor_rejected (actual i) M n a term ty f key d K w j route b v ret Err) as Forward.
    unfold rejected_answer in Forward. destruct (refusal (actual i) v (S b)) as [err|] eqn:Copy.
    + exists (Thrown err). split.
      2: { split; [discriminate|]. exists (Thrown err). split; [reflexivity|right;now exists err]. }
      refine (wrapped_control i base sigma own exit K _ _ M (Thrown err)
        es events held k K M b (Normal (factor_error v)) (after v (S b)) (copy_request v (S b)) Path Cost Run At Forward _).
      unfold refusal in Copy. unfold copy_request. destruct (owns_storage v); [|discriminate Copy].
      intros ex Eq _. injection Eq as <-. exists (S b),0,(copy_needs v).
      split; [apply in_or_app;right;now left|exact Copy].
    + exists (Normal (CReturn (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false v)))).
      split.
      2: { split; [discriminate|].
           exists (Normal (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false v))).
           split; [reflexivity|left]. exists v. now split. }
      refine (wrapped_control i base sigma own exit K _ _ M (Normal (CReturn (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false v))))
        es events held k K M b (Normal (factor_error v)) (after v (S b)) (copy_request v (S b)) Path Cost Run At Forward _).
      intros ex Eq; discriminate Eq.
  - exists (Thrown e). split.
    2: { split; [discriminate|]. exists (Thrown e). split; [reflexivity|right;now exists e]. }
    refine (wrapped_control i base sigma own exit K _ _ M (Thrown e)
      es events held k K M b (Thrown e) b [] Path Cost Run At _ _).
    + apply resting.
    + intros ex Eq _. injection Eq as <-. exists c,part,ds. split; [|exact Serve].
      rewrite app_nil_r. apply in_flat_map. exists (RequestAt c part ds). split; [exact Used|now left].
Qed.

Definition after_operand env ret d w (route : option (list place)) :=
  match route with
  | None => after_case env ret d
  | Some ps =>
      let exact := Nat.eqb w 0 in
      P.loop_return (expression_names env d) subtract_kind None (term_step exact) ps
        (after_terms env ret d exact)
  end.

Definition operand_amount (route : option (list place)) w cf :=
  match route with None => 1%Z | Some _ => Linear.centered w cf end.

Theorem write_operand : forall i sigma own h M n a term ty f key d K w s poly g rs b ix ret
    D cq t fs j route cf ds limits G r St,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := factor_callback env ret d w j route in
  let cmd := k (NativeUnrTablePathFind.as_index ix) in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State N b)) in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  S d < b -> fits_index ix -> nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf ->
  natural_table T_terms D cq 0 t (map fst rs) -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false -> client_at i before start ->
  factor_stored i own (after_operand env ret d w route) K start before M d w s poly rs ix
    (operand_amount route w cf) cq.
Proof.
  intros * Ow Fit Below Model Ty OK Fresh Index Position Wide Table Kept Absent At.
  destruct route as [ps|].
  - destruct w.
    + exact (exact_stored i sigma own h M n a term ty f key d K 0 s poly g rs b ix
        (after_terms env ret d true) D cq t _ j ps cf fs Fresh Index Position Wide Table Kept Absent At).
    + exact (centered_stored i sigma own h M n a term ty f key d K (S w) s poly g rs b ix
        (after_terms env ret d false) D cq t _ j ps cf fs ds limits G r St
        Ow Fit Below Model Ty OK Fresh Index Position Wide Table Kept Absent At).
  - exact (single_stored i sigma own h M n a term ty f key d K w s poly g rs b ix
      (after_case env ret d) D cq t _ Fresh Index Table Kept Absent At).
Qed.
