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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize NativeUnrBufferStack.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathOutcome NativeUnrTableBuildPrefixExit
  NativeUnrTablePathSelector NativeUnrTablePathQuotient NativeUnrTablePathConvertReturn.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathDuplicate.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_) (only parsing).


Lemma empty_conversion : forall E a M n ix k K fail,
  let c := S (S (S n)) in let f := diagnostic_clock E c exhausted in
  fail (malformed_reply exhausted) = after_conversion n
    (CReturn (rejected (NativeKernelSubtractDiagnostic.malformed exhausted))) ->
  passage E (diagnostic_cost c exhausted)
    (Running (report_limit fail) (conversion_stack n k K) (conversion_frame a M n ix 0))
    (ends k K (State M f) (no_level E c)).
Proof.
  intros * ReturnError.
  refine (passage_join E _ _ _ [] _
    (report_passage E exhausted (memory (conversion_frame a M n ix 0)) c (conversion_stack n k K) fail) _).
  unfold f,diagnostic_clock,diagnostic_result,no_level,conversion_stack,short_stack,conversion_frame.
  destruct (serve E c 0 _); cbn [ends].
  - refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
    refine (passage_join E [] _ _ [] _ (release_inactive E a ((n,index_cell ix)::M) (S n) _ _ _) _).
    refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros; reflexivity.
    + unfold frame_at. cbn [born memory next]. apply pass_drop. apply pass_drop.
      refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|apply resting].
  - rewrite ReturnError. expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_inactive E a ((n,index_cell ix)::M) (S n) _ _ _) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. apply pass_leave. step_control. apply resting.
Qed.

Lemma conversion_at_limit : forall i origin first pre base sigma own h M n K a ix p k w s x,
  let c := convert_entry a ix p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> fits_index ix ->
  fetch M (fuel_place a) = Some (enc_fuel 0) ->
  definition_answer i origin first own M k K.
Proof.
  intros * Prior Before Seen Prim Fit Fuel.
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  destruct (opens_conversion_exact a M n 0 M p k K ix w s x
    (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low) ltac:(lia) Fuel eq_refl
    (NativeCxxLogic.fetch_root _ _ _ _ Prim Low) Prim Fit)
    as (cmd & rest & _ & Run & fail & -> & Callback).
  exact (definition_limit i origin first pre base sigma own h c M n K k fail
    (conversion_stack n k K) (memory (conversion_frame a M n ix 0)) (S (S (S n)))
    Prior Before Seen Run (empty_conversion (actual i) a M n ix k K fail (Callback _))).
Qed.

Lemma variable_at_limit : forall i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    w s x ds limits G St,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let resume := fun env => run_statement variable_kind None env SSkip cont in
  let ret := fun v => Leave (Leave (index_exit finish n v)) in
  let cv := conversion_branch definition_test definition_error SSkip in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv definition_test definition_error SSkip resume ret in
  let entry := (sigma,Running cmd F (State H (S d))) in
  let node := at_host i sigma own h cmd F in
  let factor := Syntax.Prim Syntax.OConvert w s [x] in
  followed first pre node -> through_call i origin (table_reply i base) pre entry ->
  client_at i node entry -> fetch H (at_cell b) = Some (enc_of_term factor) ->
  fetch H (at_cell c) = Some (V_index ix) -> fits_index ix ->
  fetch H ty = Some (type_value w s) -> fetch H q = Some (factor_vector [factor]) ->
  NativeUnrBufferHost.whole own q = false ->
  NativeKernelLinear.builder_at H a ds limits G 0 St ->
  index_answer i origin first own H finish n F ix.
Proof.
  intros * Prior Before Seen Term Read Size Ty Factors Proper Model.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  destruct (conversion_selected i origin pre base sigma own h H (S d) F a b (at_cell c) (at_cell f)
    (at_cell (S n)) (RClass 9%positive) ty q (at_cell sf) variable_kind None
    definition_test definition_error SSkip definition_test definition_error SSkip resume ret ix w s x _
    fields (proj1 Before) Seen Term Factors Proper Ty Read Size Obj)
    as (cl & es & events & saved & Look & Quiet & Free & Walk & Full & At).
  destruct (pointed_builder H (S d) a b cl ds limits G 0 St Syntax.OConvert w s [x]
    (running_below _ _ _ _ _ _ _ _ Seen) Model Term Look) as (New & _ & Prim).
  refine (definition_returns i origin first own false a ty q finish n f c b sf (S d)
    (Cell 0 (VPtr (Some (prim_at (at_cell b) (generation cl))))) H F ix Read _).
  exact (conversion_at_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (follow_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Free (eq_sym Quiet)))
    Full At Prim Size (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ New))).
Qed.
