(* Resume the conversion on the physical response of Builder::value.
   The new expression uses the same singleton insertion as Builder::variable. *)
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

Definition operand_checked :=
  SIf false SSkip (CExpr (EUn UNot (EId "operand" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "operand" []) "error") []])))) SSkip.
Definition converted_local := SDecl (TyName "Expression" []) "converted" INone.
Definition converted_terms :=
  SExpr (ECall (EMember (EMember (EId "converted" []) "terms") "emplace")
      [EId "variable" []; EBraced (TyName "Wide" []) [EInt 1 SufNone]]).
Definition inspect_operand rest := SSeq operand_checked (SSeq converted_local (SSeq converted_terms rest)).

Lemma converted_site : forall tail,
  kernel_function 448 = Some (conversion_method type_of_call (inspect_source tail)) ->
  exists rest, tail = inspect_operand rest.
Proof.
  intros * Site.
  assert (At : exists rest, kernel_function 448 = Some
      (conversion_method type_of_call (inspect_source (inspect_operand rest)))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists rest, decl = Some (conversion_method type_of_call (inspect_source (inspect_operand rest)))).
    eexists. reflexivity. }
  destruct At as [rest At]. rewrite At in Site. injection Site as <-. now exists rest.
Qed.

Definition operand_box ok v := VExp (RClass C_Expression) (RClass C_CoreError) ok v.
Definition converted_tail a n p f d rest :=
  run_statement division_kind None
    (("converted",LObj (RClass C_Expression) (at_cell (S d))) ::
     ("operand",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) (at_cell d)) ::
     ("from",LObj (RClass C_IntType) (at_cell (S f))) :: source_env a n p (at_cell f))
    rest (fun _ => done CNext) (fun u => Leave (Leave (Leave (Leave (after_conversion n u))))).
Definition operand_store M (d : nat) v := (d,Cell 0 (operand_box true v)) :: M.
Definition operand_stack f d K := Automatic (S d) :: Automatic d :: reading_stack f K.
Definition converted_cmd a n p f d rest := single_call (S d) (at_cell n) (converted_tail a n p f d rest).
Definition converted_store M d v := tick (born (enc_expression [] 0) (State (operand_store M d v) (S d))).

Local Ltac first_command :=
  lazymatch goal with |- passage ?E ?cost (Running ?cmd ?K ?s) ?z =>
    let c := eval hnf in cmd in change (passage E cost (Running c K s) z)
  end.

Local Ltac begin_source :=
  apply pass_begin; cbn [born memory next].

Local Ltac load_source :=
  first_command; eapply pass_load;
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].

Local Ltac pass_field :=
  first_command; eapply pass_part;
    [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|].

Lemma converted_call : forall E a n p f rest d M K v,
  let c := Begin (operand_box true v) (operand_tail a n p f (inspect_operand rest)) in
  passage E [] (Running c (reading_stack f K) (State M d))
    (Running (converted_cmd a n p f d rest) (operand_stack f d K) (converted_store M d v)).
Proof.
  intros *. begin_source. load_source. first_command. begin_source.
  first_command. apply pass_order; intro digit.
  cbv beta.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "converted" []) "terms") = true) by (vm_compute; reflexivity).
  rewrite Mark.
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list [RLoc (at_cell n);RVal (V_wide 1)] digit _ A fn k) _)
  end.
  - constructor; [intro k; apply resting|constructor; [intro k; apply resting|constructor]].
  - apply resting.
Qed.

Lemma reject_operand : forall E a n p f rest d M K err,
  let c := Begin (operand_box false err) (operand_tail a n p f (inspect_operand rest)) in
  core_error err ->
  passage E (rejection_cost d err) (Running c (reading_stack f K) (State M d))
    (ends (fun v => Leave (Leave (return_from_type n v))) (reading_stack f K)
      (State M (rejection_clock d err)) (rejected_type E d err)).
Proof.
  intros * (kind & msg & _ & ->).
  begin_source. load_source.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "operand" = None)
    by (subst; vm_compute; reflexivity).
  assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "operand" []) = false)
    by (subst; vm_compute; reflexivity).
  first_command.
  change (NativeUnrSource.object_class marks division_scope (("operand",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) (at_cell d)) ::
      ("from",LObj (RClass C_IntType) (at_cell (S f))) :: source_env a n p (at_cell f))
    (EId "operand" [])) with (NativeUnrMarks.declared_class marks division_scope "operand").
  rewrite Plain. first_command. rewrite Outside. subst marks.
  load_source. pass_field.
  first_command. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|].
  destruct msg.
  { first_command. apply pass_leave. apply resting. }
  unfold rejection_cost, rejected_type, rejection_clock. cbn [owns_storage orb].
  first_command. apply pass_acquire. cbn [tick next memory].
  destruct (serve E _ _ _).
  - apply pass_drop. apply resting.
  - first_command. apply pass_leave. apply resting.
Qed.

Definition conversion_heap a N n ix r := memory (conversion_frame a N n ix (S r)).
Definition read_heap a N n ix r f fw fs :=
  memory (after_types (conversion_heap a N n ix r) f fw fs).

Lemma operand_update : forall a N n ix r f fw fs M,
  a < n -> n < f ->
  (exists cell, M = update a cell (read_heap a N n ix r f fw fs)) ->
  exists H, M = read_heap a H n ix r f fw fs.
Proof.
  intros * Low Fresh (cell & ->).
  exists (update a cell N). unfold read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at.
  cbn [tick born memory next]. rewrite !NativeUnrTableTree.update_cons_ne by lia. reflexivity.
Qed.

Lemma operand_return : forall E a N n ix r f fw fs k K d result,
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  a < n -> n < f -> NativeKernelLinear.level_at L a r ->
  (Z.of_nat (S r) < 4294967296)%Z ->
  exists H, NativeKernelLinearMembers.moved a N H /\ NativeKernelLinear.level_at H a (S r) /\
    passage E [] (ends (fun v => Leave (Leave (return_from_type n v))) (reading_stack f stack)
      (State L d) result) (ends k K (State H d) result).
Proof.
  intros * Low Fresh Level Small.
  assert (Base : NativeKernelLinear.level_at N a r).
  { unfold NativeKernelLinear.level_at, L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at in Level.
    cbn [tick born memory next] in Level.
    rewrite !NativeCxxLogic.fetch_there in Level by (cbn [root]; lia). exact Level. }
  destruct (level_raise _ _ _ Base) as (H & Put).
  exists H. rewrite (fuel_restored _ Small) in Put.
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Put) as [Change Restored].
  split; [exact Change|]. split; [exact Restored|].
  rewrite <- (fuel_restored _ Small) in Put.
  refine (passage_join E [] _ _ [] _ _ (conversion_return E a N n ix H r d k K result Low Base Put)).
  destruct result; cbn [ends].
  - apply pass_leave. apply pass_leave. apply resting.
  - apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition operand_exit i entry plan head sigma own h call F M d prior k K a r costs finish result :=
  let site := (sigma,ends call F (State M d) prior) in
  let node := response_point (actual i) sigma own h call F prior 0 in
  exists es events held H,
    let target := (sigma,ends k K (State H finish) result) in
    let final := response_point (actual i) sigma own held k K result 0 in
    requests es = costs /\ requests events = costs /\
    host_walk node events final /\
    through_call i site (table_reply i plan) es target /\
    through_call i entry (table_reply i plan) (head ++ es) target /\
    client_at i final target /\ NativeKernelLinear.level_at H a (S r).

Lemma operand_ends : forall i entry plan head sigma own h call F M d prior k K a r costs finish result
    N n ix f fw fs,
  let site := (sigma,ends call F (State M d) prior) in
  let node := response_point (actual i) sigma own h call F prior 0 in
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  a < n -> n < f -> NativeKernelLinear.level_at L a r ->
  (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i entry (table_reply i plan) head site ->
  client_at i node site ->
  passage (actual i) costs (snd site)
    (ends (fun v => Leave (Leave (return_from_type n v))) (reading_stack f stack) (State L finish) result) ->
  operand_exit i entry plan head sigma own h call F M d prior k K a r costs finish result.
Proof.
  intros * Low Fresh Level Small Before At Text.
  destruct (operand_return (actual i) a N n ix r f fw fs k K finish result Low Fresh Level Small)
    as (H & _ & Restored & End).
  assert (ToCaller : passage (actual i) costs (snd site) (ends k K (State H finish) result)).
  { rewrite <- (app_nil_r costs). eapply passage_join; [exact Text|exact End]. }
  destruct (response_progress i entry head plan sigma own h call F M d prior k K
    (State H finish) result costs Before At ToCaller) as (es & events & held & Cost & Paid & Walk & Full & Back).
  exists es,events,held,H. split; [exact Cost|]. split; [exact Paid|]. split; [exact Walk|]. split.
  { apply keep_course; [|destruct result; intros [Bad|Bad]; discriminate].
    exact (source_suffix _ _ _ _ _ (proj1 Before) _ _ (proj1 Full)). }
  exact (conj Full (conj Back Restored)).
Qed.
