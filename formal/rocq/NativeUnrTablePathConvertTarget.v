(* Choose between the unbounded and machine conversion suffixes on the
   actual source methods. Both range arguments are read at their live sites. *)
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

Definition equal_method := linear_function "Builder::equal" 0.
Definition target_place p := NativeCxxValue.member p F_type.
Definition type_query id name := ECall (EFunction id) [EId name []].
Definition equal_result :=
  SReturn (Some (ECall (EMethod EThis true C_Builder equal_method)
    [EId "converted" []; EUn UDeref (EId "operand" [])])).
Definition unbounded_source :=
  SIf false SSkip (CExpr (type_query 500 "from"))
    (SBlock (SExpr (ECall (EMember (EId "ranges_" []) "try_emplace")
      [EId "variable" []; type_query 430 "from"; type_query 431 "from"]))) SSkip.
Definition unbounded_target :=
  SIf false SSkip (CExpr (type_query 501 "target"))
    (SBlock (SSeq unbounded_source equal_result)) SSkip.
Definition inspect_target next := SSeq unbounded_target next.

Lemma target_site : forall rest,
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  exists next, rest = inspect_target next.
Proof.
  intros * Site.
  assert (At : exists next, kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand (inspect_target next))))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists next, decl = Some
      (conversion_method type_of_call (inspect_source (inspect_operand (inspect_target next))))).
    eexists. reflexivity. }
  destruct At as [next At]. rewrite At in Site. injection Site as <-. now exists next.
Qed.

Lemma registered_width : forall M a ds limits G r St w sign x,
  NativeKernelLinear.builder_at M a ds limits G r
    (NativeKernelLinearVariable.variable_registered St w sign x) ->
  Syntax.int_ty_ok w sign = true.
Proof.
  intros * Builder.
  destruct (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Builder)
    as (_ & _ & _ & _ & _ & _ & Types & _).
  apply every_forall in Types. rewrite Forall_forall in Types.
  apply (Types (Linear.mkV Linear.RValue w sign x (Linear.enone 0))).
  destruct w; apply in_or_app; right; now left.
Qed.

Lemma machine_test : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true ->
  table_path E 500 [RLoc ty] s [] s (Normal (RVal (VBool (negb (Nat.eqb w 0))))).
Proof.
  intros * Read OK k K. destruct w as [|w].
  2: { exact (machine_passage _ _ _ _ _ _ _ Read OK). }
  nested_call.
  expose_source. eapply pass_peek; [exact Read|reflexivity|].
  call_number 495%positive.
  expose_source. eapply pass_peek; [exact Read|reflexivity|].
  expose_source. eapply pass_load;
    [exact (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) 0) Read eq_refl)|reflexivity|reflexivity|].
  expose_source. step_control. expose_source. step_control. apply resting.
Qed.

Definition lifting_insert :=
  SExpr (ECall (EMember (EId "ranges_" []) "try_emplace")
      [EId "variable" []; type_query 430 "from"; type_query 431 "from"]).
Definition check_machine a n p f d (b : bool) :=
  converted_tail a n p f d (if b then SSeq lifting_insert equal_result else equal_result).

Lemma target_decision : forall E a n p f d next s K w sign,
  let c := converted_tail a n p f d (inspect_target next) in
  fetch (memory s) (target_place p) = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true ->
  (w = 0 ->
    exists guard,
      passage E [] (Running c K s) (Running (Invoke 500 [RLoc (at_cell (S f))] guard) K s) /\
      forall b, guard (RVal (VBool b)) = check_machine a n p f d b) /\
  (w <> 0 -> passage E [] (Running c K s) (Running (converted_tail a n p f d next) K s)).
Proof.
  intros * Read OK.
  assert (Go : exists k, passage E [] (Running c K s)
    (Running (Invoke 501 [RLoc (target_place p)] k) K s) /\
    k (RVal (VBool false)) = converted_tail a n p f d next /\
    exists guard, k (RVal (VBool true)) = Invoke 500 [RLoc (at_cell (S f))] guard /\
      forall b, guard (RVal (VBool b)) = check_machine a n p f d b).
  { eexists. split; [expose_source; apply resting|].
    split; [reflexivity|]. eexists. split; [reflexivity|]. intros []; reflexivity. }
  destruct Go as (k & Start & Machine & guard & Lift & Cases).
  pose proof (passage_join E [] _ _ [] _ Start (unbounded_passage E s (target_place p) w sign Read OK k K)) as Step.
  cbn [ends] in Step. split.
  - intros ->. exists guard. split; [rewrite <- Lift; exact Step|exact Cases].
  - intros MachineWidth. rewrite (proj2 (Nat.eqb_neq _ _) MachineWidth), Machine in Step. exact Step.
Qed.

Definition lo_bound fw fs := Semantics.min_int fw fs.
Definition hi_bound fw fs := Semantics.max_int fw fs.
Definition lift_call a n p f d fw fs := range_call false a (at_cell n) (lo_bound fw fs) (hi_bound fw fs)
  (fun _ => converted_tail a n p f d equal_result).

Lemma lift_bounds : forall E a n p f d s K fw fs,
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width fw ->
  passage E [] (Running (check_machine a n p f d true) K s)
    (Running (lift_call a n p f d fw fs) K (tick s)).
Proof.
  intros * From Width.
  expose_source. apply pass_order; intro digit.
  cbv beta.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EId "ranges_" []) = true) by (vm_compute; reflexivity).
  rewrite Mark.
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?y :: ?t2 =>
        let last := eval hnf in t2 in lazymatch last with ?z :: _ => constr:([x;y;z]) end end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list
        [RLoc (at_cell n);RVal (V_wide (lo_bound fw fs));RVal (V_wide (hi_bound fw fs))] digit _ A fn k) _)
  end.
  - constructor; [intro k; apply resting|].
    constructor; [intro k; exact (minimum_passage E (tick s) _ _ _ From Width k K)|].
    constructor; [intro k; exact (maximum_passage E (tick s) _ _ _ From Width k K)|constructor].
  - apply resting.
Qed.

Definition equal_cmd a d k :=
  Invoke equal_method [RLoc (at_cell a);RLoc (at_cell (S d));RLoc (payload d)] k.
Definition equal_resume n (k : rv -> command) :=
  forall ok v, k (RVal (VExp RUnit (RClass C_CoreError) ok v)) =
    Leave (Leave (Leave (Leave (return_from_type n (RVal (VExp RUnit (RClass C_CoreError) ok v)))))).
Lemma finish_equal : forall E a n p f d K M c ix v fields,
  let N := (S d,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: operand_store M d v in
  let st := State N c in
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> a < d ->
  exists call, equal_resume n call /\ passage E []
    (Running (converted_tail a n p f d equal_result) K st)
    (Running (equal_cmd a d call) K (tick st)).
Proof.
  intros * Builder Low.
  assert (Read : fetch N (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,operand_store. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia). exact Builder. }
  eexists. split.
  2: {
    expose_source. apply pass_order. intro digit. cbv beta.
    lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
      let head := eval hnf in us in
      let list := lazymatch head with ?x :: ?t1 =>
        let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
      change us with list;
      refine (passage_join E [] _ _ [] _
        (arguments_in_order E _ state list [RLoc (at_cell (S d));RLoc (payload d)] digit _ A fn k) _)
    end.
    - constructor; [intro k; apply resting|]. constructor; [|constructor]. intro k.
      assert (Box : fetch N (at_cell d) = Some (operand_box true v)).
      { unfold N. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      assert (CellAt : lookup d N = Some (Cell 0 (operand_box true v))).
      { unfold N. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
      expose_source. eapply pass_load; [exact Box|reflexivity|reflexivity|].
      expose_source. eapply pass_load; [exact Box|reflexivity|reflexivity|].
      expose_source. eapply pass_part; [exact CellAt|reflexivity|apply resting].
    - expose_source. eapply pass_peek; [exact Read|reflexivity|apply resting].
  }
  intros [] x; reflexivity.
Qed.

Definition conversion_next a n p f d next w fw fs :=
  match w,fw with
  | 0,0 => converted_tail a n p f d equal_result
  | 0,S _ => lift_call a n p f d fw fs
  | S _,_ => converted_tail a n p f d next
  end.
Definition next_store s w fw :=
  match w,fw with 0,S _ => tick s | _,_ => s end.

Theorem target_passage : forall E a n p f d next s K w sign fw fs,
  let c := converted_tail a n p f d (inspect_target next) in
  fetch (memory s) (target_place p) = Some (type_value w sign) ->
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  Syntax.int_ty_ok w sign = true -> Syntax.int_ty_ok fw fs = true ->
  passage E [] (Running c K s) (Running (conversion_next a n p f d next w fw fs) K (next_store s w fw)).
Proof.
  intros * Target From OK Valid.
  destruct (target_decision E a n p f d next s K w sign Target OK) as [Lift Machine].
  destruct w as [|w]; [|exact (Machine (Nat.neq_succ_0 _))].
  destruct (Lift eq_refl) as (guard & Begin & Check).
  refine (passage_join E [] _ _ [] _ Begin _).
  refine (passage_join E [] _ _ [] _ (machine_test _ _ _ _ _ From Valid guard K) _).
  cbn [ends]. rewrite Check. destruct fw as [|fw]; [apply resting|].
  exact (lift_bounds E a n p f d s K (S fw) fs From
    (NativeKernelLinearConstraints.type_machine _ _ Valid (Nat.neq_succ_0 _))).
Qed.
