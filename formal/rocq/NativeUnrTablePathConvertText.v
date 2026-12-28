(* The source type selects either a diagnostic or the recursive value call. *)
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
From CppL Require Typing NativeKernelTypes.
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

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Import NativeKernelTypes.
Definition test_integer := header "Type::is_integer" 0.
Definition read_integer := header "Type::integer_type" 0.
Definition call_value := linear_function "Builder::value" 0.

Definition require_integer := "a conversion's operand must be an integer".
Definition source_checked :=
  SIf false SSkip (CExpr (EUn UNot (EId "source" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "source" []) "error") []])))) SSkip.
Definition source_method id := ECall (EMethod (EId "source" []) true C_Type id) [].
Definition test_source :=
  SIf false SSkip (CExpr (EUn UNot (source_method test_integer)))
    (SBlock (SReturn (Some (ECall (EFunction 426) [EStr require_integer])))) SSkip.
Definition read_source := SDecl (TyConst (TyName "IntType" [])) "from" (IEq (source_method read_integer)).
Definition source_operand := SDecl TyAuto "operand"
  (IEq (ECall (EMethod EThis true C_Builder call_value)
    [EIndex (EMember (EId "primitive" []) "arguments") (EInt 0 SufNone); EId "from" []])).
Definition inspect_source tail :=
  SSeq source_checked (SSeq test_source (SSeq read_source (SSeq source_operand tail))).

Lemma operand_site : forall rest,
  kernel_function 448 = Some (conversion_method type_of_call rest) ->
  exists tail, rest = inspect_source tail.
Proof.
  intros * Site.
  assert (At : exists tail, kernel_function 448 = Some (conversion_method type_of_call (inspect_source tail))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists tail, decl = Some (conversion_method type_of_call (inspect_source tail))).
    eexists. reflexivity. }
  destruct At as [tail At]. rewrite At in Site. injection Site as <-. now exists tail.
Qed.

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

Definition accepted_type t := source_box true (enc_ty t).
Definition payload m := extend 0 (at_cell m) PSome.

Definition source_ready a n p f tail :=
  run_statement division_kind None (source_env a n p (at_cell f))
    (SSeq read_source (SSeq source_operand tail))
    (fun _ => done CNext) (fun u => Leave (after_conversion n u)).
Definition return_from_type n v := after_conversion n (CReturn v).
Definition test_cont a n p f tail (k : rv -> command) :=
  k (RVal (VBool true)) = source_ready a n p f tail /\
  exists fail, k (RVal (VBool false)) = diagnostic require_integer fail /\
    fail (malformed_reply require_integer) =
      Leave (return_from_type n (rejected (NativeKernelSubtractDiagnostic.malformed require_integer))).

Lemma test_call : forall E a n p tail f M K t,
  let c := Begin (accepted_type t) (source_tail a n p (inspect_source tail)) in
  let st := born (accepted_type t) (State M f) in
  exists k, test_cont a n p f tail k /\ passage E [] (Running c K (State M f))
    (Running (Invoke test_integer [RLoc (payload f)] k) (Automatic f :: K) st).
Proof.
  intros *. eexists. split.
  2: { begin_source. load_source. load_source. load_source. pass_field.
       first_command. eapply pass_peek;
         [exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|apply resting]. }
  split; [reflexivity|eexists; split; reflexivity].
Qed.

Local Ltac enter_member id :=
  apply pass_invoke; [reflexivity|];
  let decl := eval vm_compute in (kernel_function id) in
  let code := match decl with Some ?f => f end in
  let Decl := fresh "Decl" in let Entry := fresh "Entry" in
  assert (Decl : kernel_function id = Some code) by (vm_compute; reflexivity);
  lazymatch goal with |- passage _ _ (Running (run_entry _ ?args) _ _) _ =>
    pose proof (NativeUnrRunWithin.entered_function id code 0%N args Decl) as Entry;
    cbn [NativeUnrMarks.variant] in Entry; rewrite Entry; clear Decl Entry
  end.

Local Ltac step_control :=
  refine (pass_control _ _ _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].

Definition holds_integer (t : Syntax.ty) :=
  match t with Syntax.TInt _ _ => true | _ => false end.
Lemma test_answer : forall E f M K t k,
  let st := born (accepted_type t) (State M f) in
  passage E [] (Running (Invoke test_integer [RLoc (payload f)] k) K st)
    (Running (k (RVal (VBool (holds_integer t)))) K st).
Proof.
  intros *. enter_member test_integer. first_command. step_control.
  first_command. eapply pass_load.
  - exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome;PField F_node] _).
  - destruct t; reflexivity.
  - destruct t; reflexivity.
  - destruct t.
    all: first_command; step_control; first_command; step_control; apply resting.
Qed.

Definition to_operand a n p f tail :=
  run_statement division_kind None
    (("from",LObj (RClass C_IntType) (at_cell (S f))) :: source_env a n p (at_cell f))
    (SSeq source_operand tail)
    (fun _ => done CNext) (fun u => Leave (Leave (after_conversion n u))).

Definition typed_state M f w s :=
  born (type_value w s) (born (accepted_type (Syntax.TInt w s)) (State M f)).

Lemma read_source_type : forall E a n p tail f M K w s,
  let ty := Syntax.TInt w s in
  let st := born (accepted_type ty) (State M f) in
  passage E [] (Running (source_ready a n p f tail) (Automatic f :: K) st)
    (Running (to_operand a n p f tail) (Automatic (S f) :: Automatic f :: K) (typed_state M f w s)).
Proof.
  intros *. unfold st. cbn [born memory next].
  load_source. load_source. pass_field.
  first_command. eapply pass_peek;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|].
  first_command. enter_member read_integer.
  first_command. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome;PField F_node] _)|reflexivity|reflexivity|].
  pass_field. first_command. step_control.
  first_command. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome;PField F_node;PAlt 0] _)|reflexivity|reflexivity|].
  begin_source. apply resting.
Qed.

Definition first_operand p cl := extend (generation cl) (NativeCxxValue.member p F_arguments) (PIdx 0).
Definition value_site a arg f k := Invoke call_value [RLoc (at_cell a);RLoc arg;RLoc (at_cell (S f))] k.
Definition after_types M f w s := tick (typed_state M f w s).
Definition reading_stack f K := Automatic (S f) :: Automatic f :: K.

Definition operand_tail a n p f tail q :=
  run_statement division_kind None
    (("operand",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) q) ::
     ("from",LObj (RClass C_IntType) (at_cell (S f))) :: source_env a n p (at_cell f))
    tail (fun _ => done CNext) (fun u => Leave (Leave (Leave (after_conversion n u)))).
Definition operand_callback a n p f tail (k : rv -> command) :=
  forall ok v, let result := VExp (RClass C_Expression) (RClass C_CoreError) ok v in
    k (RVal result) = Begin result (operand_tail a n p f tail).

Lemma operand_call : forall E a n p tail f M K w s x cl fields,
  let st := typed_state M f w s in let L := memory st in
  let F := reading_stack f K in
  let args := NativeCxxValue.member p F_arguments in
  fetch L args = Some (VVec (RClass C_Term) [enc_of_term x]) ->
  lookup (root p) L = Some cl -> current p cl = true ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists k, operand_callback a n p f tail k /\ passage E [] (Running (to_operand a n p f tail) F st)
    (Running (value_site a (first_operand p cl) f k) F (after_types M f w s)).
Proof.
  intros * Args AtCell Current Builder.
  assert (Field : NativeCxxValue.path args <> []).
  { unfold args, NativeCxxValue.member. cbn [NativeCxxValue.path]. intros Empty. apply (f_equal (@List.length _)) in Empty.
    rewrite length_app in Empty. cbn [List.length] in Empty. lia. }
  eexists. split.
  2: {
    first_command. apply pass_order; intro digit.
    cbv beta.
    lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
      let head := eval hnf in us in
      let list := lazymatch head with ?x :: ?t1 =>
        let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
      change us with list;
      refine (passage_join E [] _ _ [] _
        (arguments_in_order E F state list [RLoc (first_operand p cl);RLoc (at_cell (S f))] digit _ A fn k) _)
    end.
    - constructor.
      + intro k. remember NativeUnrRun.kernel_marks as marks eqn:Marks.
        assert (Vector : NativeUnrMarks.table_here marks division_scope
          (EMember (EId "primitive" []) "arguments") = false) by (subst; vm_compute; reflexivity).
        first_command. rewrite Vector.
        eapply load_element; [exact Field|exact Args|].
        eapply load_element; [exact Field|exact Args|].
        eapply pass_part; [exact AtCell|exact Current|apply resting].
      + constructor; [intro k; apply resting|constructor].
    - first_command. eapply pass_peek; [exact Builder|reflexivity|apply resting].
  }
  intros ok v. reflexivity.
Qed.

(* An empty error string owns no storage. The rejected conversion can
   therefore return without asking for a second allocation. *)
Definition rejection_cost f err := if owns_storage err then [(S f,0,copy_needs err)] else [].
Definition rejection_clock f err := if owns_storage err then S (S f) else S f.
Definition rejected_type E f err :=
  if owns_storage err then match serve E (S f) 0 (copy_needs err) with
  | Some e => Thrown e
  | None => Normal (rejected err)
  end else Normal (rejected err).

Lemma reject_source : forall E a n p tail f M K err,
  let c := Begin (source_box false err) (source_tail a n p (inspect_source tail)) in
  core_error err ->
  passage E (rejection_cost f err) (Running c K (State M f))
    (ends (return_from_type n) K (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros * (kind & msg & _ & ->).
  begin_source. load_source.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "source" = None)
    by (subst; vm_compute; reflexivity).
  assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "source" []) = false)
    by (subst; vm_compute; reflexivity).
  first_command.
  change (NativeUnrSource.object_class marks division_scope (source_env a n p (at_cell f))
    (EId "source" [])) with (NativeUnrMarks.declared_class marks division_scope "source").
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

Definition integer_failure E f :=
  match serve E (S f) 0 [Text (String.length require_integer)] with
  | Some err => Thrown err
  | None => Normal (rejected (NativeKernelSubtractDiagnostic.malformed require_integer))
  end.

Lemma refuse_other : forall E a n p tail f M K t,
  let c := Begin (accepted_type t) (source_tail a n p (inspect_source tail)) in
  holds_integer t = false ->
  passage E (diagnostic_cost (S f) require_integer) (Running c K (State M f))
    (ends (return_from_type n) K (State M (diagnostic_clock E (S f) require_integer))
      (integer_failure E f)).
Proof.
  intros * Bad.
  destruct (test_call E a n p tail f M K t) as (k & (_ & fail & No & Back) & Run).
  refine (passage_join E [] _ _ _ _ Run _).
  refine (passage_join E [] _ _ _ _ (test_answer E f M (Automatic f :: K) t k) _).
  rewrite Bad,No.
  rewrite <- (app_nil_r (diagnostic_cost (S f) require_integer)).
  refine (passage_join E _ _ _ [] _ (report_passage E require_integer _ (S f) _ fail) _).
  unfold diagnostic_result,integer_failure.
  destruct (serve E (S f) 0 [Text (String.length require_integer)]).
  - apply pass_drop. apply resting.
  - cbn [ends]. rewrite Back. apply pass_leave. apply resting.
Qed.

Lemma conversion_return : forall E a M n ix N r f k K result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  passage E [] (ends (return_from_type n) (conversion_stack n k K)
    (State (memory (conversion_frame a M n ix (S r))) f) result)
    (ends k K (State N f) result).
Proof.
  intros * Low Level Put. destruct result as [v|e].
  2: { exact (conversion_raised _ _ _ _ _ _ _ _ _ _ _ Low Level Put). }
  set (B := (n,index_cell ix) :: M). set (C := (n,index_cell ix) :: N).
  assert (Read : NativeKernelLinear.level_at B a r).
  { unfold NativeKernelLinear.level_at, B.
    rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). exact Level. }
  assert (Saved : assign false B (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some C).
  { eapply NativeCxxLogic.assign_there; [exact (Nat.lt_neq _ _ Low)|exact Put]. }
  cbn [ends]. unfold conversion_stack,short_stack. first_command. step_control. step_control.
  unfold close_scope. refine (passage_join E [] _ _ [] _ (release_fuel E a B (S n) C r f _ _
    ltac:(lia) Read Saved) _).
  step_control. unfold frame_at,C. cbn [born memory next]. apply pass_leave.
  first_command. apply pass_leave. step_control. apply resting.
Qed.

Lemma integer_source : forall E a n p tail f M K fw fs x cl fields,
  let c := Begin (accepted_type (Syntax.TInt fw fs)) (source_tail a n p (inspect_source tail)) in
  let L := memory (typed_state M f fw fs) in
  fetch L (NativeCxxValue.member p F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x]) ->
  lookup (root p) L = Some cl -> current p cl = true ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists k, operand_callback a n p f tail k /\ passage E [] (Running c K (State M f))
    (Running (value_site a (first_operand p cl) f k) (reading_stack f K) (after_types M f fw fs)).
Proof.
  intros * Args AtCell Current Builder.
  destruct (test_call E a n p tail f M K (Syntax.TInt fw fs)) as (call & (Yes & _) & Run).
  destruct (operand_call E a n p tail f M K fw fs x cl fields Args AtCell Current Builder)
    as (k & Callback & Tail).
  exists k. split; [exact Callback|]. refine (passage_join E [] _ _ [] _ Run _).
  refine (passage_join E [] _ _ [] _ (test_answer E f M (Automatic f :: K) (Syntax.TInt fw fs) call) _).
  cbn [holds_integer]. rewrite Yes.
  exact (passage_join E [] _ _ [] _ (read_source_type E a n p tail f M K fw fs) Tail).
Qed.
