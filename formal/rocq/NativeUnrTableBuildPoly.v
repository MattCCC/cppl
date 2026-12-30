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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Definition polynomial_read := ECall (EFunction 310)
  [EUn UDeref (EId "normalized" []);EId "type" [];EId "limits_" []].
Definition polynomial_tail := Eval vm_compute in match cache_tail with
  | SSeq _ body => body | _ => SSkip end.
Definition polynomial_type env :=
  declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RAny (IEq polynomial_read).
Definition polynomial_after env ret result :=
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun p => run_statement subtract_kind None (("read",LObj (polynomial_type env) p)::env)
                  polynomial_tail (fun _ => done CNext)) ret).
Definition polynomial_args f g w s p := [RLoc (extend g (at_cell f) PSome); RVal (type_value w s); RLoc p].
Definition polynomial_call a term ty n f key g p w s :=
  Invoke 310 (polynomial_args f g w s p)
    (polynomial_after (prepared_env a term ty n f key) (prepared_exit n)).
Definition value_miss a term ty n f key :=
  cache_missing (prepared_env a term ty n f key) (prepared_exit n).

Lemma enter_polynomial : forall E M c a term ty n f key K g p v w s,
  fetch M ty = Some (type_value w s) ->
  lookup f M = Some (Cell g (norm_value v)) ->
  fetch M (NativeCxxValue.member (at_cell a) F_limits_) = Some (VRef p) ->
  passage E [] (Running (value_miss a term ty n f key) K (State M c))
    (Running (polynomial_call a term ty n f key g p w s) K (State M (S c))).
Proof.
  intros * Ty Norm Limit.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Norm) as Read.
  expose_source. apply pass_order. intro u.
  eapply NativeUnrTablePathConvertScope.arguments_in_order with (rs:=polynomial_args f g w s p).
  constructor.
  - intro h. expose_source.
    do 2 (eapply pass_load; [exact Read|reflexivity|reflexivity|expose_source]).
    eapply pass_part; [exact Norm|reflexivity|apply resting].
  - constructor.
    + intro h. expose_source. eapply pass_load; [exact Ty|reflexivity|reflexivity|apply resting].
    + constructor; [|constructor]. intro h. expose_source.
      eapply pass_peek; [exact Limit|reflexivity|apply resting].
Qed.

Definition polynomial_reply w s v result :=
  match result with
  | Normal r => expects (RClass NativeKernelLinear.C_Polynomial) (NativeKernelLinear.enc_polynomial w s)
       (fun q => Syntax.int_ty_ok w s = true /\ q = Normalize.read w s v /\
         NativeKernelLinear.polynomial_fits w s q) r
  | Thrown e => NativeCxxLogic.only_allocation e
  end.

(* The inputs are the normalized term's actual subobject, the by-value
   copy of IntType and the CoreLimits reference stored by the builder. *)
Lemma polynomial_report : forall E M c a term ty n f key K v w s ds limits G r St,
  NativeCxxLogic.below c M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w ->
  exists g p d result,
    (forall H, passage H [] (Running (value_miss a term ty n f key) K (State M c))
       (Running (polynomial_call a term ty n f key g p w s) K (State M (S c)))) /\
    S c <= d /\ polynomial_reply w s v result /\
    reports E (Invoke 310 (polynomial_args f g w s p)) (State M (S c)) (charged E result) (State M d) result.
Proof.
  intros * Below Model Norm Fit Ty Width.
  pose proof Model as (gen & ob & pc & p & lv & rev & q & first & t & before & tail &
    Lookup & Obj & _ & _ & _ & _ & Read & Limits & _).
  destruct Obj as (hints & vt & xt & dt & rt & _ & -> & _).
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lookup) as Fetch.
  pose proof (NativeCxxLogic.fetch_member _ _ F_limits_ _ (VRef p) Fetch eq_refl) as Limit.
  unfold fetch in Norm. cbn [root at_cell] in Norm.
  destruct (lookup f M) as [[g b]|] eqn:Place; [|discriminate Norm]. injection Norm as ->.
  assert (Input : fetch M (extend g (at_cell f) PSome) = Some (enc_of_term v)).
  { unfold fetch. change (root _) with f. rewrite Place.
    cbn [current version extend is_dynamic at_cell generation]. now rewrite Nat.eqb_refl. }
  exists g,p.
  pose proof (NativeKernelLinearValue.polynomial_at NativeKernelPolynomial.polynomial_refines_proof
    (NativeUnrRun.choosing_as E) (RLoc (extend g (at_cell f) PSome)) (RVal (type_value w s)) p
    v w s limits M (S c) (NativeCxxLogic.below_later _ (S c) _ Below (Nat.le_succ_diag_r _))
    Input Fit eq_refl Width Limits Read) as Method.
  destruct Method as ([[L d] y|[L d] e| |] & (depth & Stop) & Post); try contradiction.
  all: destruct Post as (Eq & Later & Good); change (L = M) in Eq; subst L.
  1: exists d,(Normal y). 2: exists d,(Thrown e).
  all: split; [intros H; exact (enter_polynomial _ _ _ _ _ _ _ _ _ _ g p v w s Ty Place Limit)|].
  all: split; [exact Later|]. all: split; [exact Good|]. all: eapply evaluated_report; exact (Stop depth (le_n depth)).
Qed.

Definition polynomial_error err :=
  RVal (VExp (RClass NativeKernelLinear.C_Polynomial) (RClass C_CoreError) false err).
Lemma polynomial_rejected : forall E M n a term ty f key err d K,
  core_error err ->
  passage E (copy_request err (S d))
    (Running (polynomial_after (prepared_env a term ty n f key) (prepared_exit n)
       (polynomial_error err)) K (State M d))
    (ends (fun v => prepared_exit n (CReturn v)) K (State M (after err (S d))) (rejected_answer E d err)).
Proof.
  intros * (k & s & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind k);(F_detail,VStr s)]).
  unfold polynomial_error. forward_error "read" err s.
Qed.

Definition expression_cases := Eval vm_compute in match polynomial_tail with
  | SSeq _ (SSeq _ body) => body | _ => SSkip end.
Definition expression_names env d :=
  ("expression", LObj (RClass C_Expression) (at_cell (S d)))::
  ("read", LObj (polynomial_type env) (at_cell d))::env.
Definition expression_body env ret d :=
  run_statement subtract_kind None (expression_names env d) expression_cases
    (fun _ => done CNext) (fun u => Leave (Leave (ret u))).
Definition expression_cells M d w s poly g rs z :=
  (S d,Cell g (enc_expression rs z))::(d,Cell 0 (NativeUnrTablePathValue.read_object w s poly))::M.
Definition expression_stack (d : nat) K := Automatic (S d) :: Automatic d :: K.

Lemma polynomial_declaration : forall E M n a term ty f key d K w s poly,
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let value := NativeUnrTablePathValue.read_object w s poly in
  exists k,
    passage E [] (Running (polynomial_after env ret (RVal value)) K (State M d))
      (Running (Begin (enc_expression [] 0) k) (Automatic d :: K) (born value (State M d))) /\
    k (at_cell (S d)) = expression_body env ret d.
Proof.
  intros. eexists. split.
  - expose_source. apply pass_begin. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply resting.
  - reflexivity.
Qed.

Lemma polynomial_ready : forall E M n a term ty f key d K w s poly,
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  passage E []
    (Running (polynomial_after env ret (RVal (NativeUnrTablePathValue.read_object w s poly))) K (State M d))
    (Running (expression_body env ret d) (expression_stack d K)
      (State (expression_cells M d w s poly 0 [] 0) (S (S d)))).
Proof.
  intros. destruct (polynomial_declaration E M n a term ty f key d K w s poly) as (k & Start & Bind).
  refine (passage_join _ [] _ _ [] _ Start _). apply pass_begin.
  cbn [next born]. rewrite Bind. apply resting.
Qed.
