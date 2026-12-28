(* The only direct, nonrecursive caller passes the public proof
   parameter. A class reference either keeps the actual place or
   points at the automatic created from a by-value argument. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrArgumentPositions
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferDispatch
  NativeUnrBufferPremiseText NativeUnrBufferBindings NativeUnrBufferControl
  NativeUnrBufferExpressions NativeUnrBufferStatements NativeUnrBufferOperands.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrMarksSurvey
  NativeUnrBufferSelector NativeUnrBufferDirect NativeKernelGuardEntry NativeKernelGuardWalks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Selection := NativeUnrBufferSelector.AtSelection.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Local Abbreviation outer := NativeKernelGuardWalks.check_block.
Local Abbreviation catches_at_public := NativeKernelGuardEntry.check_handlers.
Local Abbreviation public_kind := NativeKernelGuardEntry.check_kind.
Definition part n := Selection.head_stmt (Selection.pick_after n outer).
Definition after_call := Eval vm_compute in Selection.pick_after 7 outer.
Definition actuals := [EId "context" []; EId "locals" []; EId "assumptions" []; EId "proposition" [];
  EId "proof" []; EId "limits" []; EInt 0 SufNone].
Definition rejected := SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
  [ECall (EMember (EId "checked" []) "error") []]))).
Definition public_if := SIf false (SDecl TyAuto "checked" (IEq (ECall (EFunction 321) actuals)))
  (CExpr (EUn UNot (EId "checked" []))) rejected SSkip.
Lemma public_partition : outer = SSeq (part 0) (SSeq (part 1) (SSeq
  (SDecl (TyName "FrameBuffer" [TyName "Type" []]) "locals" INone)
  (SSeq (part 3) (SSeq (part 4) (SSeq
  (SDecl (TyName "FrameBuffer" [TyName "Assumption" []]) "assumptions" INone)
  (SSeq public_if after_call)))))).
Proof. vm_compute. reflexivity. Qed.

Section Public.
Variables (seen : config -> Prop) (public : rv -> Prop).
Variable guard : requirement.
Local Instance focus : traversal := TraceAt seen public guard.
Local Instance record : monitor := BeforeEvidence.
Local Abbreviation run :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks check_scope public_kind).
Definition plain s := unmarked_locals s && instructions s.
Definition keeps_env s :=
  match s with SIf _ _ _ _ _ | SBlock _ | SExpr _ => true | _ => false end.
Definition checked_parts := forallb (fun n => plain (part n) && keeps_env (part n)) [0;1;3;4].
Lemma static : checked_parts = true /\ plain after_call = true /\ plain rejected = true /\
  forallb (fun h => plain (snd h)) catches_at_public = true /\
  forallb numbers actuals = true /\ numbers (EUn UNot (EId "checked" [])) = true.
Proof. unfold checked_parts, plain, focus. destruct guard; vm_compute; repeat split; reflexivity. Qed.

Lemma plain_text : forall s, plain s = true -> executes check_scope (stmt_binders s) s.
Proof.
  intros s Test. apply andb_prop in Test as [Local _]. apply statements_scope; [discriminate 1|].
  intros x t n types InScope Class.
  pose proof (proj1 (forallb_forall _ _) Local (x,t) InScope) as L.
  cbn [snd] in L. rewrite Class in L. discriminate.
Qed.

Lemma plain_run : forall s current env, plain s = true -> linked env ->
  respects (run current env s (fun _ => L.done CNext)).
Proof.
  intros * Test Env.
  apply (plain_text s Test (incl_refl _) (proj2 (andb_prop _ _ Test))); [exact Env|intros; apply done_scope].
Qed.

Lemma kept_sequence : forall s tail env k, plain s && keeps_env s = true ->
  linked env -> respects (run None env tail k) -> respects (run None env (SSeq s tail) k).
Proof.
  intros * Test Names Rest. apply andb_prop in Test as [Pass Keep].
  pose proof (plain_text s Pass (incl_refl _) (proj2 (andb_prop _ _ Pass))) as Go.
  destruct s; try discriminate Keep.
  all: exact (Go public_kind None env (fun _ => run None env tail k) Names (fun _ _ => Rest)).
Qed.

Lemma public_operand : forall env p es, List.length es = 7 -> nth_error es 4 = Some (EId "proof" []) ->
  forallb numbers es = true -> linked env -> source_binding env "proof" p -> public (RLoc p) ->
  respects (evaluated check_scope env (ECall (EFunction 321) es)).
Proof.
  intros * Size Fifth Test Names Bound ProofAt K k Ret.
  pose proof (@at_env focus record check_scope env _ ltac:(discriminate 1) Names (list_scope_checked _ Test)) as Values.
  unfold evaluated. cbn [Text.eval].
  apply (source_unit_position _ _ _ _ _ (scoped K closed) 4 public _ _ _ _ _ _
    I (fun _ H => H) (fun _ H => H)).
  - intros j r h Next. refine (passing_scope _ _ _ _ _ K h Next). first [exact I|intro; discriminate].
  - intro Full. rewrite (kept_roles _ _ _ _ Full).
    exact (proof_kept _ es _ Size Fifth (fun _ E => ltac:(discriminate E))).
  - intros e Here h Next. exact (proj1 (Forall_forall _ _) Values e Here _ h Next).
  - intros e Hit h Next. rewrite Fifth in Hit. injection Hit as <-.
    rewrite (NativeUnrBufferDirect.eval_bound check_scope env "proof" p eq_refl Bound).
    exact (Next _ ProofAt).
  - intros rs Len Result. apply recursive_invoke; [|exact Ret].
    rewrite Size in Result. destruct guard; intros Full r Here; left; exact (Result Full _ Here).
Qed.

Lemma public_branch : forall env p k, linked env -> source_binding env "proof" p -> public (RLoc p) ->
  respects (k env) -> respects (run None env public_if k).
Proof.
  intros * Names Bound ProofAt Rest.
  destruct static as [_ [_ [Reject [_ [Args Test]]]]].
  unfold public_if. cbn [Text.exec_stmt].
  apply then_scope; [|exact Rest].
  cbn [is_reference].
  destruct (local_type kernel_names check_scope (Text.declared env) TyAuto) as [t|]; [|apply fault_scope].
  apply bind_scope.
  - cbn [Text.init_value]. apply bind_scope; [|apply into_scope].
    exact (public_operand env p actuals eq_refl eq_refl Args Names Bound ProofAt).
  - intro v. apply plain_object. intro a. apply test_scope; [discriminate 1|exact Test|apply linked_cons; [exact Names|exact I]|].
    intros ls [|] L; [apply plain_run; [exact Reject|exact L]|apply done_scope].
Qed.

Lemma public_buffer : forall env p x name c k,
  linked env -> source_binding env "proof" p -> String.eqb "proof" x = false ->
  local_type kernel_names check_scope (Text.declared env)
    (TyName "FrameBuffer" [TyName name []]) = Some (RVec (RClass c)) ->
  (forall ls, linked ls -> source_binding ls "proof" p -> respects (k ls)) ->
  respects (run None env (SDecl (TyName "FrameBuffer" [TyName name []]) x INone) k).
Proof.
  intros * Names Bind Other Ty Follow K ret Done.
  assert (Mark : named_class (mk_classes marks)
    (TyName "FrameBuffer" [TyName name []]) = Some "FrameBuffer") by (vm_compute; reflexivity).
  rewrite (NativeUnrMarksSurvey.declaration_text kernel_names kernel_global kernel_layout kernel_tables marks check_scope env public_kind None _ x INone _ _ k ret
    Mark eq_refl (or_introl eq_refl) Ty).
  refine (@object_case focus record control c
    (fun p => k ((x,LObj (RVec (RClass c)) p)::env)) eq_refl _ K ret Done).
  intros a K' ret' Next _. apply Follow; [apply linked_cons; [exact Names|exact I]| |exact Next].
  unfold source_binding. cbn [assoc]. rewrite Other. exact Bind.
Qed.

Lemma first_step : forall env s tail k,
  respects (run None env s (fun ls => run None ls tail k)) ->
  respects (run None env (SSeq s tail) k).
Proof. intros * H. exact H. Qed.

Lemma buffer_sequence : forall env p x name c tail k,
  linked env -> source_binding env "proof" p -> String.eqb "proof" x = false ->
  local_type kernel_names check_scope (Text.declared env)
    (TyName "FrameBuffer" [TyName name []]) = Some (RVec (RClass c)) ->
  (forall ls, linked ls -> source_binding ls "proof" p -> respects (run None ls tail k)) ->
  respects (run None env (SSeq (SDecl (TyName "FrameBuffer" [TyName name []]) x INone) tail) k).
Proof.
  intros * Names Bind Other Ty Follow.
  apply first_step. exact (public_buffer env p x name c (fun ls => run None ls tail k) Names Bind Other Ty Follow).
Qed.

Lemma public_sequence : forall env p, linked env -> source_binding env "proof" p -> public (RLoc p) ->
  respects (run None env outer (fun _ => L.done CNext)).
Proof.
  intros * Names Bind ProofAt. rewrite public_partition.
  destruct static as [Tests [Tail _]]. pose proof (proj1 (forallb_forall _ _) Tests) as Safe.
  apply kept_sequence; [apply Safe; now left|exact Names|].
  apply kept_sequence; [apply Safe; now right; left|exact Names|].
  apply (buffer_sequence _ p _ _ C_Type); [exact Names|exact Bind|reflexivity|reflexivity|].
  intros env1 E1 B1.
  apply kept_sequence; [apply Safe; now right; right; left|exact E1|].
  apply kept_sequence; [apply Safe; now right; right; right; left|exact E1|].
  apply (buffer_sequence _ p _ _ 82%positive); [exact E1|exact B1|reflexivity|reflexivity|].
  intros env2 E2 B2.
  apply first_step. exact (public_branch env2 p (fun ls => run None ls after_call (fun _ => L.done CNext))
    E2 B2 ProofAt (plain_run _ _ _ Tail E2)).
Qed.

Lemma public_result : forall env p, linked env -> source_binding env "proof" p -> public (RLoc p) ->
  respects (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    check_scope public_kind (STry (SBlock outer) catches_at_public) env).
Proof.
  intros * Names Bind ProofAt. unfold Text.body_in. apply bind_scope; [|apply result_scope].
  destruct static as [_ [_ [_ [Catch _]]]].
  pose proof (public_sequence env p Names Bind ProofAt) as Ready.
  revert Catch Ready. generalize catches_at_public as hs. generalize outer as s.
  intros s hs Catch Ready. cbn [Text.exec_stmt].
  apply then_scope; [|apply done_scope]. apply handlers_scope.
  - apply then_scope; [exact Ready|apply done_scope].
  - intro ex. revert Catch.
    induction hs as [|[t a] hs IH]; [intros _ q; discriminate|].
    cbn [forallb Text.handler snd]. intros Pass. apply andb_prop in Pass as [Test More].
    destruct (catches t ex); [|exact (IH More)].
    intros q Eq. injection Eq as <-. exact (plain_run _ _ _ Test Names).
Qed.

End Public.
