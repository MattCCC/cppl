(* The goal remains the same automatic object through evaluation of the
   validator's arguments. Its result has a nested lifetime covering
   the condition and both branches of the if statement. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrMarks NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferEndpoint NativeUnrBufferPermissions NativeUnrBufferStack
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferGuarded NativeUnrBufferDirect
  NativeUnrBufferDistance NativeUnrBufferAccessPrograms NativeUnrBufferAccessPlans
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadAssembly
  NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferAccessPayloadObjects
  NativeUnrBufferAccessPayloadFresh NativeUnrBufferAccessValidation
  NativeUnrBufferDecl NativeUnrBufferAccessSubscript NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn
  NativeUnrBufferAccessCleanup NativeUnrBufferAccessLocals NativeUnrBufferAccessSyntax
  NativeUnrBufferAccessRoles NativeUnrBufferAccessScopes NativeUnrBufferAccessRegions
  NativeUnrBufferAccessStatements NativeUnrBufferAccessInduction NativeUnrBufferAccessContinuation
  NativeUnrBufferAccessSelection NativeUnrBufferAccessFreshFlow NativeUnrBufferAccessGoalValues
  NativeUnrBufferAccessGoalCall.
From CppL Require NativeUnrSource NativeUnrBufferOperandOrigin NativeUnrLibrary NativeUnrRun
  NativeUnrBufferWholeUses NativeUnrBufferAccessArithmetic NativeUnrBufferUpdateDeclaration.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Trace := NativeUnrBufferOperandOrigin.
Module Text := NativeUnrSource.
Module L := NativeUnrLibrary.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module D := NativeUnrBufferUpdateDeclaration.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
#[local] Instance policy : reference_policy := SeparateMembers.

Definition goal_type := TyConst (TyName "Proposition" []).
Definition produced deep := SDecl goal_type (generated_name deep) (IEq (made_expr deep)).
Definition check_generated deep := SDecl TyAuto "well_formed"
  (IEq (validator (generated_args (generated_name deep)))).

Section LocalGoal.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation handles := (bound_result i a n).
Local Abbreviation from_heap := (bound_on i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation ready := (scoped_names z path i a check_scope).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks check_scope).
Local Abbreviation controls kind := (kind_control i a kind).
Local Abbreviation results := (permitted_value i a).

Lemma produced_cell : forall B fs (body : place -> L.prog B) Q,
  results (VObj C_Proposition fs) -> local_data (VObj C_Proposition fs) -> fresh_fields fs ->
  (forall b M, generated_at i a path b M -> from_heap M (body (at_cell b)) Q) ->
  handles (L.with_cell (VObj C_Proposition fs) body) Q.
Proof.
  intros * Value Data Fresh Next K ret Catch ReturnTo Scope s.
  refine (heap_recorded i a n (memory s) K (VObj C_Proposition fs)
    (fun p => body p (fun v => Leave (ret v))) Value _ _ s eq_refl).
  - intros b (t & j & p & Bad & _). discriminate.
  - intros b _ Write (k & J & state & G & sigma & y & BeginAt & Cell).
    apply Next; [|now apply catch_automatic| |exact Scope].
    + split; [exact Write|]. exists fs. split.
      * cbn [lookup]. now rewrite Nat.eqb_refl.
      * split; [|exact (conj Data Fresh)].
        exists J,k,state. split; [exists G,sigma,y; exact BeginAt|exact Cell].
    + intros v P. apply protect_leave. exact (ReturnTo v P).
Qed.

Lemma heap_then_flow : forall kind M p q, from_heap M p (controls kind) ->
  regular q -> handles q (controls kind) ->
  from_heap M (L.then_ p q) (controls kind).
Proof.
  intros * First Scope Next K ret Catch ReturnTo Tail.
  apply First; [exact Catch| |].
  - intros [] H; first [exact (Next K ret Catch ReturnTo Tail)|exact (ReturnTo _ H)].
  - intros []; first [exact (Scope K ret Tail)|apply Tail].
Qed.

Lemma produced_local : forall kind current ns env deep k Q,
  Trace.linear i z path -> ready ns env ->
  input_at i a path (SelectorName (made_source deep)) env ->
  (forall b M t, generated_at i a path b M ->
   let ls := (generated_name deep,LObj t (at_cell b))::env in
   ready (extend_names check_scope (produced deep) ns) ls ->
   from_heap M (k ls) Q) ->
  handles (execute kind current env (produced deep) k) Q.
Proof.
  intros * Linear Env Origin Next. unfold produced.
  rewrite D.declaration_form by (destruct deep; reflexivity).
  unfold D.decl_program.
  assert (Ty : local_type kernel_names check_scope (Text.declared env) goal_type = Some (RClass C_Proposition)) by reflexivity.
  rewrite Ty. cbn [is_reference goal_type Text.init_value].
  pose proof (made_value z path i a n env deep Linear (proj1 Env) Origin) as Make.
  intros K ret Catch ReturnTo Scope. apply Make; [exact Catch|].
  intros r (fs & -> & Value & Data & Fresh).
  eapply produced_cell; [exact Value|exact Data|exact Fresh| |exact Catch|exact ReturnTo|exact Scope].
  intros b M Goal. eapply Next; [exact Goal|].
  eapply local_names; [reflexivity|destruct deep; reflexivity|destruct deep; reflexivity|exact Env| |].
  - apply ObjectCreated; [exact (proj1 Goal)|discriminate].
  - apply locals_cons; [exact (proj1 Env)|exact I|].
    cbn [local_right]. assert (Name : W.named check_scope (generated_name deep) = false)
      by (destruct deep; vm_compute; reflexivity). rewrite Name. exact (proj1 Goal).
Qed.

Lemma checked_local : forall kind current ns env deep k Q b M t,
  fresh_body z path i a n -> ready ns env ->
  assoc (generated_name deep) env = Some (LObj t (at_cell b)) ->
  generated_at i a path b M ->
  has_authority ns "context" = true -> has_authority ns "limits" = true ->
  (forall ls, regular (k ls)) ->
  (forall l, ready (extend_names check_scope (check_generated deep) ns)
    (("well_formed",l)::env) -> handles (k (("well_formed",l)::env)) Q) ->
  from_heap M (execute kind current env (check_generated deep) k) Q.
Proof.
  intros * Fresh Env Local Goal Context Limits Scope Tail K ret Catch ReturnTo Ordinary.
  unfold check_generated. rewrite D.declaration_form by reflexivity.
  pose (ty := declared_type kernel_names kernel_global kernel_tables check_scope
    (Text.declared env) RAny (IEq (validator (generated_args (generated_name deep))))).
  pose (body := fun p => k (("well_formed",LObj ty p)::env)).
  pose (place_result := fun v => Text.with_object kernel_tables marks None RAny v body).
  refine (generated_call z path i a n M K ns env deep b t
    (fun r => L.into kernel_layout RAny r (fun v => place_result v ret))
    Fresh Env Local Goal Context Limits Catch _).
  intros r R. apply (auto_self i a n r R K _ Catch).
  intros v [Good Owner]. unfold place_result.
  eapply recorded_object; [exact Good|intros; apply Scope| |exact Catch|exact ReturnTo|exact Ordinary].
  intros q Write Birth. apply Tail.
  eapply local_names; [reflexivity|reflexivity|reflexivity|exact Env| |].
  - apply ObjectCreated; [exact Write|]. intros _. exists v. exact (conj Owner Birth).
  - apply locals_cons; [exact (proj1 Env)|exact I|].
    cbn [local_right]. assert (Name : W.named check_scope "well_formed" = false)
      by (vm_compute; reflexivity). rewrite Name. exact Write.
Qed.

Variable f : func.
Hypothesis Found : kernel_function 321 = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Hypothesis Calls : nested_calls z path i a n.
Local Abbreviation end_at := (finishes z path i a f n).

Theorem generated_prefix : forall deep ns e yes no rest,
  let h := SelectorName (made_source deep) in
  let before := extend_names (scope_of f) (produced deep) ns in
  let after := extend_names (scope_of f) (check_generated deep) before in
  scope_of f = check_scope ->
  has_authority before "context" = true -> has_authority before "limits" = true ->
  test_at f after e = true -> end_at h after yes -> end_at h after no ->
  end_at h before rest ->
  end_at h ns (SSeq (produced deep) (SSeq (SIf false (check_generated deep) (CExpr e) yes no) rest)).
Proof.
  intros deep ns e yes no rest h before after Here C Lim Good Yes No Tail kind Info cur env Env Origin.
  destruct (region_sequence _ _ _ _ Info) as [_ More].
  destruct (region_sequence _ _ _ _ More) as [Guard Last].
  destruct (branch_regions _ _ _ _ _ _ _ Guard) as (_ & T & E & Y & N).
  unfold inner. cbn [Text.exec_stmt].
  unfold after in *. unfold before in *. rewrite Here in Env,C,Lim,Good |- *.
  eapply produced_local; [exact Linear|exact Env|exact Origin|].
  intros b M t Goal ls New.
  assert (Kept : input_at i a path h ls).
  { apply kept_input; [exact Origin|destruct deep; discriminate]. }
  eapply heap_then_flow.
  - eapply checked_local with (b:=b) (t:=t);
      [exact (generated_validator _ _ _ _ _ Linear NoMap Calls)|exact New|
       unfold ls; cbn [assoc]; now rewrite String.eqb_refl|exact Goal|exact C|exact Lim| |].
    + intro ls'. apply test_scope; [discriminate 1|exact T|apply ordinary_links|]. intros ls'' [|] _; rewrite <- Here.
      * apply (region_scope 321 f Found _ kind Y). intros. apply done_scope.
      * apply (region_scope 321 f Found _ kind N). intros. apply done_scope.
    + intros l Checked.
      pose proof (kept_input _ _ _ _ _ "well_formed" l Kept
        (ltac:(destruct deep; discriminate))) as Source.
      cbn [Text.test]. rewrite <- Here in Checked,Good |- *.
      eapply open_bind; [exact (evaluation_test z path i a 321 f Found Linear NoMap n Calls _ _ _ Checked E Good)|].
      intros r R. eapply open_bind; [now apply A.truth_result|]. intros [|] _.
      * exact (Yes kind Y cur _ Checked Source).
      * exact (No kind N cur _ Checked Source).
  - rewrite <- Here. apply (region_scope 321 f Found _ kind Last). intros. apply done_scope.
  - rewrite <- Here in New |- *. exact (Tail kind Last cur ls New Kept).
Qed.
End LocalGoal.
