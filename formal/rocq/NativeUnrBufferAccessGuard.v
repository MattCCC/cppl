(* Constructors which store references have a small common set of
   initializers. Only the arithmetic builder constructs a nested fuel
   object. The counter guard also executes a conditional decrement. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferAccessNames NativeUnrBufferAccessOperands
  NativeUnrBufferControl NativeUnrBufferAccessFlow NativeUnrBufferAccessCleanup
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeCxxCallPoints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module Survey := NativeUnrMarksSurvey.
Module Args := NativeUnrArgumentPositions.
#[local] Instance policy : reference_policy := SeparateMembers.
Module Fuel := NativeUnrBufferFuel.

Definition guard_test := EId "entered_" [].
Definition counter := EMember (EId "fuel_" []) "remaining_".
Definition decrement := EUn UPreDec counter.
Definition guard_body := SBlock (SIf false SSkip (CExpr guard_test) (SExpr decrement) SSkip).

Fixpoint simple_term nested sc e :=
  match e with
  | EId x _ => negb (W.named sc x)
  | EInt _ _ | EBool _ => true
  | EMember x _ => simple_term nested sc x
  | EBin _ x y => simple_term nested sc x && simple_term nested sc y
  | ECall (EFunction j) [] => nested && Pos.eqb j 20
  | _ => false end.
Definition simple_initializers nested f :=
  let check v := forallb (simple_term nested (scope_of f)) (init_terms v) in
  forallb (fun row => check (snd row)) (fn_inits f) &&
  forallb (fun fld => check (fld_init fld)) (fields_of_class kernel_names (fn_class f)).

Definition stores_references j :=
  existsb (Pos.eqb j) [24%positive;294%positive;314%positive;434%positive].

Lemma reference_entries : forall j, stores_references j = true ->
  exists f s, kernel_function j = Some f /\ fn_body f = Some s /\ initializing f = true /\
    String.eqb (fn_class f) "" || fn_static f = false /\ W.plan j = None /\
    List.length (fn_defaults f) = List.length (fn_params f) /\ simple_initializers true f = true /\
    (s = SBlock SSkip \/ (s = guard_body /\ scope_of f = Fuel.fuel_scope /\
      map par_name (fn_params f) = ["fuel"])).
Proof.
  intros j Sites. unfold stores_references in Sites.
  apply existsb_exists in Sites as (k & InK & Eq). apply Pos.eqb_eq in Eq. subst j.
  destruct InK as [<-|[<-|[<-|[<-|[]]]]].
  all: match goal with
    | |- exists f _, kernel_function ?j = Some _ /\ _ =>
      let prog := eval vm_compute in (kernel_function j) in
      let code := match prog with Some ?f => f end in
      exists code; eexists; split; [vm_compute; reflexivity|];
      repeat (apply conj); first [reflexivity|left; reflexivity|right; repeat split; reflexivity]
    end.
Qed.

Section Guard.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation body_run :=
  (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation flow := (fun p => checked p (allowed_control i a)).

Lemma located_field : forall p reference f, writes p ->
  runs (Text.field_access reference f (RLoc p)) (fun r => exists q, r = RLoc q /\ writes q).
Proof.
  intros p [|] f Right.
  - eapply bind_result; [apply peek_result, writable_read, writable_field; exact Right|].
    intros v V. apply done_result.
    pose proof (reference_target i a _ _ V (writable_field i a p f Right)) as Target.
    destruct v; eexists; split; first [reflexivity|exact Target].
  - apply done_result. eexists. split; [reflexivity|now apply writable_field].
Qed.

Definition guard_env l p : links := ("fuel",l)::receiver_env p.
Lemma counter_target : forall l p, writes p ->
  runs (evaluated Fuel.fuel_scope (guard_env l p) counter) mutable.
Proof.
  intros * Right. unfold evaluated, counter. cbn [Text.eval].
  eapply bind_result with (P:=fun r => exists q, r = RLoc q /\ writes q).
  - change (runs (Text.field_access true 105%positive (RLoc p)) (fun r => exists q, r = RLoc q /\ writes q)).
    now apply located_field.
  - intros r (q & -> & Wq).
    change (runs (Text.field_access false 104%positive (RLoc q)) mutable).
    eapply widen_result; [apply located_field; exact Wq|].
    intros u (t & -> & Wt) x Eq. injection Eq as <-. exact Wt.
Qed.

Lemma guard_result : forall p env, writes p -> named Fuel.fuel_scope env ->
  binds_names ["fuel"] (receiver_env p) env ->
  checked (body_run Fuel.fuel_scope (ByValue RUnit) guard_body env) gives.
Proof.
  intros * Right Env Bound.
  assert (Down : runs (evaluated Fuel.fuel_scope env decrement) gives).
  { unfold decrement. apply A.unary_expression_result; [discriminate|].
    inversion Bound as [|? ? ? l ? Obj Remaining]; subst. inversion Remaining; subst.
    exact (counter_target _ _ Right). }
  assert (Test : runs (evaluated Fuel.fuel_scope env guard_test) gives).
  { apply identifier_result; [exact (proj1 Env)|reflexivity]. }
  apply body_flow. unfold guard_body. cbn [Text.exec_stmt Text.test].
  apply then_flow; [|apply done_scope|apply control_done; exact I].
  apply then_flow; [|apply done_scope|apply control_done; exact I].
  eapply open_bind; [exact Test|]. intros r R.
  eapply open_bind; [apply A.truth_result; exact R|]. intros [|] _.
  - eapply open_bind; [exact Down|intros; apply control_done; exact I].
  - apply control_done. exact I.
Qed.

Lemma simple_result : forall nested sc env e,
  locals z i a sc env -> (nested = true -> runs (Text.call 20 []) gives) ->
  simple_term nested sc e = true -> runs (evaluated sc env e) gives.
Proof.
  intros nested sc env e Env FuelOK. induction e; cbn [simple_term]; intro Test; try discriminate Test.
  - apply integer_expression.
  - apply done_result, O.every_leaf; [reflexivity|exact I].
  - apply identifier_result; [exact Env|now apply negb_true_iff].
  - apply member_expression. exact (IHe Test).
  - destruct e; try discriminate Test. match goal with es : list expr |- _ => destruct es; [|discriminate Test] end.
    apply andb_prop in Test as [Nest Eq]. apply Pos.eqb_eq in Eq. rewrite Eq.
    exact (FuelOK Nest).
  - apply andb_prop in Test as [Left Right]. apply A.binary_expression_result; [exact (IHe1 Left)|exact (IHe2 Right)].
Qed.

Lemma simple_ready : forall nested f s,
  (nested = true -> runs (Text.call 20 []) gives) ->
  simple_initializers nested f = true ->
  (s = SBlock SSkip \/ (s = guard_body /\ scope_of f = Fuel.fuel_scope /\
    map par_name (fn_params f) = ["fuel"])) -> ready_constructor z i a n f s.
Proof.
  intros * Available Init Source p env This Names Bind Fields. apply andb_prop in Init as [Ins Ds].
  split.
  - split.
    + intros x v e Here Term. eapply simple_result; [exact (proj1 Names)|exact Available|].
      exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Ins (x,v) Here) e Term).
    + intros fld e Here Term. eapply simple_result; [apply locals_empty|exact Available|].
      exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Ds _ Here) e Term).
  - destruct Source as [->|(-> & Sc & Params)].
    + apply body_flow. exact (control_done i a n CNext I).
    + rewrite Sc in Names |- *. rewrite Params in Bind. exact (guard_result _ _ This Names Bind).
Qed.
End Guard.

Local Abbreviation run_entry :=
  (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks).

(* Elaboration resolves max_depth from the class scope when no
   argument was written. It is not a bound on the prefix induction. *)
Definition max_depth_value := RVal (VInt (KU 32) 4096).
Lemma fuel_default : exists f, kernel_function 20 = Some f /\
  fn_body f = Some (SBlock SSkip) /\ initializing f = true /\
  String.eqb (fn_class f) "" || fn_static f = false /\
  simple_initializers false f = true /\
  fn_params f = [Param (TyName "std::uint32_t" []) "limit"] /\
  List.length (fn_defaults f) = 1 /\
  run_entry 0%N f [] = run_entry 0%N f [max_depth_value].
Proof.
  let prog := eval vm_compute in (kernel_function 20) in
  let code := match prog with Some ?f => f end in
  exists code; split; [vm_compute; reflexivity|]. repeat split; reflexivity.
Qed.

Section Calls.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance inside_call : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).

Lemma checked_entry : forall j f args code,
  kernel_function j = Some f -> checked (run_entry code f args) gives ->
  runs (Text.call (variant (mk_limit marks) j code) args) gives.
Proof.
  intros * Found Entry K k Catch Next. apply protect_call. intros m Less.
  eapply protect_fewer; [exact (Nat.lt_le_incl _ _ Less)|].
  rewrite NativeUnrCalls.same_entered, (NativeUnrRunWithin.entered_function _ _ _ _ Found).
  apply Entry; [now apply catch_caller| |intro; exact I].
  intros r Good. apply protect_return. now apply Next.
Qed.

Lemma default_fuel_result : runs (Text.call 20 []) gives.
Proof.
  destruct fuel_default as (f & Found & Body & Ctor & Class & Init & Params & Count & Eq).
  apply (checked_entry 20 f [] 0%N Found). rewrite Eq.
  eapply construct_entry; [exact Found|exact Body|exact Ctor|exact Class|reflexivity| | |].
  - now rewrite Count.
  - rewrite Params. constructor; [|constructor]. split.
    + apply O.every_leaf; [reflexivity|exact I].
    + intros. discriminate.
  - apply (simple_ready z i a n false); [discriminate|exact Init|now left].
Qed.

Theorem stored_constructor : forall j f code rs,
  stores_references j = true -> kernel_function j = Some f ->
  Forall2 (supplied_parameter i a referenced_name) (fn_params f) rs ->
  runs (Text.call (variant (mk_limit marks) j code) rs) gives.
Proof.
  intros * Site Found Args.
  destruct (reference_entries _ Site) as (g & s & Lookup & Body & Ctor & Class & No & Len & Init & Form).
  rewrite Found in Lookup. injection Lookup as <-.
  apply (checked_entry j f rs code Found).
  eapply construct_entry; [exact Found|exact Body|exact Ctor|exact Class|exact No| |exact Args|].
  - rewrite Len. symmetry. exact (NativeCxxCallPoints.pairs_length _ _ _ _ _ Args).
  - apply (simple_ready z i a n true); [intros _; exact default_fuel_result|exact Init|exact Form].
Qed.
End Calls.
