(* Materialize constructor storage, bind the actual formals, install the
   members in declaration order, and return a value after the body exits. *)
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
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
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

Definition shell c fs := VObj c (map (fun fld =>
  (match intern kernel_names (fld_name fld) with Some s => s | None => 1%positive end, VMoved)) fs).
Definition receiver_env p : links := [("this", LRef RAny p)].
Definition initializing f := String.eqb (fn_name f) (fn_class f ++ "::constructor")%string.
Local Abbreviation init_run :=
  (Text.init_members kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation prepare := (Text.bind_params kernel_names kernel_layout marks).
Local Abbreviation body_run :=
  (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation entry :=
  (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks).

Section Construct.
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

Lemma shell_result : forall c fs, results (shell c fs).
Proof.
  intros. apply O.every_obj; apply Forall_forall;
    intros pair Inside; apply in_map_iff in Inside as [fld [<- _]].
  - intros _. reflexivity.
  - apply O.every_leaf; [reflexivity|exact I].
Qed.

Lemma this_parameters : forall sc p, writes p -> named sc (receiver_env p).
Proof.
  intros * Right. apply add_parameter; [apply parameters_empty|exact I|].
  cbn [local_right]. destruct (W.named sc "this") eqn:M; [|now apply writable_read].
  destruct (W.direct_name sc (EId "this" []) M) as (x & Eq & _ & Names & _).
  injection Eq as <-. destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate.
Qed.

Definition constructed_in f s p env :=
  L.sequel (init_run (scope_of f) env p (fn_inits f) (fields_of_class kernel_names (fn_class f)))
    (fun _ => L.sequel (body_run (scope_of f) (ByValue RUnit) s env)
      (fun _ => L.sequel (L.peek p) (fun v => L.done (RVal v)))).

Lemma constructed_scope_at : forall j f s b env,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true ->
  @linked stack_only unobserved env -> regular (constructed_in f s (at_cell b) env).
Proof.
  intros * Found Source Ctor Links.
  pose proof (@pieces_from_body stack_only unobserved j f Found ltac:(discriminate 1)
    (fun s => @all_bodies stack_only unobserved j f s Found)) as Pieces.
  unfold pieces in Pieces. rewrite Source in Pieces. destruct Pieces as [_ [Block Init]].
  unfold constructed_in. apply bind_scope; [apply Init; [exact Ctor|split; [exact I|reflexivity]|exact Links]|].
  intro. apply bind_scope; [apply body_scope; assumption|].
  intro. apply bind_scope; [apply peek_scope|intro; apply done_scope].
Qed.

Definition constructor_terms f env :=
  (forall x v e, In (x,v) (fn_inits f) -> In e (init_terms v) ->
    runs (evaluated (scope_of f) env e) gives) /\
  (forall fld e, In fld (fields_of_class kernel_names (fn_class f)) ->
    In e (init_terms (fld_init fld)) -> runs (evaluated (scope_of f) [] e) gives).

Lemma constructed_in_result : forall j f s p env,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true -> writes p ->
  installed i a referenced_name (fn_params f) (receiver_env p) env ->
  constructor_terms f env ->
  checked (body_run (scope_of f) (ByValue RUnit) s env) gives ->
  checked (constructed_in f s p env) gives.
Proof.
  intros * Found Source Ctor This Fields [Init Defaults] Body.
  unfold constructed_in. eapply open_bind.
  - eapply fields_result; [exact Found|exact Source|exact Ctor|apply incl_refl|exact This| |exact Init|exact Defaults].
    intros. apply Fields; [assumption|now left].
  - intros _ _. eapply scoped_bind; [exact Body| |].
    + intro. apply bind_scope; [apply peek_scope|intro; apply done_scope].
    + intros. apply unbound_result. eapply bind_result.
      * apply peek_result. now apply writable_read.
      * intros. now apply done_result.
Qed.

Definition ready_with needs f s := forall p env, writes p ->
  named (scope_of f) env -> binds_names (map par_name (fn_params f)) (receiver_env p) env ->
  installed i a needs (fn_params f) (receiver_env p) env ->
  constructor_terms f env /\ checked (body_run (scope_of f) (ByValue RUnit) s env) gives.

Lemma build_with : forall needs j f s args c,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true ->
  W.plan j = None -> Forall2 (supplied_parameter i a needs) (fn_params f) args ->
  (forall x, referenced_name x = true -> needs x = true) ->
  ready_with needs f s ->
  checked (L.with_cell (shell c (fields_of_class kernel_names (fn_class f)))
    (fun p => prepare (scope_of f) (fn_params f) args (receiver_env p) (constructed_in f s p))) gives.
Proof.
  intros * Found Source Ctor Unmarked Args Select Ready K k Catch Next Tail.
  apply protect_ordinary; [apply shell_result|intros b (cl & j' & ret & Eq & _); discriminate Eq|].
  intros b This.
  pose proof (proj1 (proj2 (proj2 (W.function_uses _ _ Found)))) as Plain.
  unfold W.signature in Plain. rewrite Unmarked in Plain.
  apply (parameter_result z i a n _ _ _ _ _ _ _ gives Args Plain
    (formal_names _ _ Found) (this_parameters _ _ This)).
  - intros. eapply constructed_scope_at; eassumption.
  - intros ls Env Fields Names.
    destruct (Ready _ _ This Env Names Fields) as [Terms Body].
    refine (constructed_in_result _ _ _ _ _ Found Source Ctor This _ Terms Body).
    intros x Need. apply Fields. now apply Select.
  - now apply catch_automatic.
  - intros v Good. apply protect_leave. exact (Next v Good).
  - exact Tail.
Qed.

Definition ready_constructor := ready_with referenced_name.

Lemma build_storage : forall j f s args c,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true ->
  W.plan j = None -> Forall2 (supplied_parameter i a referenced_name) (fn_params f) args ->
  ready_constructor f s ->
  checked (L.with_cell (shell c (fields_of_class kernel_names (fn_class f)))
    (fun p => prepare (scope_of f) (fn_params f) args (receiver_env p) (constructed_in f s p))) gives.
Proof.
  intros * Found Source Ctor Unmarked Args Ready.
  exact (build_with _ _ _ _ _ _ Found Source Ctor Unmarked Args (fun _ H => H) Ready).
Qed.

Lemma noexcept_result : forall B (flag : bool) (p : L.prog B) Q, checked p Q ->
  checked (if flag then L.quiet p else p) Q.
Proof.
  intros B [] p Q Body; [|exact Body]. intros K k Catch Next Tail. apply protect_enter, Body.
  - apply catch_noexcept.
  - intros v Good. apply protect_leave. exact (Next v Good).
  - exact Tail.
Qed.

Theorem construct_with : forall needs j f s code args,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true ->
  String.eqb (fn_class f) "" || fn_static f = false -> W.plan j = None ->
  List.length args = List.length (fn_defaults f) ->
  Forall2 (supplied_parameter i a needs) (fn_params f) args ->
  (forall x, referenced_name x = true -> needs x = true) ->
  ready_with needs f s ->
  checked (entry code f args) gives.
Proof.
  intros * Found Source Ctor Class Unmarked Len Args Select Ready.
  unfold Text.run_function. rewrite Source.
  destruct (kind_of _ _ _); [|apply unbound_result, fault_result].
  apply noexcept_result. unfold initializing in Ctor. rewrite Class,Ctor.
  destruct (intern _ _) as [c|]; [|apply unbound_result, fault_result].
  rewrite W.supplied_args by exact Len. exact (build_with needs j f s args c Found Source Ctor Unmarked Args Select Ready).
Qed.

Theorem construct_entry : forall j f s code args,
  kernel_function j = Some f -> fn_body f = Some s -> initializing f = true ->
  String.eqb (fn_class f) "" || fn_static f = false -> W.plan j = None ->
  List.length args = List.length (fn_defaults f) ->
  Forall2 (supplied_parameter i a referenced_name) (fn_params f) args ->
  ready_constructor f s ->
  checked (entry code f args) gives.
Proof.
  intros * Found Source Ctor Class Unmarked Len Args Ready.
  exact (construct_with _ _ _ _ _ _ Found Source Ctor Class Unmarked Len Args (fun _ H => H) Ready).
Qed.
End Construct.
