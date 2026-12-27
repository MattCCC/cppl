(* A reference member is initialized from a named argument of the
   actual constructor. Follow that argument through all later parameter
   bindings before allowing the reference into the new object. *)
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
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel.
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

Definition referenced_name x := member_of x ["fuel";"steps";"system";"limits";"context"].
Definition captured_member f fld :=
  if is_reference (fld_type fld) then
    match assoc (fld_name fld) (fn_inits f) with
    | Some (IParen [EId x []]) =>
      negb (String.eqb x "std::is_same_v") && referenced_name x &&
      existsb (String.eqb x) (map par_name (fn_params f))
    | _ => false end
  else true.
Definition constructor_fields (jf : positive * func) :=
  let f := snd jf in
  if String.eqb (fn_name f) (fn_class f ++ "::constructor")%string then
    match fn_body f with
    | Some _ => forallb (captured_member f) (fields_of_class kernel_names (fn_class f))
    | None => true end
  else true.

Lemma reference_sources : forallb constructor_fields kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem field_source : forall j f s fld, kernel_function j = Some f ->
  fn_body f = Some s -> String.eqb (fn_name f) (fn_class f ++ "::constructor")%string = true ->
  In fld (fields_of_class kernel_names (fn_class f)) -> is_reference (fld_type fld) = true ->
  exists x, assoc (fld_name fld) (fn_inits f) = Some (IParen [EId x []]) /\
    String.eqb x "std::is_same_v" = false /\ referenced_name x = true /\
    In x (map par_name (fn_params f)).
Proof.
  intros * Found Body Ctor Here Ref.
  pose proof (proj1 (forallb_forall _ _) reference_sources _ (proj1 (W.function_uses _ _ Found))) as All.
  unfold constructor_fields in All. cbn [snd] in All. rewrite Ctor,Body in All.
  pose proof (proj1 (forallb_forall _ _) All _ Here) as F. unfold captured_member in F. rewrite Ref in F.
  destruct (assoc _ _) as [[| |[|e [|u us]]|]|]; try discriminate.
  all: destruct e; try discriminate; match goal with t : list cty |- _ => destruct t; try discriminate end.
  apply andb_prop in F as [Both Name]. apply andb_prop in Both as [Plain Use].
  eexists. split; [reflexivity|]. split; [now apply negb_true_iff|]. split; [exact Use|].
  apply existsb_exists in Name as (y & InY & Eq).
  apply String.eqb_eq in Eq. now subst.
Qed.

Section Fields.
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

Definition supplied_parameter needs p r :=
  gives r /\ needs_target i a needs p r.

Lemma installed_head : forall needs p r l env,
  supplied_parameter needs p r -> binding_right i a (par_type p) r l ->
  installed i a needs [p] env ((par_name p,l)::env).
Proof.
  intros * [_ Target] Right. now apply (install_plain _ _ _ _ r).
Qed.

(* Binding stops with a fault on mismatched arity. Check every
   actual binding made before either list runs out, including the
   captured environment of a recursive lambda. *)
Lemma local_parameters : forall B needs sc ps args env (k : links -> L.prog B) Q,
  (forall d p r, nth_error ps d = Some p -> nth_error args d = Some r ->
    supplied_parameter needs p r) ->
  forallb (fun p => W.plain (par_type p)) ps = true ->
  matching_names sc ps -> locals z i a sc env -> @linked stack_only unobserved env ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, locals z i a sc ls -> installed i a needs ps env ls ->
    binds_names (map par_name ps) env ls -> checked (k ls) Q) ->
  checked (Text.bind_params kernel_names kernel_layout marks sc ps args env k) Q.
Proof.
  intros B needs sc ps. induction ps as [|p ps IH];
    intros [|r rs] env k Q Args Plain Names Env Valid Scope Next; cbn [Text.bind_params];
    try solve [apply unbound_result, fault_result].
  - apply Next; [exact Env| |constructor]. intros x Need [[]|H]. exact H.
  - cbn [forallb] in Plain. apply andb_prop in Plain as [Head Tail].
    pose proof (Args 0 _ _ eq_refl eq_refl) as Arg.
    apply ordinary_parameter; [exact Head|exact (proj1 Arg)| |].
    + intros l Obj. apply params_scope. intros ls Link. apply Scope, Link.
      apply linked_cons; [exact Valid|]. destruct l; first [exact I|contradiction].
    + intros l Bound. apply IH; [intro d; exact (Args (S d))|exact Tail|
        intros u H; apply Names; now right| | |exact Scope|].
      * pose proof (Names p (or_introl eq_refl)) as Name. rewrite Head in Name.
        apply locals_cons; [exact Env|destruct l; first [exact I|contradiction]|].
        destruct l; try contradiction; cbn [local_right]; rewrite Name.
        -- destruct Bound as (_ & b & _ & Free). exact Free.
        -- exact (proj1 (proj2 Bound)).
      * apply linked_cons; [exact Valid|]. destruct l; first [exact I|contradiction].
      * intros ls Ready Added BoundNames. apply Next; [exact Ready| |].
        2: { apply AddName with (l:=l); [destruct l; first [exact I|contradiction]|exact BoundNames]. }
        exact (install_more _ _ _ _ _ _ _ _ (installed_head _ _ _ _ env Arg Bound) Added).
Qed.

Lemma parameter_result : forall B needs sc ps args env (k : links -> L.prog B) Q,
  Forall2 (supplied_parameter needs) ps args ->
  forallb (fun p => W.plain (par_type p)) ps = true ->
  matching_names sc ps -> named sc env ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, named sc ls -> installed i a needs ps env ls ->
    binds_names (map par_name ps) env ls -> checked (k ls) Q) ->
  checked (Text.bind_params kernel_names kernel_layout marks sc ps args env k) Q.
Proof.
  intros * Args Plain Names Env Scope Next.
  assert (At : forall d p r, nth_error ps d = Some p -> nth_error args d = Some r ->
    supplied_parameter needs p r).
  { intros d p r F R. destruct (NativeUnrOrder.Forall2_at _ _ _ _ _ Args _ _ F) as (v & V & Right).
    rewrite R in V. now injection V as <-. }
  apply (local_parameters _ _ _ _ _ _ _ _ At Plain Names (proj1 Env)
    (parameters_linked z i a _ _ Env) Scope).
  intros ls Known Added Bound. apply Next; [split; [exact Known|]|exact Added|exact Bound].
  clear Known Added Next Scope. destruct Env as [_ Only]. induction Bound as
    [env|x xs env l ls Obj NamesIn IH].
  - exact Only.
  - apply IH. intros y u. cbn [assoc]. destruct (String.eqb y x).
    + intro Eq. injection Eq as <-. exact Obj.
    + apply Only.
Qed.

Definition init_terms v :=
  match v with INone => [] | IEq e => [e] | IParen es | IBrace es => es end.
Local Abbreviation init_run :=
  (Text.init_members kernel_names kernel_global kernel_layout kernel_tables marks).

Theorem fields_result : forall j f s env this fs,
  kernel_function j = Some f -> fn_body f = Some s ->
  String.eqb (fn_name f) (fn_class f ++ "::constructor")%string = true ->
  incl fs (fields_of_class kernel_names (fn_class f)) ->
  writes this ->
  (forall x, referenced_name x = true -> In x (map par_name (fn_params f)) -> writable_name i a env x) ->
  (forall x v e, In (x,v) (fn_inits f) -> In e (init_terms v) ->
    runs (evaluated (scope_of f) env e) gives) ->
  (forall fld e, In fld (fields_of_class kernel_names (fn_class f)) ->
    In e (init_terms (fld_init fld)) -> runs (evaluated (scope_of f) [] e) gives) ->
  runs (init_run (scope_of f) env this (fn_inits f) fs) (fun _ => True).
Proof.
  intros * Found Body Ctor Sub This Names Init Defaults. induction fs as [|fld fs IH].
  - apply done_result. exact I.
  - assert (Here : In fld (fields_of_class kernel_names (fn_class f))) by (apply Sub; now left).
    cbn [Text.init_members]. destruct (intern _ _); [|apply fault_result].
    destruct (resolved _ _ _); [|apply fault_result].
    eapply bind_result with (P:=results).
    + destruct (is_reference (fld_type fld)) eqn:Ref.
      * destruct (field_source _ _ _ _ Found Body Ctor Here Ref)
          as (x & Form & Plain & Need & Arg). rewrite Form.
        destruct (Names x Need Arg) as (p & Bind & Write).
        pose proof (eval_bound (scope_of f) env x p Plain Bind) as Eval.
        unfold L.sequel. rewrite Eval. apply done_result.
        apply O.every_leaf; [reflexivity|exact Write].
      * destruct (assoc _ _) as [v|] eqn:Lookup; apply init_value_result.
        -- intros e Inside. eapply (Init (fld_name fld) v e); [|exact Inside].
           revert Lookup. generalize (fn_inits f) as defs. intro defs. induction defs as [|[x u] xs Rec]; [discriminate|].
           cbn [assoc]. destruct (String.eqb_spec (fld_name fld) x) as [Eq|].
           ++ intro E. injection E as ->. left. now rewrite Eq.
           ++ intro E. right. exact (Rec E).
        -- intros. eapply Defaults; [exact Here|assumption].
    + intros v Good K k Catch Next. apply protect_write; [apply writable_field; exact This|exact Good|].
      apply IH; [intros u InU; apply Sub; now right|exact Catch|exact Next].
Qed.
End Fields.
