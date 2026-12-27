(* An owning vector formal needs the address of the allocation, not
   just a permission to write through its name. Record it while binding
   the actual values, before any indexing, swapping or moving. *)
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
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessRoute
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit NativeUnrBufferAccessDispatch
  NativeUnrBufferAccessDefaults NativeUnrBufferAccessEntry NativeUnrBufferAccessFieldCalls
  NativeUnrBufferAccessApplications NativeUnrBufferAccessTest NativeUnrBufferAccessSyntax NativeUnrBufferAccessTargets
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints.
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
Module D := NativeUnrBufferUpdateDeclaration.
#[local] Instance policy : reference_policy := SeparateMembers.

Module Trace := NativeUnrBufferOperandOrigin.

Module Sw := NativeUnrBufferSwap.
Definition vector_shape f := forall p, In p (fn_params f) -> par_name p = "operands" ->
  par_type p = Sw.operand_type /\
  resolved kernel_names (scope_of f) Sw.operand_type = Some Sw.term_vector.

Lemma captured_vectors : forall j f, kernel_function j = Some f ->
  existsb (Pos.eqb j) [305;313;367]%positive = true ->
  no_receiver f = true /\ vector_shape f.
Proof.
  intros * Found Entry. apply existsb_exists in Entry as (k & InK & Eq).
  apply Pos.eqb_eq in Eq. subst j.
  assert (Test : match kernel_function k with Some g => no_receiver g = true /\ vector_shape g
                 | None => False end).
  { destruct InK as [<-|[<-|[<-|[]]]]; vm_compute.
    all: split; [reflexivity|intros p Here Name].
    all: repeat destruct Here as [<-|Here]; try contradiction;
         try discriminate Name; split; reflexivity. }
  now rewrite Found in Test.
Qed.

Lemma owner_role : forall j f p, kernel_function j = Some f -> In p (fn_params f) ->
  role_at j f p = OwnCell ->
  par_type p = Sw.operand_type /\
  resolved kernel_names (scope_of f) Sw.operand_type = Some Sw.term_vector.
Proof.
  intros * Found Here. unfold role_at. destruct (_ && _) eqn:Test.
  - intros _. apply andb_prop in Test as [Entry Name]. apply String.eqb_eq in Name.
    exact (proj2 (captured_vectors j f Found Entry) p Here Name).
  - destruct (write_param _ _ _); discriminate.
Qed.

(* A stronger allocation demand is valid when the source binder itself
   creates a vector object. This criterion applies to every vector type. *)
Definition vector_parameter sc p :=
  is_reference (par_type p) = false /\
  exists t, resolved kernel_names sc (par_type p) = Some (RVec t).
Definition permitted_role j f p mode :=
  role_at j f p = mode \/ (mode = OwnCell /\ vector_parameter (scope_of f) p).

Lemma vector_policy : forall j f p, kernel_function j = Some f -> In p (fn_params f) ->
  permitted_role j f p OwnCell -> vector_parameter (scope_of f) p.
Proof.
  intros * Found Here [Role|[_ Vector]]; [|exact Vector].
  destruct (owner_role _ _ _ Found Here Role) as [Ty Res].
  unfold vector_parameter. rewrite Ty. split; [reflexivity|]. eexists. exact Res.
Qed.

Lemma premise_vector : forall f, kernel_function 352 = Some f ->
  no_receiver f = true /\ (forall p, In p (fn_params f) -> par_name p = "premises" ->
    vector_parameter (scope_of f) p).
Proof.
  intros f Found.
  assert (Test : match kernel_function 352 with Some g =>
    no_receiver g = true /\ (forall p, In p (fn_params g) -> par_name p = "premises" ->
      vector_parameter (scope_of g) p) | None => False end).
  { assert (ByValue : forallb (fun p =>
      negb (String.eqb (par_name p) "premises") ||
      (negb (is_reference (par_type p)) &&
       match kernel_function 352 with
       | Some g => match resolved kernel_names (scope_of g) (par_type p) with
                   | Some (RVec _) => true | _ => false end
       | None => false end))
      (match kernel_function 352 with Some g => fn_params g | None => [] end) = true)
      by (vm_compute; reflexivity).
    assert (Free : match kernel_function 352 with Some g => no_receiver g | None => false end = true)
      by (vm_compute; reflexivity).
    rewrite Found in ByValue, Free |- *. split; [exact Free|].
    intros p Here Name. apply forallb_forall with (x:=p) in ByValue; [|exact Here].
    rewrite Name, String.eqb_refl in ByValue. apply andb_prop in ByValue as [Ref Res].
    split; [now apply negb_true_iff|].
    destruct (resolved _ _ _) as [t|] eqn:Ty in Res; [|discriminate].
    destruct t; try discriminate; eexists; exact Ty. }
  now rewrite Found in Test.
Qed.

Lemma entry_permitted : forall j f, kernel_function j = Some f ->
  forall p, In p (fn_params f) -> permitted_role j f p (entry_role j f p).
Proof.
  intros * Found p Here. unfold entry_role. destruct (_ && _) eqn:Test; [|now left].
  apply andb_prop in Test as [Eq Name]. apply Pos.eqb_eq in Eq. apply String.eqb_eq in Name.
  subst j. right. split; [reflexivity|]. exact (proj2 (premise_vector f Found) _ Here Name).
Qed.

Lemma receiver_roles : forall j f, kernel_function j = Some f -> no_receiver f = false ->
  fn_names j f = argument_roles j f (fn_params f)
    [("this", if changes_self j then WritesHere else ReadsOnly)].
Proof.
  intros * Found Method. rewrite ordinary_roles.
  - now rewrite Method.
  - intro Eq. subst j. rewrite (proj1 (premise_vector _ Found)) in Method. discriminate.
Qed.

Section VectorEntry.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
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
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).
Local Abbreviation target := (method_object i a true).
Local Abbreviation state_ok := (matches z path i a).
Local Abbreviation comparative := (comparisons i a n).

Local Abbreviation body_run :=
  (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation entry :=
  (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks).

Lemma receive_with_role : forall B j f p r env mode (k : links -> L.prog B) Q,
  kernel_function j = Some f -> In p (fn_params f) -> W.plain (par_type p) = true ->
  permitted_role j f p mode -> supplied_parameter i a (write_param j f) p r ->
  (forall l, object_link l -> regular (k ((par_name p,l)::env))) ->
  (forall l, binding_right i a (par_type p) r l ->
    fulfills z path i a ((par_name p,l)::env) (par_name p) (Some mode) ->
    checked (k ((par_name p,l)::env)) Q) ->
  checked (Text.declare kernel_names kernel_layout marks (scope_of f)
    (par_type p) (par_name p) r env k) Q.
Proof.
  intros * Found Here Plain Valid Arg Scoped Ret.
  destruct mode.
  - apply ordinary_parameter; [exact Plain|exact (proj1 Arg)|exact Scoped|].
    intros l Bound. apply Ret; [exact Bound|].
    intros g At. cbn [assoc] in At. rewrite String.eqb_refl in At.
    injection At as Eq. subst l. contradiction.
  - apply ordinary_parameter; [exact Plain|exact (proj1 Arg)|exact Scoped|].
    intros l Bound. apply Ret; [exact Bound|].
    pose proof (installed_head i a _ _ _ _ env Arg Bound) as Installed.
    apply Installed; [|left; now left].
    destruct Valid as [Role|[Eq _]]; [|discriminate].
    unfold role_at in Role. destruct (_ && _); [discriminate|].
    destruct (write_param _ _ _) eqn:Test; [reflexivity|discriminate].
  - destruct (vector_policy _ _ _ Found Here Valid) as [Ref [t Res]].
    unfold Text.declare. rewrite Res, Ref.
    eapply open_bind; [apply vector_into; exact (proj1 Arg)|].
    intros v [Good Shape]. apply recorded_cell; [exact Good|intro; apply Scoped; exact I|].
    intros b Write Birth. apply Ret.
    + split; [exact Ref|exists b; now split].
    + exists b. split; [|exact (conj Write (ex_intro _ v (conj Shape Birth)))].
      exists (RVec t). left. cbn [assoc]. now rewrite String.eqb_refl.
  - destruct Valid as [Role|[Eq _]]; [|discriminate].
    unfold role_at in Role. destruct (_ && _); [discriminate|].
    destruct (write_param _ _ _); discriminate.
Qed.

Lemma receive_formal : forall B j f p r env (k : links -> L.prog B) Q,
  kernel_function j = Some f -> In p (fn_params f) -> W.plain (par_type p) = true ->
  supplied_parameter i a (write_param j f) p r ->
  (forall l, object_link l -> regular (k ((par_name p,l)::env))) ->
  (forall l, binding_right i a (par_type p) r l ->
    fulfills z path i a ((par_name p,l)::env) (par_name p) (Some (role_at j f p)) ->
    checked (k ((par_name p,l)::env)) Q) ->
  checked (Text.declare kernel_names kernel_layout marks (scope_of f)
    (par_type p) (par_name p) r env k) Q.
Proof.
  intros * Found Here Plain. eapply receive_with_role; [exact Found|exact Here|exact Plain|now left].
Qed.

Lemma receive_selected_arguments : forall B j f mode ps rs env ns (k : links -> L.prog B) Q,
  kernel_function j = Some f -> incl ps (fn_params f) ->
  (forall p, In p (fn_params f) -> permitted_role j f p (mode p)) ->
  Forall2 (supplied_parameter i a (write_param j f)) ps rs ->
  forallb (fun p => W.plain (par_type p)) ps = true ->
  named (scope_of f) env -> state_ok ns env ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, named (scope_of f) ls -> state_ok (role_names mode ps ns) ls ->
    checked (k ls) Q) ->
  checked (Text.bind_params kernel_names kernel_layout marks (scope_of f) ps rs env k) Q.
Proof.
  intros B j f mode ps rs env ns k Q Found Inside Valid Args. revert env ns Inside.
  induction Args as [|p r ps rs Arg Rest IH]; intros env ns Inside Plain Env State Scope Next.
  - exact (Next _ Env State).
  - cbn [Text.bind_params]. apply andb_prop in Plain as [Head Tail].
    pose proof (Inside p (or_introl eq_refl)) as Here.
    eapply receive_with_role; [exact Found|exact Here|exact Head|exact (Valid p Here)|exact Arg| |].
    + intros l Obj. apply params_scope. intros ls Link. apply Scope, Link.
      apply linked_cons; [exact (parameters_linked z i a _ _ Env)|].
      destruct l; first [exact I|contradiction].
    + intros l Bound Ready. apply (IH _ ((par_name p,mode p)::ns)).
      * intros u H. apply Inside. now right.
      * exact Tail.
      * pose proof (formal_names j f Found p Here) as Name. rewrite Head in Name.
        apply add_parameter; [exact Env|destruct l; first [exact I|contradiction]|].
        destruct l; try contradiction; cbn [local_right]; rewrite Name.
        -- destruct Bound as (_ & b & _ & Right). exact Right.
        -- exact (proj1 (proj2 Bound)).
      * now apply matches_cons.
      * exact Scope.
      * unfold role_names in Next. cbn [map rev] in Next.
        rewrite <- app_assoc in Next. exact Next.
Qed.

Lemma receive_arguments : forall B j f ps rs env ns (k : links -> L.prog B) Q,
  kernel_function j = Some f -> incl ps (fn_params f) ->
  Forall2 (supplied_parameter i a (write_param j f)) ps rs ->
  forallb (fun p => W.plain (par_type p)) ps = true ->
  named (scope_of f) env -> state_ok ns env ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, named (scope_of f) ls -> state_ok (argument_roles j f ps ns) ls ->
    checked (k ls) Q) ->
  checked (Text.bind_params kernel_names kernel_layout marks (scope_of f) ps rs env k) Q.
Proof.
  intros * Found Inside.
  exact (receive_selected_arguments _ j f (role_at j f) _ _ _ _ _ _ Found Inside
    (fun p _ => or_introl eq_refl)).
Qed.

Definition named_body j f :=
  forall s kind ls, fn_body f = Some s -> declared_kind f = Some kind ->
    W.statement (scope_of f) s = true -> walk (scope_of f) (fn_names j f) s = true ->
    named (scope_of f) ls -> state_ok (fn_names j f) ls ->
    checked (body_run (scope_of f) kind s ls) (kind_result i a kind).

(* Default arguments and the order of the actuals are accounted for
   before the sequential installation of parameters. *)
Theorem free_names : forall j f args, kernel_function j = Some f ->
  j <> 320%positive -> j <> 321%positive -> no_receiver f = true \/ fn_body f = None ->
  Forall gives args -> requested i a (write_param j f) f args -> named_body j f ->
  checked (entry 0%N f args) (function_result i a f).
Proof.
  intros * Found X Y [Free|Empty] Values Args Body.
  2: { exact (missing_body z i a n _ _ _ Found Empty Values). }
  apply free_binding; [exact Free|intro E; exact (missing_body z i a n _ _ _ Found E Values)|].
  intros s kind Source Kind. destruct (ordinary_formals j f Found) as [Defaults Plain].
  unfold run_plain. eapply complete_permissions; [exact Defaults|exact Args|].
  intros rs Actual. rewrite entry_zero by exact (NativeCxxCallPoints.pairs_length _ _ _ _ _ Actual).
  eapply receive_selected_arguments with (ns:=[]); [exact Found|apply incl_refl|
    exact (entry_permitted _ _ Found)|exact Actual|
    exact (Plain X Y)|apply parameters_empty|apply matches_nil| |].
  - intros ls Links. apply body_scope; [exact (@all_bodies stack_only unobserved j f s Found Source)|exact Links].
  - intros ls Env State. apply (Body s kind ls Source Kind (W.body_uses _ _ _ Found Source)
      (function_demands _ _ _ Found Source) Env).
    unfold fn_names. rewrite Free. exact State.
Qed.

Lemma method_names : forall j f p, kernel_function j = Some f -> no_receiver f = false ->
  (changes_self j = true -> writes p) -> named_body j f ->
  body_at (track:=Via path) z i a n (write_param j f) f (receiver_env p).
Proof.
  intros * Found Method Right Body s kind ls Source Kind Check Env Added Bound.
  apply (Body s kind ls Source Kind Check (function_demands _ _ _ Found Source) Env).
  rewrite (receiver_roles _ _ Found Method).
  eapply argument_environment; [exact (receiver_binding z path i a _ _ Right)|exact Env|
    exact Bound|exact Added|].
  assert (Away : existsb (Pos.eqb j) [305;313;367]%positive = false).
  { destruct (existsb _ _) eqn:T; [|reflexivity].
    rewrite (proj1 (captured_vectors j f Found T)) in Method. discriminate. }
  cbn [existsb] in Away. repeat rewrite orb_false_iff in Away.
  destruct Away as [A [B [C _]]]. apply no_vector_formal; now apply Pos.eqb_neq.
Qed.
End VectorEntry.
