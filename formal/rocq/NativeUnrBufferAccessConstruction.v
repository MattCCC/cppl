(* Constructor calls use the same expression induction as their callers.
   At the smaller prefix the arguments have already been bound, so the
   initializer inherits precisely the names installed for this object. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstructionSites.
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

Section Initializers.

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

Local Abbreviation actual := (observed z path i a n).
Definition named_initializers k g := forall env, named (scope_of g) env ->
  state_ok (fn_names k g) env ->
  forall e, incl (expressions e) (function_expressions g) ->
    initial_demand k g e = true -> runs (evaluated (scope_of g) env e) gives.

Lemma initialized_values : forall k g, kernel_function k = Some g ->
  no_receiver g = false -> value_constructor k = true -> named_initializers k g ->
  ready_with (track:=Via path) z i a n (write_param k g) g (SBlock SSkip).
Proof.
  intros * Found Member Value Eval p env Write Names Bound Added.
  destruct (initial_values _ _ Value Found) as [_ [_ Init]].
  apply andb_prop in Init as [Sources Defaults].
  assert (State : state_ok (fn_names k g) env).
  { rewrite (receiver_roles _ _ Found Member). eapply argument_environment;
      [exact (receiver_binding z path i a k p (fun _ => Write))|exact Names|exact Bound|exact Added|].
    unfold value_constructor in Value. apply existsb_exists in Value as (l & Inside & Eq).
    apply Pos.eqb_eq in Eq. subst k. destruct Inside as [<-|[<-|[<-|[]]]];
      apply no_vector_formal; discriminate. }
  split.
  - split.
    + intros x v e Here Part. apply (Eval _ Names State); [exact (initial_member _ _ _ _ Here Part)|].
      exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Sources (x,v) Here) e Part).
    + intros fld e Here Part. apply (simple_result (track:=Via path) z i a n false);
        [apply locals_empty|discriminate|].
      exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Defaults _ Here) e Part).
  - apply body_flow. exact (control_done i a n CNext I).
Qed.

Lemma declared_actuals : forall k g rs, List.length rs = List.length (fn_params g) ->
  requested i a (write_param k g) g rs ->
  Forall2 (supplied_parameter i a (write_param k g)) (fn_params g) rs.
Proof.
  intros k g rs Len Req. unfold requested in Req. revert rs Len Req.
  generalize (fn_params g). induction l as [|p ps IH]; intros [|r rs] Len Req;
    try discriminate Len; [constructor|].
  constructor; [exact (Req 0 _ _ eq_refl eq_refl)|].
  apply IH; [now injection Len|]. intros d. exact (Req (S d)).
Qed.

Theorem receive_selected : forall k g rs, kernel_function k = Some g ->
  initializing g = true -> no_receiver g = false ->
  List.length rs = List.length (fn_params g) ->
  List.length (fn_defaults g) = List.length (fn_params g) ->
  (stores_references k = true \/ value_constructor k = true) ->
  requested i a (write_param k g) g rs -> (value_constructor k = true -> named_initializers k g) ->
  checked (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks
    0%N g rs) gives.
Proof.
  intros * Found Ctor Member Len Size Form Supplied Init.
  pose proof (declared_actuals _ _ _ Len Supplied) as Args.
  destruct Form as [Stored|Value].
  - destruct (reference_entries _ Stored) as
      (f & s & Called & Source & _ & _ & Ordinary & _ & Simple & Body).
    rewrite Found in Called. injection Called as <-.
    eapply construct_with; [exact Found|exact Source|exact Ctor|exact Member|
      exact Ordinary|now rewrite Size|exact Args|apply reference_selected; exact Ordinary|].
    intros p env Write Names Bind Added.
    apply (simple_ready (track:=Via path) z i a n true g s
      (fun _ => default_fuel_result (track:=Via path) z i a n) Simple Body _ _ Write Names Bind).
    intros x Need. apply Added. exact (reference_selected k g Ordinary x Need).
  - destruct (initial_values _ _ Value Found) as [Ordinary [Source _]].
    eapply construct_with; [exact Found|exact Source|exact Ctor|exact Member|
      exact Ordinary|now rewrite Size|exact Args|apply reference_selected; exact Ordinary|].
    exact (initialized_values k g Found Member Value (Init Value)).
Qed.

Theorem receive_constructor : forall k g rs, kernel_function k = Some g ->
  initializing g = true -> no_receiver g = false ->
  List.length rs = List.length (fn_params g) ->
  List.length (fn_defaults g) = List.length (fn_params g) ->
  (stores_references k = true \/ value_constructor k = true) ->
  requested i a (write_param k g) g rs -> named_initializers k g ->
  checked (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks
    0%N g rs) gives.
Proof.
  intros * Found Ctor Member Len Size Form Supplied Init.
  exact (receive_selected k g rs Found Ctor Member Len Size Form Supplied (fun _ => Init)).
Qed.
End Initializers.

Section Construction.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance in_constructor : prefix_kind := FirstOn (Via path) z.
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

Local Abbreviation actual := (observed z path i a n).
Definition shorter_initializers :=
  forall m, m < n -> forall k g, kernel_function k = Some g ->
    value_constructor k = true -> named_initializers z path i a m k g.

Theorem invoke_constructor : forall ns j f env k g es,
  kernel_function j = Some f -> In (ECall (EFunction k) es) (function_expressions f) ->
  kernel_function k = Some g -> initializing g = true -> no_receiver g = false ->
  state_ok ns env -> W.transfers (scope_of f) k es = false ->
  passing_at (scope_of f) ns k es = true -> forallb (W.expression (scope_of f)) es = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true -> actual ns (scope_of f) env e) ->
  shorter_initializers ->
  runs (evaluated (scope_of f) env (ECall (EFunction k) es)) (returns (ECall (EFunction k) es)).
Proof.
  intros * Found Here Called Ctor Member State Ordinary Pass Plain Each Resume.
  destruct (construction_site _ _ _ _ _ Found Here Called Ctor Member) as (Size & Defaults & Result & Category & Form).
  pose proof (passing_arguments z path i a n _ _ _ _ _ _ State Called Ordinary Pass Plain Each) as Supply.
  unfold passing_at in Pass. rewrite Ordinary, Called in Pass. apply andb_prop in Pass as [Keep _].
  unfold call_result. rewrite Result,Category. unfold evaluated. cbn [Text.eval].
  rewrite (plain_code _ _ _ _ Plain). eapply supplied_units; [exact Supply|].
  intros rs Len All. rewrite (actuals_retained z path i a ns env es State Keep), Size in Len.
  apply (shorter_entry z i a n _ _ _ _ Called).
  intros m Less. eapply receive_selected; [exact Called|exact Ctor|exact Member|
    exact Len|exact Defaults|exact Form|exact (proj2 (supply _ _ _ _ _ All))|now apply Resume].
Qed.

Theorem invoke_function : forall ns j f env k es, target_calls z path i a n k ->
  shorter_initializers -> kernel_function j = Some f ->
  In (ECall (EFunction k) es) (function_expressions f) ->
  state_ok ns env -> known (scope_of f) env ->
  W.expression (scope_of f) (ECall (EFunction k) es) = true ->
  site_use (scope_of f) ns (ECall (EFunction k) es) = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EFunction k) es)) (returns (ECall (EFunction k) es)).
Proof.
  intros * Resume Init Found Here State Env Check Use Each.
  destruct (W.transfers (scope_of f) k es) eqn:Transfer.
  - exact (invoke_shared z path i a n _ _ _ _ _ _ Resume Found Here State Env Check Transfer Use Each).
  - pose proof (captured_entry _ _ _ Found Here) as Form. cbn [expected_form] in Form.
    destruct (kernel_function k) as [g|] eqn:Called; [|discriminate Form].
    cbn [W.expression] in Check. rewrite Transfer in Check.
    destruct (no_receiver g) eqn:Member.
    + exact (invoke_free z path i a n _ _ _ _ _ _ Resume State Called (or_introl Member)
        Transfer Use Check Each).
    + destruct (initializing g) eqn:Ctor.
      * exact (invoke_constructor _ _ _ _ _ _ _ Found Here Called Ctor Member State
          Transfer Use Check Each Init).
      * assert (Empty : fn_body g = None) by (destruct (fn_body g); [discriminate|reflexivity]).
        exact (invoke_free z path i a n _ _ _ _ _ _ Resume State Called (or_intror Empty)
          Transfer Use Check Each).
Qed.
End Construction.
