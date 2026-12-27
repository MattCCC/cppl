(* A named call first inspects the actual local binding. Only an
   unbound name can denote a library function. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstruction
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured.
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

Section NamedCalls.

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
Local Abbreviation usable := (callbacks z path i a).
Local Abbreviation blocks := (shorter_blocks z path i a n).

Definition lambda_actuals ns f es :=
  forall cap ps t s, In (ELambda cap ps t s) es ->
    In (ELambda cap ps t s) (function_expressions f) /\
    walk (scope_of f) (block_names ps ns) s = true.

Lemma applied_arguments : forall ns j f env es, kernel_function j = Some f ->
  state_ok ns env -> known (scope_of f) env -> usable env ->
  blocks -> lambda_actuals ns f es ->
  forall cap ps t s, In (ELambda cap ps t s) es ->
    forall kind args, Forall gives args ->
      shorter_open i a n (Lambda false (scope_of f) kind ps s env) args.
Proof.
  intros * Found State Env Functions Resume Each * Inside * Values.
  destruct (Each _ _ _ _ Inside) as [Here Walk]. apply (open_here z path i a n _ _ Resume);
    [|exact Values].
  exact (captured_visitor z path i a _ _ _ _ _ _ _ _ _ Found Here Walk State Env Functions).
Qed.

Lemma call_visitor : forall ns j f env ts es,
  kernel_function j = Some f -> state_ok ns env -> known (scope_of f) env ->
  usable env -> assoc "std::visit" env = None -> blocks -> lambda_actuals ns f es ->
  (forall e, In e es -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EId "std::visit" ts) es)) gives.
Proof.
  intros * Found State Env Functions Global Resume Lambdas Each.
  apply visit_call; [exact Global|]. intros arg fs ->. split.
  - exact (observed_result z path i a n _ _ _ _ (Each arg (or_introl eq_refl))).
  - intros d cap ps t s kind p g At Kind Read Alt. apply nth_error_In in At.
    apply (applied_arguments ns j f env _ Found State Env Functions Resume Lambdas
      cap ps t s (or_intror At) kind). constructor; [exact Alt|constructor].
Qed.

Lemma merge_factor : forall ns sc env, state_ok ns env -> has_authority ns "factors" = true ->
  runs (evaluated sc env (EId "factors" [])) (receiver i a true).
Proof.
  intros * State Want. destruct (assigned z path i a _ _ _ State Want) as (p & Bind & Write).
  unfold evaluated. rewrite (eval_bound sc env "factors" p eq_refl Bind).
  apply done_result. exact Write.
Qed.

Lemma call_merge : forall ns j f env ts es, kernel_function j = Some f ->
  In (ECall (EId "std::ranges::merge" ts) es) (function_expressions f) ->
  state_ok ns env -> known (scope_of f) env -> usable env ->
  assoc "std::ranges::merge" env = None -> blocks -> lambda_actuals ns f es ->
  site_use (scope_of f) ns (ECall (EId "std::ranges::merge" ts) es) = true ->
  runs (evaluated (scope_of f) env (ECall (EId "std::ranges::merge" ts) es)) gives.
Proof.
  intros * Found Here State Env Functions Global Resume Lambdas Use.
  change (has_authority ns "factors" &&
    match assoc "std::back_inserter" ns with None => true | Some _ => false end = true) in Use.
  apply andb_prop in Use as [Want Absent].
  eapply product_merge; [exact Found|exact Here|exact Global| |exact Env| |].
  - specialize (State "std::back_inserter").
    destruct (assoc "std::back_inserter" ns); [discriminate|exact State].
  - intros _. exact (merge_factor _ _ _ State Want).
  - intros cap ps t s p q At Left Right x y g h Y X. apply nth_error_In in At.
    apply (applied_arguments ns j f env _ Found State Env Functions Resume Lambdas
      cap ps t s At (ByValue (RInt KBool))).
    constructor; [exact Y|constructor; [exact X|constructor]].
Qed.

Theorem identifier_call : forall ns j f env x ts es, kernel_function j = Some f ->
  In (ECall (EId x ts) es) (function_expressions f) ->
  state_ok ns env -> known (scope_of f) env -> usable env -> blocks ->
  lambda_actuals ns f es -> forallb (W.expression (scope_of f)) es = true ->
  site_use (scope_of f) ns (ECall (EId x ts) es) = true ->
  (forall e, In e es -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EId x ts) es)) gives.
Proof.
  intros * Found Here State Env Functions Resume Lambdas Plain Use Each.
  destruct (assoc x env) as [[| |g| |]|] eqn:Bound;
    try solve [unfold evaluated; cbn [Text.eval]; rewrite Bound; apply fault_result].
  - apply (lambda_call (track:=Via path) z i a n _ _ _ _ _ g Bound).
    + intros e InE. exact (observed_result z path i a n _ _ _ _ (Each e InE)).
    + intros args Values. exact (open_here z path i a n _ _ Resume (Functions _ _ Bound) Values).
  - destruct (String.eqb x "std::visit") eqn:Visit.
    + apply String.eqb_eq in Visit. subst x.
      exact (call_visitor _ _ _ _ _ _ Found State Env Functions Bound Resume Lambdas Each).
    + destruct (String.eqb x "std::ranges::merge") eqn:Merge.
      * apply String.eqb_eq in Merge. subst x.
        exact (call_merge _ _ _ _ _ _ Found Here State Env Functions Bound Resume Lambdas Use).
      * exact (builtin_dispatch z path i a n _ _ _ _ _ _ _ _ Found Here State Env Plain
          Bound Visit Merge Use Each).
Qed.

Lemma move_child : forall ns sc env x ts es,
  site_use sc ns (ECall (EId x ts) es) = true ->
  (forall e, In e es -> actual ns sc env e) ->
  dependencies z path i a n sc env (ECall (EId x ts) es).
Proof.
  intros ns sc env x ts [|u [|v rest]] Use Each; try exact I.
  intro Move. subst x. change (forallb (direct_target ns) [u] = true) in Use.
  exact (proj2 (Each u (or_introl eq_refl)) (proj1 (andb_prop _ _ Use))).
Qed.
End NamedCalls.
