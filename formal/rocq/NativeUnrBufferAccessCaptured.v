(* A closure carries its defining environment. An application can add
   a recursive self name before binding the remaining parameters. The
   original lambda text is checked in that same order. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection.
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

Section Captures.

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

Definition named_destination e :=
  match destination e with Some (EArrow _ _) => false | _ => true end.
Definition independent_term e :=
  match e with ECall (EFunction k) _ => negb (goal_entry k) | _ => true end.
Definition ordinary_term e := named_destination e && independent_term e.
Definition source_site f e := In e (function_expressions f) /\ ordinary_term e = true.
Definition source_part f es := Forall (source_site f) es.
Definition source_term f e := source_part f (expressions e).

(* The environment links point back to previously constructed closures.
   Recursion is handled by the actual self binding, outside the capture. *)
Inductive captured_here : lambda -> Prop :=
| CaptureHere : forall j f ns env cap ps r s recursive qs kind,
    kernel_function j = Some f ->
    source_term f (ELambda cap ps r s) ->
    walk (scope_of f) (block_names ps ns) s = true ->
    opened_parameters recursive ps qs ->
    state_ok ns env -> known (scope_of f) env ->
    (forall x u, assoc x env = Some (LFun u) -> captured_here u) ->
    captured_here (Lambda recursive (scope_of f) kind qs s env).

Definition callbacks env := forall x u, assoc x env = Some (LFun u) -> captured_here u.
Lemma callbacks_parameters : forall sc env, named sc env -> callbacks env.
Proof. intros * [_ Only] x u At. contradiction (Only _ _ At). Qed.

Lemma callbacks_cons : forall x l env, callbacks env ->
  (forall g, l = LFun g -> captured_here g) -> callbacks ((x,l)::env).
Proof.
  intros * Outer Head y u. cbn [assoc]. destruct (String.eqb y x).
  - intros Eq. injection Eq as E. exact (Head _ E).
  - apply Outer.
Qed.

Lemma callbacks_bound : forall xs env ls, callbacks env -> binds_names xs env ls -> callbacks ls.
Proof.
  intros * Outer Bind. induction Bind as [|x xs env l ls Obj Names IH]; [exact Outer|].
  apply IH, callbacks_cons; [exact Outer|]. intros g Eq. subst l. contradiction.
Qed.

Lemma capture_names : forall ns env sc kind ps s recursive qs ls,
  state_ok ns env -> opened_parameters recursive ps qs ->
  binds_names (map par_name qs) (lambda_env recursive sc kind qs s env) ls ->
  state_ok (block_names ps ns) ls.
Proof.
  intros * State Form Bound. destruct recursive.
  - destruct Form as [t ->]. unfold block_names, add_names. cbn [map rev].
    rewrite <- app_assoc.
    exact (lambda_parameters z path i a _ _ _ _
      (recursive_environment z path i a ns env sc kind qs s State) Bound).
  - change (ps = qs) in Form. subst ps. exact (lambda_parameters z path i a _ _ _ _ State Bound).
Qed.

Definition shorter_blocks :=
  forall m, m < n -> forall j f cap ps r s kind ns ls,
    kernel_function j = Some f -> source_term f (ELambda cap ps r s) ->
    walk (scope_of f) (block_names ps ns) s = true ->
    W.statement (scope_of f) s = true -> returns_of kind s ->
    known (scope_of f) ls -> state_ok (block_names ps ns) ls -> callbacks ls ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
      (scope_of f) kind s ls) (kind_result i a kind).

Theorem open_here : forall g args, shorter_blocks -> captured_here g -> Forall gives args ->
  shorter_open i a n g args.
Proof.
  intros g args Resume Origin Values. pose proof Origin as Self.
  destruct Origin as [j f ns env cap ps r s rec qs kind Found Here Walk Form State Env Earlier].
  eapply open_captured; [exact Found|exact (proj1 (Forall_inv Here))|exact (sub_parameters _ _ _ Form)|exact Env|exact Values|].
  intros m Less ls Known Bound Check Result.
  apply (Resume m Less j f cap ps r s kind ns ls Found Here Walk Check Result Known).
  - exact (capture_names _ _ _ _ _ _ _ _ _ State Form Bound).
  - eapply callbacks_bound; [|exact Bound]. destruct rec; [|exact Earlier].
    apply callbacks_cons; [exact Earlier|]. intros u Eq. injection Eq as <-. exact Self.
Qed.

Lemma capture_local : forall j f ns env cap ps r s g, kernel_function j = Some f ->
  source_term f (ELambda cap ps r s) ->
  walk (scope_of f) (block_names ps ns) s = true ->
  state_ok ns env -> known (scope_of f) env -> callbacks env ->
  declared_lambda (scope_of f) env ps r s g -> captured_here g.
Proof.
  intros * Found Here Walk State Env Earlier (kind & rec & qs & _ & Form & ->).
  exact (CaptureHere _ _ _ _ _ _ _ _ _ _ _ Found Here Walk Form State Env Earlier).
Qed.

Lemma captured_visitor : forall j f ns env cap ps r s kind,
  kernel_function j = Some f -> source_term f (ELambda cap ps r s) ->
  walk (scope_of f) (block_names ps ns) s = true ->
  state_ok ns env -> known (scope_of f) env -> callbacks env ->
  captured_here (Lambda false (scope_of f) kind ps s env).
Proof.
  intros * Found Here Walk State Env Earlier.
  exact (CaptureHere _ _ _ _ _ _ _ _ false ps kind Found Here Walk eq_refl State Env Earlier).
Qed.
End Captures.
