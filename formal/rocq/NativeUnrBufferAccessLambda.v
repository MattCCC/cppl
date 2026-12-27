(* The actual lambda body executes in the captured environment. A
   recursive call binds self to that very closure before the parameters.
   Nonmatching arity is handled by the same prefix of bind_params. *)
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
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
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

Definition lambda_site sc e :=
  match e with
  | ELambda _ ps _ s =>
      forallb (fun p => W.plain (par_type p) && negb (W.named sc (par_name p))) ps &&
      W.statement sc s && @checked_text with_closures unobserved s
  | _ => true end.

Lemma lambda_sites : forallb (fun jf => at_heap_level (snd jf) ||
  forallb (lambda_site (scope_of (snd jf))) (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem lambda_source : forall j f cap ps r s qs, kernel_function j = Some f ->
  In (ELambda cap ps r s) (function_expressions f) -> incl qs ps ->
  forallb (fun p => W.plain (par_type p)) qs = true /\
  matching_names (scope_of f) qs /\ W.statement (scope_of f) s = true /\
  @block_scope stack_only unobserved (scope_of f) s.
Proof.
  intros * Found Here Sub. destruct (W.function_uses _ _ Found) as [Member [Heap _]].
  pose proof (proj1 (forallb_forall _ _) lambda_sites _ Member) as All.
  cbn [snd] in All. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  rewrite Client in All.
  pose proof (proj1 (forallb_forall _ _) All _ Here) as Test.
  unfold lambda_site in Test. apply andb_prop in Test as [Use Valid].
  apply andb_prop in Use as [Params Body].
  assert (Names : forall p, In p qs -> W.plain (par_type p) = true /\
    negb (W.named (scope_of f) (par_name p)) = true).
  { intros p InP. apply andb_prop. exact (proj1 (forallb_forall _ _) Params _ (Sub p InP)). }
  split; [apply forallb_forall; intros; now apply Names|]. split.
  - intros p InP. destruct (Names p InP) as [Plain Name]. rewrite Plain. now apply negb_true_iff.
  - exact (conj Body (closure_block stack_only _ _ Valid)).
Qed.

Definition lambda_env (recursive : bool) sc kind ps s env :=
  if recursive then ("self",LFun (Lambda true sc kind ps s env))::env else env.

Section Calls.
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
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).

Lemma captured_locals : forall (recursive : bool) sc kind ps s env, known sc env ->
  known sc (lambda_env recursive sc kind ps s env).
Proof.
  intros [] * Env; [|exact Env].
  apply locals_cons; [exact Env|apply W.self_free|exact I].
Qed.

Theorem open_captured : forall j f cap ps r s recursive qs kind env args,
  kernel_function j = Some f -> In (ELambda cap ps r s) (function_expressions f) ->
  incl qs ps -> known (scope_of f) env -> Forall gives args ->
  (forall m, m < n -> forall ls, known (scope_of f) ls ->
     binds_names (map par_name qs) (lambda_env recursive (scope_of f) kind qs s env) ls ->
     W.statement (scope_of f) s = true -> returns_of kind s ->
     bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
       (scope_of f) kind s ls) (kind_result i a kind)) ->
  shorter_open i a n (Lambda recursive (scope_of f) kind qs s env) args.
Proof.
  intros * Found Here Sub Env Values Body.
  destruct (lambda_source _ _ _ _ _ _ _ Found Here Sub) as (Plain & Names & Uses & Scope).
  apply lambda_entry. intros m Less. cbn [Text.lambda_program].
  apply (local_parameters z i a m rv (fun _ => false) (scope_of f) qs args _ _ gives);
    [|exact Plain|exact Names| |apply ordinary_links| |].
  - intros d p arg At Arg. split; [exact (proj1 (Forall_forall _ _) Values _ (nth_error_In _ _ Arg))|].
    intro Bad. discriminate.
  - destruct recursive; [exact (captured_locals true _ _ _ _ _ Env)|exact Env].
  - intros ls Ls. now apply body_scope.
  - intros ls Ready _ Bind K k Catch Next Tail.
    refine (Body m Less ls Ready _ Uses (lambda_returns _ _ _ _ _ _ _ Found Here) K k Catch _ Tail).
    + now destruct recursive.
    + intros v Good. apply Next. exact (kind_permitted _ _ _ _ Good).
Qed.

Lemma lambda_call : forall sc env x ts es g, assoc x env = Some (LFun g) ->
  (forall e, In e es -> runs (evaluated sc env e) gives) ->
  (forall args, Forall gives args -> shorter_open i a n g args) ->
  runs (evaluated sc env (ECall (EId x ts) es)) gives.
Proof.
  intros * Bound Each Body. unfold evaluated. cbn [Text.eval]. rewrite Bound.
  apply roles_result; [exact Each|]. intros args _ Good. now apply lambda_application, Body.
Qed.

Definition local_lambda sc env ps r body g :=
  exists kind recursive qs, Text.lambda_result kernel_names sc r = Some kind /\
    incl qs ps /\ g = Lambda recursive sc kind qs body env.

Definition opened_parameters (recursive : bool) ps qs :=
  if recursive then exists t, ps = Param t "self" :: qs else ps = qs.

Lemma sub_parameters : forall recursive ps qs,
  opened_parameters recursive ps qs -> incl qs ps.
Proof.
  intros [] ps qs Eq.
  - destruct Eq as [t ->]. intros y H. now right.
  - change (ps = qs) in Eq. subst ps. apply incl_refl.
Qed.

Definition declared_lambda sc env ps r body g :=
  exists kind recursive qs, Text.lambda_result kernel_names sc r = Some kind /\
    opened_parameters recursive ps qs /\ g = Lambda recursive sc kind qs body env.

Lemma lambda_declared : forall sc env kind current t x cap ps r body k Q,
  W.declared x t (IEq (ELambda cap ps r body)) = true -> known sc env ->
  (forall g, declared_lambda sc env ps r body g -> known sc ((x,LFun g)::env) ->
    checked (k ((x,LFun g)::env)) Q) ->
  checked (execute sc kind current env (SDecl t x (IEq (ELambda cap ps r body))) k) Q.
Proof.
  intros * Decl Env Next. unfold W.declared in Decl.
  destruct (W.plain t); [apply negb_true_iff in Decl|].
  2: { destruct t; try discriminate Decl.
       match goal with args : list cty |- _ => destruct args as [|u [|v rest]] end; discriminate Decl. }
  cbn [Text.exec_stmt]. destruct (Text.lambda_result _ _ _) as [rk|] eqn:Kind;
    [|apply unbound_result, fault_result].
  assert (Add : forall recursive qs, opened_parameters recursive ps qs ->
    checked (k ((x,LFun (Lambda recursive sc rk qs body env))::env)) Q).
  { intros rec args Sub. apply Next.
    - exists rk,rec,args. exact (conj Kind (conj Sub eq_refl)).
    - apply locals_cons; [exact Env|exact Decl|exact I]. }
  destruct ps as [|[u name] qs]; [apply Add; reflexivity|].
  destruct (String.eqb_spec name "self") as [->|Other].
  - apply Add. exists u. reflexivity.
  - apply Add. reflexivity.
Qed.

Lemma lambda_local : forall sc env kind current t x cap ps r body k Q,
  W.declared x t (IEq (ELambda cap ps r body)) = true -> known sc env ->
  (forall g, local_lambda sc env ps r body g -> known sc ((x,LFun g)::env) ->
    checked (k ((x,LFun g)::env)) Q) ->
  checked (execute sc kind current env (SDecl t x (IEq (ELambda cap ps r body))) k) Q.
Proof.
  intros * Decl Env Next. apply lambda_declared; [exact Decl|exact Env|].
  intros g (kind' & rec & qs & Result & Form & Eq) Known.
  apply Next; [exists kind', rec, qs; exact (conj Result (conj (sub_parameters _ _ _ Form) Eq))|exact Known].
Qed.
End Calls.
