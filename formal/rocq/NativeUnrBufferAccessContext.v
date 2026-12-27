(* The marked calls pass context and limits on to reference-bearing
   constructors. Relate the two source names to their actual slots,
   independently of the evaluation order of the other operands. *)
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
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder NativeUnrBufferAccessFieldCalls NativeUnrBufferAccessLaunch NativeUnrBufferAccessSelfReturn.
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

Definition shared_name x := String.eqb x "context" || String.eqb x "limits".
Definition shared_actual e := match e with EId x [] => shared_name x | _ => false end.
Definition shared_pair p e :=
  if shared_name (par_name p) then shared_actual e else true.
Definition shared_slot slot p :=
  if shared_name (par_name p) then match slot with W.Ordinary => true | _ => false end else true.
Definition shared_site sc e :=
  match e with
  | ECall (EFunction j) es =>
    if W.transfers sc j es then
      match W.plan j, kernel_function j with
      | Some (_,slots), Some f =>
        let ps := fn_params f in
        W.aligned shared_slot slots ps && W.aligned shared_pair ps es &&
        existsb (String.eqb "context") (map par_name ps) &&
        existsb (String.eqb "limits") (map par_name ps)
      | _,_ => false
      end
    else true
  | _ => true end.

Lemma shared_sites : forallb (fun jf => at_heap_level (snd jf) ||
  forallb (shared_site (scope_of (snd jf))) (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem shared_arguments : forall j f k es, kernel_function j = Some f ->
  In (ECall (EFunction k) es) (function_expressions f) ->
  W.transfers (scope_of f) k es = true ->
  forall g code slots, kernel_function k = Some g -> W.plan k = Some (code,slots) ->
    W.aligned shared_slot slots (fn_params g) = true /\
    W.aligned shared_pair (fn_params g) es = true /\
    (forall x, shared_name x = true -> In x (map par_name (fn_params g))).
Proof.
  intros * Found Here Trans * Target Plan.
  pose proof (proj1 (W.function_uses _ _ Found)) as InF.
  pose proof (proj1 (forallb_forall _ _) shared_sites _ InF) as All. cbn [snd] in All.
  unfold kernel_function in Found. destruct (table_lookup _ _) as [h|]; [|discriminate].
  destruct (at_heap_level h) eqn:No; [discriminate|]. injection Found as ->.
  rewrite No in All. pose proof (proj1 (forallb_forall _ _) All _ Here) as Test.
  unfold shared_site in Test. rewrite Trans,Plan,Target in Test.
  apply andb_prop in Test as [Test Limits]. apply andb_prop in Test as [Test Context].
  apply andb_prop in Test as [Slots Actual]. split; [exact Slots|]. split; [exact Actual|].
  intros x Name. unfold shared_name in Name. apply orb_prop in Name as [C|L].
  - apply String.eqb_eq in C as ->. apply existsb_exists in Context as (s & InS & Eq).
    apply String.eqb_eq in Eq as ->. exact InS.
  - apply String.eqb_eq in L as ->. apply existsb_exists in Limits as (s & InS & Eq).
    apply String.eqb_eq in Eq as ->. exact InS.
Qed.

Definition preserved_names i a env :=
  forall x, shared_name x = true -> writable_name i a env x.

Lemma shared_choice : forall x, shared_name x = true -> x = "context" \/ x = "limits".
Proof.
  intros x Name. unfold shared_name in Name.
  apply orb_prop in Name as [C|L]; apply String.eqb_eq in C || apply String.eqb_eq in L; auto.
Qed.

Lemma public_preserved : forall i a c p e l,
  write_place i a c -> write_place i a l -> preserved_names i a (public_names c p e l).
Proof.
  intros * C L x Name. destruct (shared_choice _ Name) as [->| ->].
  - exists c. split; [eexists; right; reflexivity|exact C].
  - exists l. split; [eexists; right; reflexivity|exact L].
Qed.

Section Transfers.
Context {track : route}.
Variable z : O.ghost * drawing.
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

Definition at_shared es d r :=
  forall e, nth_error es d = Some e -> shared_actual e = true -> mutable r.

Lemma actual_preserved : forall sc env es d e, preserved_names i a env ->
  nth_error es d = Some e -> runs (evaluated sc env e) gives ->
  runs (evaluated sc env e) (fun r => gives r /\ at_shared es d r).
Proof.
  intros * Names At Child K k Catch Next.
  destruct (shared_actual e) eqn:Shared.
  - assert (Name : actual_name e = true /\ from_name i a sc env e).
    { destruct e; try discriminate Shared.
      match goal with args : list cty |- _ => destruct args; [|discriminate Shared] end.
      split; [|left; exact (Names _ Shared)].
      destruct (shared_choice _ Shared) as [->| ->]; reflexivity. }
    destruct (name_delivery z i a n sc env e (proj1 Name) (proj2 Name)) as [_ Deliver].
    apply (Deliver K k Catch). intros r [Good Write].
    apply Next. exact (conj Good (fun _ _ _ => Write)).
  - apply (Child K k Catch). intros r Good. apply Next. split; [exact Good|].
    intros u Found. rewrite At in Found. injection Found as <-. rewrite Shared. discriminate.
Qed.

Lemma target_from_position : forall sc env es slots ps d p r,
  W.aligned shared_slot slots ps = true -> W.aligned shared_pair ps es = true ->
  nth_error ps d = Some p ->
  W.delivered sc env es slots (fun d r => gives r /\ at_shared es d r) d r ->
  needs_target i a shared_name p r.
Proof.
  intros * Slots Actual At (e & use & E & U & _ & Value) Need _.
  destruct (proj2 (W.aligned_at _ _ _ _ _ Slots) d p At) as (slot & S & Named).
  destruct (proj2 (W.aligned_at _ _ _ _ _ Actual) d e E) as (q & Q & Pass).
  rewrite At in Q. injection Q as <-. rewrite U in S. injection S as <-.
  unfold shared_slot in Named. unfold shared_pair in Pass. rewrite Need in Named,Pass.
  destruct use; try discriminate Named. exact (proj2 Value e E Pass).
Qed.

(* This is the recursive entry contract. The call contributes a strict
   decrease, not a bound on the number of recursive calls. *)
Definition shared_binding j :=
  forall code slots args, W.plan j = Some (code,slots) -> List.length args = List.length slots ->
    forall ret K s G sigma, NativeUnrBufferDistance.pending i a n G sigma
      (Running (Invoke (variant (mk_limit marks) j code) args ret) K s) ->
  forall m, m < n -> forall f stmt kind env,
    kernel_function j = Some f -> fn_class f = "" ->
    fn_body f = Some stmt -> kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true ->
    named (scope_of f) env -> binds_names (map par_name (fn_params f)) [] env ->
    preserved_names i a env -> ordinary_bindings i a slots (fn_params f) args env ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) (kind_result i a kind).

Definition shared_body j :=
  forall m, m < n -> forall f stmt kind env,
    kernel_function j = Some f -> fn_class f = "" ->
    fn_body f = Some stmt -> kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true ->
    named (scope_of f) env -> binds_names (map par_name (fn_params f)) [] env ->
    preserved_names i a env ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) (kind_result i a kind).

Theorem transfer_identified : forall j f env k es, kernel_function j = Some f ->
  In (ECall (EFunction k) es) (function_expressions f) ->
  locals z i a (scope_of f) env -> preserved_names i a env ->
  W.expression (scope_of f) (ECall (EFunction k) es) = true ->
  W.transfers (scope_of f) k es = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true ->
    runs (evaluated (scope_of f) env e) gives) ->
  shared_binding k -> runs (evaluated (scope_of f) env (ECall (EFunction k) es))
    (call_result i a (ECall (EFunction k) es)).
Proof.
  intros * Found Here Env Names Check Transfer Child Body.
  pose proof (shared_arguments _ _ _ _ Found Here Transfer) as Sites.
  apply (bound_expression z i a n shared_name _ (at_shared es) _ _ _ _ Env Check Transfer).
  - intros d e At Use. apply actual_preserved; [exact Names|exact At|].
    exact (Child _ (nth_error_In _ _ At) Use).
  - intros g code slots d p r G Plan At Arg.
    destruct (Sites _ _ _ G Plan) as [Slots [Actual _]].
    exact (target_from_position _ _ _ _ _ _ _ _ Slots Actual At Arg).
  - intros code slots args Plan Len Supply ret K s H sigma Try.
    intros m Less g stmt kind ls G Class S Kind Uses Params Bind Installed Bound.
    rewrite (proj1 (call_kind _ _ _ _ _ es G Kind)).
    apply (Body code slots args Plan Len ret K s H sigma Try m Less g stmt kind ls G Class S Kind Uses Params Bind).
    + destruct (Sites _ _ _ G Plan) as [_ [_ Present]].
      intros x Name. apply Installed; [exact Name|left; now apply Present].
    + exact Bound.
Qed.

Theorem transfer_shared : forall j f env k es, kernel_function j = Some f ->
  In (ECall (EFunction k) es) (function_expressions f) ->
  locals z i a (scope_of f) env -> preserved_names i a env ->
  W.expression (scope_of f) (ECall (EFunction k) es) = true ->
  W.transfers (scope_of f) k es = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true ->
    runs (evaluated (scope_of f) env e) gives) ->
  shared_body k -> runs (evaluated (scope_of f) env (ECall (EFunction k) es))
    (call_result i a (ECall (EFunction k) es)).
Proof.
  intros * Found Here Env Names Check Transfer Child Body.
  eapply transfer_identified; [exact Found|exact Here|exact Env|exact Names|exact Check|exact Transfer|exact Child|].
  intros code slots args Plan Len ret K s H sigma Try m Less g stmt kind ls G Class S Kind Uses Params Bind Installed _.
  exact (Body m Less g stmt kind ls G Class S Kind Uses Params Bind Installed).
Qed.
End Transfers.
