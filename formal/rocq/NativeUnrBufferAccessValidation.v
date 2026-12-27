(* Connect the ordinary expression induction to calls whose third
   argument supplies the proposition. Remember exactly one name across
   each block and re-establish its origin after a selection or range. *)
(* Preserve the distinguished buffer along source control flow.
   Each recursive invocation uses the shorter suffix of the same
   execution. Loop iterations may reuse arbitrarily many call frames. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches NativeUnrBufferAccessGroups NativeUnrBufferAccessConstructionSites NativeUnrBufferAccessInduction
  NativeUnrBufferLexical NativeUnrBufferCountOrigin NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessPayloadSites
  NativeUnrBufferAccessPayloadBranch NativeUnrBufferAccessPayloadScope NativeUnrBufferAccessPayloadAssembly
  NativeUnrBufferAccessPayloadRows NativeUnrBufferAccessPayloadPush NativeUnrBufferAccessPayloadValidator
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadValidation.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints NativeUnrBufferSelector NativeUnrBufferAccessPayloadGuards NativeUnrBufferAccessTransfer.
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


Inductive input_name :=
| ParameterName (x : string)
| SelectorName (x : string)
| ValidatorRoot
| ValidatorChild (x : string).

Definition spelling h :=
  match h with
  | ParameterName x | SelectorName x | ValidatorChild x => x
  | ValidatorRoot => "proposition" end.
Definition input_at i a path h env :=
  match h with
  | ParameterName x => input_reference i env x
  | SelectorName x => exists p, argument_slot i p /\ pointer_local (Trace.on_path path) p env x
  | ValidatorRoot => validation_reference i a path env "proposition"
  | ValidatorChild x => exists p, validation_pointer i a path p env x
  end.

Lemma kept_input : forall i a path h env x l, input_at i a path h env -> spelling h <> x ->
  input_at i a path h ((x,l)::env).
Proof.
  intros * Name Away. apply String.eqb_neq in Away. destruct h as [u|u| |u]; cbn [spelling] in Away.
  - destruct Name as (p & t & Slot & At). exists p,t. split; [exact Slot|].
    cbn [assoc]. now rewrite Away.
  - destruct Name as (p & Slot & b & q & At & Origin). exists p. split; [exact Slot|].
    exists b,q. split; [|exact Origin]. cbn [assoc]. now rewrite Away.
  - destruct Name as (p & t & Slot & At). exists p,t. split; [exact Slot|].
    cbn [assoc]. now rewrite Away.
  - destruct Name as (p & b & q & At & Origin). exists p,b,q.
    split; [|exact Origin]. cbn [assoc]. now rewrite Away.
Qed.

Definition validator es := ECall (EFunction 320) es.
Definition directs h es :=
  match h,nth_error es 2 with
  | ParameterName x, Some (EId y []) =>
      String.eqb x "proposition" && String.eqb y "proposition"
  | ParameterName x, Some (EMember (EId y []) field) =>
      String.eqb x "fact" && String.eqb y "fact" && String.eqb field "proposition"
  | SelectorName x, Some (EUn UDeref (EArrow (EId y []) _))
  | ValidatorChild x, Some (EUn UDeref (EArrow (EId y []) _)) => String.eqb x y
  | _,_ => false end.

Lemma direct_source : forall i a path h env es, input_at i a path h env ->
  directs h es = true -> validation_source i a path env es.
Proof.
  intros * Name. unfold directs. destruct (nth_error es 2) as [e|] eqn:At;
    destruct h as [x|x| |x]; try discriminate.
  - destruct e; try discriminate.
    + destruct l; try discriminate. intros H. apply andb_prop in H as [X Y].
      apply String.eqb_eq in X,Y. subst. now apply PublicGoal.
    + destruct e; try discriminate. destruct l; try discriminate.
      intros H. apply andb_prop in H as [XY F]. apply andb_prop in XY as [X Y].
      apply String.eqb_eq in X,Y,F. subst. now apply ArithmeticFact.
  - destruct e; try discriminate. destruct u; try discriminate.
    destruct e; try discriminate. destruct e; try discriminate. destruct l; try discriminate.
    intros H. apply String.eqb_eq in H. subst. destruct Name as (p & Arg & From).
    eapply ProjectedGoal; [exact At|exact (input_pointer _ _ _ _ _ _ Arg From)].
  - destruct e; try discriminate. destruct u; try discriminate.
    destruct e; try discriminate. destruct e; try discriminate. destruct l; try discriminate.
    intros H. apply String.eqb_eq in H. subst. destruct Name as (p & From).
    eapply ProjectedGoal; eassumption.
Qed.

Definition valid_call f ns es :=
  W.expression (scope_of f) (validator es) && passing_at (scope_of f) ns 320 es &&
    forallb ordinary_term (listed es) && examined (scope_of f) ns es.

Section Validation.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable j : positive.
Variable f : func.
Local Abbreviation sc := (scope_of f).
Local Abbreviation ready := (scoped_names z path i a sc).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation test := (Text.test kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run := (evaluated sc).
Local Abbreviation gives := (permitted_result i a).
Hypothesis Found : kernel_function j = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.
Local Abbreviation handles := (bound_result i a n).
Local Abbreviation permits := (delivers i a n).
Local Abbreviation carried := (input_at i a path).

Lemma shorter_validators : validation_body z path i a n.
Proof.
  intros m Lt g s kind ls Called Source Kind Uses Walk Names State Input.
  apply (proj1 Calls m Lt 320%positive g Called s kind ls Source Kind Uses Walk Names State).
  split; [intros; discriminate|intros; exact Input].
Qed.

Lemma validation_value : forall ns env es, ready ns env ->
  incl (expressions (validator es)) (function_expressions f) ->
  valid_call f ns es = true -> validation_source i a path env es ->
  permits (run env (validator es)) (call_result i a (validator es)).
Proof.
  intros * Env Site Good Source. apply andb_prop in Good as [Good Test].
  apply andb_prop in Good as [Good Children]. apply andb_prop in Good as [Plain Pass].
  eapply invoke_validator; [exact Linear|exact shorter_validators|exact Source|exact Found|
    exact (Site _ (or_introl eq_refl))|exact (proj1 (proj2 Env))|exact (proj1 Env)|
    exact Plain|exact Pass|].
  destruct Calls as [R [I B]]. refine (site_child z path i a n j f ns env Found Env Linear NoMap R I B
    es _ Test). apply region_part; [|exact Children].
  intros e Here. apply Site. right. exact Here.
Qed.

Lemma validation_return : forall kind ns env cur es k,
  ready ns env -> source_region f kind (SReturn (Some (validator es))) ->
  valid_call f ns es = true -> validation_source i a path env es ->
  handles (execute sc kind cur env (SReturn (Some (validator es))) k) (kind_control i a kind).
Proof.
  intros * Env [_ [_ [Site _]]] Good Source. apply return_expression; [|exact I].
  eapply widen_result; [exact (validation_value _ _ _ Env Site Good Source)|].
  exact (call_permitted i a (validator es)).
Qed.

Lemma validation_binding : forall kind ns env cur es x k Q,
  ready ns env -> source_region f kind (SDecl TyAuto x (IEq (validator es))) ->
  valid_call f ns es = true -> validation_source i a path env es ->
  (forall ls, regular (k ls)) ->
  (forall l, ready (extend_names sc (SDecl TyAuto x (IEq (validator es))) ns) ((x,l)::env) ->
    handles (k ((x,l)::env)) Q) ->
  handles (execute sc kind cur env (SDecl TyAuto x (IEq (validator es))) k) Q.
Proof.
  intros * Env [Vars [_ [Site _]]] Good Source Scope Tail.
  eapply ordinary_declaration; [exact Found|exact (Vars _ (or_introl eq_refl))|reflexivity|
    reflexivity|exact (proj1 Env)| |intros; apply Scope|].
  - intros e [<-|[]]. exact (validation_value _ _ _ Env Site Good Source).
  - intros l Link New. apply Tail. eapply local_names; [reflexivity|reflexivity|reflexivity|
      exact Env|exact Link|exact New].
Qed.
End Validation.
