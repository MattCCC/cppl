(* Connect the source demands for destinations and reference arguments to
   the positions retained by the machine, including reordered operands. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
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

Module Trace := NativeUnrBufferOperandOrigin.

Section Destinations.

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

Definition observed ns sc env e :=
  runs (evaluated sc env e) (returns e) /\
  (direct_target ns e = true -> runs (evaluated sc env e) target).

Lemma observed_result : forall ns sc env e,
  observed ns sc env e -> runs (evaluated sc env e) gives.
Proof.
  intros * [Read _]. eapply widen_result; [exact Read|].
  intros r H. exact (call_permitted _ _ e r H).
Qed.

Lemma moving_argument : forall sc env ts e, known sc env ->
  assoc "std::move" env = None -> runs (evaluated sc env e) target ->
  runs (evaluated sc env (ECall (EId "std::move" ts) [e])) target.
Proof.
  intros * Env Global Get. unfold evaluated. cbn [Text.eval]. rewrite Global.
  apply type_arguments_result.
  - intros x p At. exact (proj2 Env x _ At).
  - intro us. eapply positioned_actuals with (P:=fun _ => target).
    + intros d u At. apply nth_error_In, filter_In in At as [[<-|[]] _]. exact Get.
    + intros rs Len All. unfold call_arguments in Len. cbn [filter] in Len.
      destruct rs as [|[v|p|p] [|r rs]]; try apply fault_result;
        try (destruct (negb (Text.drops_self env e)); discriminate Len).
      all: destruct All as [[Good Place] _]; apply done_result; split;
        [first [exact Good|exact (Place eq_refl _ eq_refl)]|intros _ q Eq; discriminate].
Qed.

Lemma materialized_target : forall sc env e, materialized e = true ->
  runs (evaluated sc env e) (returns e) -> runs (evaluated sc env e) target.
Proof.
  intros * Temp Get. eapply widen_result; [exact Get|]. intros r Good.
  split; [exact (call_permitted _ _ e _ Good)|]. intros _ p ->.
  unfold call_result in Good. rewrite Temp in Good. destruct (self_call e); contradiction.
Qed.

Definition dependencies sc env e :=
  match e with
  | EIndex _ key => runs (evaluated sc env key) gives
  | EBraced _ _ | ECall (EFunction _) _ => runs (evaluated sc env e) (returns e)
  | ECall (EId name _) [u] => name = "std::move" -> runs (evaluated sc env u) target
  | _ => True end.

Lemma identifier_result : forall ns sc env x, state_ok ns env -> known sc env ->
  W.expression sc (EId x []) = true -> direct_target ns (EId x []) = true ->
  runs (evaluated sc env (EId x [])) target.
Proof.
  intros * State Env Plain Right. apply andb_prop in Right as [Use Name].
  apply target_identifier; [exact Env|now apply negb_true_iff|now apply negb_true_iff|].
  exact (reference_use z path i a _ _ _ _ State Use).
Qed.

Theorem direct_result : forall ns sc env e, Trace.linear i z path -> comparative ->
  state_ok ns env -> known sc env -> W.expression sc e = true -> direct_target ns e = true ->
  dependencies sc env e -> runs (evaluated sc env e) target.
Proof.
  intros * Linear Calls State Env Plain Use Children.
  destruct e; try discriminate Use.
  - destruct l; try discriminate Use. exact (identifier_result _ _ _ _ State Env Plain Use).
  - destruct e; try discriminate Use. destruct l; try discriminate Use.
    apply target_member. exact (identifier_result _ _ _ _ State Env Plain Use).
  - destruct e1; try discriminate Use. destruct l; try discriminate Use.
    apply andb_prop in Use as [Name Own]. apply orb_true_iff in Name.
    assert (Ordinary : String.eqb s "std::is_same_v" = false /\ W.expression sc (EId s []) = true).
    { apply andb_prop in Plain as [Base _]. apply orb_true_iff in Base as [Normal|Direct].
      - split; [destruct Name as [Name|Name]; apply String.eqb_eq in Name; now subst s|exact Normal].
      - destruct (W.direct_name _ _ Direct) as (x & Eq & _ & Names & _).
        injection Eq as <-. destruct Name as [Name|Name]; apply String.eqb_eq in Name;
          subst s; destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate. }
    destruct (known_owner z path i a _ _ _ State Own) as (b & Bind & Write & Birth).
    eapply widen_result; [exact (indexed_cell z path i a n b sc env s e2 Linear Birth Write Bind
      (proj1 Ordinary) (unmarked_object sc env _ (proj2 Ordinary)) Calls Children)|].
    intros r [Good Right]. exact (conj Good (fun _ => Right)).
  - destruct e; try discriminate Use.
    2: { apply materialized_target; [exact Use|exact Children]. }
    destruct l as [|u [|v rest]]; try discriminate Use.
    apply andb_prop in Use as [Name Absent]. apply String.eqb_eq in Name. subst s.
    apply moving_argument; [exact Env| |exact (Children eq_refl)].
    specialize (State "std::move"). destruct (assoc "std::move" ns); [discriminate Absent|exact State].
  - apply materialized_target; [exact Use|exact Children].
  - destruct u; try discriminate Use. destruct e; try discriminate Use.
    + apply target_this. exact (this_write z path i a _ _ State Use).
    + destruct l; try discriminate Use. apply andb_prop in Use as [Own Name].
      apply negb_true_iff in Name.
      destruct (known_owner z path i a _ _ _ State Own) as (b & Bind & Write & Birth).
      eapply widen_result; [exact (indirect_name z path i a n b sc env s Linear Birth Write Name Bind)|].
      intros r [Good Right]. exact (conj Good (fun _ => Right)).
Qed.

Lemma suitable_at : forall j f ns ps es d p e, suitable j f ns ps es = true ->
  nth_error ps d = Some p -> nth_error es d = Some e ->
  write_param j f (par_name p) = true -> is_reference (par_type p) = true ->
  direct_target ns e = true.
Proof.
  intros j f ns ps. induction ps as [|q ps IH]; intros [|u es] [|d] p e Use Param Arg Need Ref;
    try discriminate Param; try discriminate Arg.
  - injection Param as <-. injection Arg as <-.
    apply andb_prop in Use as [Here _]. now rewrite Need, Ref in Here.
  - apply andb_prop in Use as [_ More]. exact (IH _ _ _ _ More Param Arg Need Ref).
Qed.

Theorem supply_actuals : forall j f ns sc env es, kernel_function j = Some f ->
  W.transfers sc j es = false -> state_ok ns env -> passing_at sc ns j es = true ->
  (forall e, In e es -> observed ns sc env e) ->
  operands_at (track:=Via path) z i a n (write_param j f) f sc env es.
Proof.
  intros * Found Ordinary State Pass Each. unfold passing_at in Pass.
  rewrite Ordinary, Found in Pass. apply andb_prop in Pass as [Keep Ready].
  intros d e At. rewrite (actuals_retained z path i a _ _ _ State Keep) in At.
  specialize (Each e (nth_error_In _ _ At)).
  destruct (direct_target ns e) eqn:Right.
  - eapply widen_result; [exact (proj2 Each Right)|].
    intros r [Good Write]. split; [exact Good|]. intros p _ _ _. exact (Write eq_refl).
  - eapply widen_result; [exact (observed_result _ _ _ _ Each)|].
    intros r Good. split; [exact Good|]. intros p Param Need Ref.
    rewrite (suitable_at _ _ _ _ _ _ _ _ Ready Param At Need Ref) in Right. discriminate.
Qed.
End Destinations.
