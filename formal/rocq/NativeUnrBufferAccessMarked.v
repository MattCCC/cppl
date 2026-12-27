(* Pushes whose operands are read from a selected input or an arithmetic
   row. Track the corresponding source name across the actual iteration. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection.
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



Definition field_push obj x field :=
  SExpr (ECall (EMember obj "push_back") [EArrow (EId x []) field]).
Definition row_push := SExpr (ECall (EMember (EId "facts" []) "push_back") [fact_term]).
Definition row_loop := SForRange fact_type ["fact"] rows_term.

Section Pushes.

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
Local Abbreviation region := (source_region f).
Local Abbreviation controls kind := (kind_control i a kind).
Local Abbreviation fully := (statement_permissions z path i a j f Found Linear NoMap).
Local Abbreviation step_at := (carries_on z path i a f n).
Local Abbreviation end_at := (finishes z path i a f n).

Hypothesis ScopeEq : sc = check_scope.

Lemma push_step : forall ns obj goal x field, W.direct check_scope obj = true ->
  In [EArrow (EId x []) field] (flat_map pushed kernel_functions) ->
  step_at (after_test goal x) ns (field_push obj x field).
Proof.
  intros * Direct Site kind Info cur env k Env Origin Scope Tail.
  assert (Selected : exists p, validation_pointer i a path p env x).
  { destruct goal; [exact Origin|]. destruct Origin as (p & Part & Local).
    exists p. exact (input_pointer _ _ _ _ _ _ Part Local). }
  destruct Selected as [p At]. cbn [field_push Text.exec_stmt]. eapply open_bind.
  - rewrite ScopeEq in Env |- *. exact (push_validation_field z path i a n env p x field obj
      Site Direct Linear (proj1 Env) At).
  - intros r _. exact (Tail env Env Origin).
Qed.

Lemma push_fact : forall ns, step_at (ParameterName "fact") ns row_push.
Proof.
  intros ns kind Info cur env k Env Origin Scope Tail.
  cbn [row_push Text.exec_stmt]. eapply open_bind.
  - rewrite ScopeEq in Env |- *. apply input_push; [exact (proj1 Env)|reflexivity|reflexivity|].
    now apply fact_operand.
  - intros r _. exact (Tail env Env Origin).
Qed.

Lemma loop_region : forall kind t xs e s, region kind (SForRange t xs e s) -> region kind s.
Proof.
  intros * [Names [Test [Site Values]]].
  cbn [stmt_binders] in Names.
  apply incl_app_inv in Names as [_ Names]. apply incl_app_inv in Names as [_ Names].
  apply andb_prop in Test as [_ Test].
  cbn [stmt_expressions] in Site.
  apply incl_app_inv in Site as [_ Site].
  exact (conj Names (conj Test (conj Site Values))).
Qed.

Lemma arithmetic_rows : forall ns s,
  end_at (ParameterName "fact") (binding_keys fact_type ["fact"] ns) s ->
  step_at (SelectorName "arithmetic") ns (row_loop s).
Proof.
  intros ns s Body kind Info cur env k Env Origin Scope Tail.
  pose proof (loop_region _ _ _ _ _ Info) as Part.
  specialize (Tail env Env Origin). destruct Origin as (p & Arg & Local).
  unfold row_loop. rewrite ScopeEq in Env |- *.
  eapply selected_range; [exact Linear|exact (proj1 Env)|exact Arg|exact Local| | |exact (Scope env)|exact Tail].
  - intros ls _. rewrite <- ScopeEq. apply (region_scope j f Found _ kind Part).
    intros. apply done_scope.
  - intros q ls Slot Bind. rewrite <- ScopeEq.
    apply (Body kind Part cur ls); [|exact (fact_binding i a _ _ _ Slot Bind)].
    rewrite ScopeEq. eapply range_names; [exact Env| |exact Bind|].
    + intros x [<-|[]]. reflexivity.
    + intros x Eq. injection Eq as <-. now left.
Qed.
End Pushes.
