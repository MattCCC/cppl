(* Link a validator in an initializer and a selector in the test to their branch executions. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation.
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


Lemma branch_regions : forall f kind flag first c yes no,
  source_region f kind (SIf flag first c yes no) ->
  source_region f kind first /\ @condition_ok stack_only unobserved c = true /\
  incl (condition_expressions c) (function_expressions f) /\
  source_region f kind yes /\ source_region f kind no.
Proof.
  intros * [Names [Test [Site Values]]].
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Nf Names].
  apply incl_app_inv in Names as [_ Names]. apply incl_app_inv in Names as [Ny Nn].
  apply andb_prop in Test as [Test Tn]. apply andb_prop in Test as [Test Ty].
  apply andb_prop in Test as [Tf Tc].
  cbn [stmt_expressions] in Site. apply incl_app_inv in Site as [Sf Site].
  apply incl_app_inv in Site as [Sc Site]. apply incl_app_inv in Site as [Sy Sn].
  split.
  - exact (conj Nf (conj Tf (conj Sf (fun H => Values (in_or_app _ _ _ (or_introl H)))))).
  - split; [exact Tc|]. split; [exact Sc|]. split.
    + exact (conj Ny (conj Ty (conj Sy
        (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl H)))))))).
    + exact (conj Nn (conj Tn (conj Sn
        (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror H)))))))).
Qed.

Definition test_at f ns e := forallb ordinary_term (expressions e) &&
  examine (scope_of f) ns e && W.expression (scope_of f) e.

Definition source_of_test (goal : bool) := if goal then "proposition" else "proof".
Definition before_test (goal : bool) := if goal then ValidatorRoot else ParameterName "proof".
Definition after_test (goal : bool) x := if goal then ValidatorChild x else SelectorName x.

Section Tests.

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

Lemma evaluation_test : forall ns env e, ready ns env ->
  incl (expressions e) (function_expressions f) -> test_at f ns e = true ->
  permits (run env e) gives.
Proof.
  intros * Env Site Good. apply andb_prop in Good as [C Valid].
  apply andb_prop in C as [Named Walk].
  exact (expression_at z path i a j f Found Linear NoMap n Calls ns env e Env
    (region_part f _ Site Named) Walk Valid).
Qed.

(* The initializer can validate a goal. Its temporary remains in scope
   through the condition and either selected branch. *)
Lemma tested_step : forall h ns flag first e yes no, step_at h ns first ->
  let ns' := extend_names sc first ns in
  test_at f ns' e = true -> end_at h ns' yes -> end_at h ns' no ->
  step_at h ns (SIf flag first (CExpr e) yes no).
Proof.
  intros * First ns' Good Yes No kind Info cur env k Env Origin Scope Tail.
  destruct (branch_regions _ _ _ _ _ _ _ Info) as (F & T & E & Y & N).
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env Origin)].
  apply (First kind F cur env _ Env Origin).
  - intro ls. apply test_scope; [discriminate 1|exact T|apply ordinary_links|]. intros ls' [|] _.
    + apply (region_scope j f Found _ kind Y). intros. apply done_scope.
    + apply (region_scope j f Found _ kind N). intros. apply done_scope.
  - intros ls Next Source. cbn [Text.test].
    eapply open_bind; [exact (evaluation_test ns' _ _ Next E Good)|]. intros r R.
    eapply open_bind; [now apply A.truth_result|]. intros [|] _.
    + exact (Yes kind Y cur _ Next Source).
    + exact (No kind N cur _ Next Source).
Qed.

Lemma selected_step : forall ns flag name goal x ty yes no,
  sc = check_scope -> assoc "std::get_if" ns = None -> assoc name ns = None ->
  resolved kernel_names check_scope (TyName name []) = Some ty ->
  W.named check_scope x = false ->
  let c := selected_test name (source_of_test goal) x in
  let ns' := tested_names c ns in
  end_at (after_test goal x) ns' yes -> end_at (after_test goal x) ns' no ->
  step_at (before_test goal) ns (SIf flag SSkip c yes no).
Proof.
  intros * Eq Fun Class TypeOf Plain c ns' Yes No kind Info cur env k Env Origin Scope Tail.
  destruct (branch_regions _ _ _ _ _ _ _ Info) as (_ & _ & _ & Y & N).
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env Origin)].
  intros K ret Catch Next RetScope. rewrite Eq in Env |- *.
  unfold c. eapply (reference_condition z path i a n
    (if goal then validation_slot i a path else argument_slot i)); [exact Env|exact Catch|exact Fun|
      exact Class| | | |exact TypeOf|exact Plain|].
  - destruct goal; exact Origin.
  - destruct goal; [exact (validation_visible _ _ _)|].
    intros p [Old|[New _]]; [now right|now left].
  - destruct goal; [now right|now left].
  - intros p b ls Part Fresh Pointer bit.
    assert (Selected : carried (after_test goal x) ls).
    { destruct goal; exists p; [exact (projected_validation _ _ _ _ _ _ Part Pointer)|now split]. }
    rewrite <- Eq in Fresh |- *. destruct bit.
    + apply (Yes kind Y cur ls Fresh Selected); [now apply catch_automatic| |intros u; exact (RetScope u)].
      intros u Value. apply protect_leave. exact (Next u Value).
    + apply (No kind N cur ls Fresh Selected); [now apply catch_automatic| |intros u; exact (RetScope u)].
      intros u Value. apply protect_leave. exact (Next u Value).
Qed.
End Tests.
