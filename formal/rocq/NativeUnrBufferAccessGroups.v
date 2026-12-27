(* A selected case or handler inherits the same pre-entry names. The
   statement proof covers all groups, including fall-through and throws. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches.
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


Section Groups.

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
Local Abbreviation performs := (executes_at z path i a f).
Local Abbreviation support := (nested_calls z path i a).
Local Abbreviation inside := (nested_stmt z path i a f).

Lemma execute_switch : forall e gs,
  Forall (fun g => performs (snd g)) gs -> performs (SSwitch e gs).
Proof.
  intros * Cases kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [_ Names].
  apply andb_prop in Test as [_ Test].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Here Site].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. rewrite forallb_app in Ord.
  apply andb_prop in Ord as [_ Ord]. apply andb_prop in Safe as [Valid Safe].
  apply andb_prop in Use as [Demand Use].
  cbn [Text.exec_stmt].
  eapply open_bind; [exact (expression_at z path i a j f Found Linear NoMap n Calls ns env e
    Env Here Demand Valid)|]. intros r Good.
  eapply open_bind; [apply read_result; exact Good|]. intros v _.
  apply then_flow; [|exact (Scope env)|exact (Tail env Env)].
  apply switch_flow. unfold returns_of in Values. cbn [simple_statements] in Values.
  induction Cases as [|[ls s] gs Pass _ IH]; [intros g H; contradiction|].
  cbn beta iota in Names,Site,Values,Ord. apply incl_app_inv in Names as [N Names].
  apply andb_prop in Test as [T Test]. apply Forall_app in Site as [_ Site].
  apply Forall_app in Site as [S Site]. rewrite !forallb_app in Ord.
  apply andb_prop in Ord as [_ Ord]. apply andb_prop in Ord as [D Ord].
  apply andb_prop in Safe as [V Safe]. apply andb_prop in V as [_ V].
  apply andb_prop in Use as [U Use].
  intros g [<-|Member].
  - assert (Code : regular_code f kind ns s).
    { split; [|exact (conj D (conj V U))]. exact (conj N (conj T (conj S
        (fun H => Values (in_or_app _ _ _ (or_introl H)))))). }
    split; [exact (regular_inner j f Found _ _ _ Code cur env)|
      exact (inside s Pass kind ns Code n Calls cur env Env)].
  - apply IH; try assumption. intros H. exact (Values (in_or_app _ _ _ (or_intror H))).
Qed.

Lemma execute_try : forall s hs, performs s ->
  Forall (fun h => performs (snd h)) hs -> performs (STry s hs).
Proof.
  intros * Step Cases kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Ns Names].
  apply andb_prop in Test as [Test _]. apply andb_prop in Test as [Ts Test].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Ss Site].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. rewrite forallb_app in Ord.
  apply andb_prop in Ord as [Os Ord]. apply andb_prop in Safe as [Vs Safe].
  apply andb_prop in Use as [Us Use].
  assert (Code : regular_code f kind ns s).
  { split; [|exact (conj Os (conj Vs Us))]. exact (conj Ns (conj Ts (conj Ss
      (fun H => Values (in_or_app _ _ _ (or_introl H)))))). }
  cbn [Text.exec_stmt]. apply then_flow; [|exact (Scope env)|exact (Tail env Env)].
  apply try_flow; [exact (inside s Step kind ns Code n Calls cur env Env)|].
  unfold returns_of in Values. cbn [simple_statements] in Values.
  intro ex. induction Cases as [|[t u] hs Pass _ IH]; [intros h H; contradiction|].
  cbn beta iota in Names,Site,Values,Ord. apply incl_app_inv in Names as [N Names].
  apply andb_prop in Test as [T Test]. apply Forall_app in Site as [S Site].
  rewrite forallb_app in Ord. apply andb_prop in Ord as [D Ord].
  apply andb_prop in Safe as [V Safe]. apply andb_prop in Use as [U Use].
  intros h [<-|Member].
  - assert (Body : regular_code f kind ns u).
    { split; [|exact (conj D (conj V U))]. exact (conj N (conj T (conj S
        (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl H)))))))). }
    exact (inside u Pass kind ns Body n Calls (Some ex) env Env).
  - apply IH; try assumption. intros H. apply Values. apply in_or_app.
    apply in_app_or in H as [Here|There]; [now left|right; apply in_or_app; now right].
Qed.

Theorem statement_permissions : forall s, performs s.
Proof.
  apply (stmt_cases (fun _ => True) performs (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros kind ns _ n Calls cur env k Env Scope Tail. exact (Tail env Env).
  - intros u v First Next. exact (execute_sequence z path i a j f Found u v First Next).
  - intros u Inner. exact (execute_block z path i a f u Inner).
  - intros e _. exact (execute_expression z path i a j f Found Linear NoMap e).
  - intros t x rhs _. exact (execute_declaration z path i a j f Found Linear NoMap t x rhs).
  - intros t xs e _. exact (execute_bind z path i a j f Found Linear NoMap t xs e).
  - intros x t kind ns [_ [_ [Safe _]]] n Calls cur env k Env Scope Tail.
    eapply alias_names; [exact Env|exact Safe|exact Tail].
  - intros kind ns _ n Calls cur env k Env Scope Tail. exact (Tail env Env).
  - intros o _. exact (execute_return z path i a j f Found Linear NoMap o).
  - intros es _. exact (execute_return_list z path i a j f Found Linear NoMap es).
  - intros flag first c yes no F _ Y N. exact (execute_if z path i a j f Found Linear NoMap _ _ _ _ _ F Y N).
  - intros c s _ Step. exact (execute_while z path i a j f Found Linear NoMap c s Step).
  - intros first c inc s First _ _ Step. exact (execute_for z path i a j f Found Linear NoMap _ c inc _ First Step).
  - intros t xs e s _ Step. exact (execute_range z path i a j f Found Linear NoMap t xs e _ Step).
  - intros e gs _ Cases. exact (execute_switch e gs Cases).
  - intros kind ns _ n Calls cur env k Env Scope Tail. apply control_done. exact I.
  - intros kind ns _ n Calls cur env k Env Scope Tail. apply control_done. exact I.
  - intros o _. exact (execute_throw z path i a f o).
  - intros s hs Step Cases. exact (execute_try s hs Step Cases).
Qed.

Theorem regular_body : forall s kind ns, regular_code f kind ns s ->
  forall n, support n -> forall env, ready ns env ->
  bound_result i a n (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind s env) (kind_result i a kind).
Proof.
  intros * Code n Calls env Env. apply body_kind.
  exact (inside s (statement_permissions s) kind ns Code n Calls None env Env).
Qed.
End Groups.
