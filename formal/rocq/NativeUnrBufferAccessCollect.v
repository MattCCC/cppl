(* Resolve all ordinary initializer and condition demands within the
   current bound. Table projections use the history of the copied
   member, which is not the allocation of an independent container. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations.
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

Lemma term_index_shape : forall e, term_index e = true -> exists key, e = EIndex term_receiver key.
Proof.
  intros e. destruct e; try discriminate. destruct e1; try discriminate.
  destruct e1; try discriminate. destruct l; try discriminate.
  intro Test. apply andb_prop in Test as [Name Field].
  apply String.eqb_eq in Name, Field. subst. eexists. reflexivity.
Qed.

Section Expressions.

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

Variable j : positive.
Variable f : func.
Variable ns : names_at.
Variable env : links.
Local Abbreviation sc := (scope_of f).
Local Abbreviation actual := (observed z path i a n ns sc env).
Local Abbreviation run := (evaluated sc env).
Local Abbreviation ready := (scoped_names z path i a sc).
Hypothesis Found : kernel_function j = Some f.
Hypothesis Before : ready ns env.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Hypothesis Resume : shorter_bodies z path i a n.
Hypothesis Fields : shorter_initializers z path i a n.
Hypothesis Blocks : shorter_blocks z path i a n.

Lemma at_site : forall e, source_term f e -> examine sc ns e = true ->
  W.expression sc e = true -> actual e.
Proof.
  destruct Before as [Env [State Calls]].
  exact (expression_permissions z path i a n j f ns env Found Linear
    (compared_bodies z path i a n Resume) NoMap State Env Calls Resume Fields Blocks).
Qed.

Lemma site_value : forall e, source_term f e -> examine sc ns e = true ->
  W.expression sc e = true -> runs (run e) gives.
Proof.
  intros * Site Use Plain. exact (observed_result z path i a n _ _ _ _ (at_site _ Site Use Plain)).
Qed.

Lemma site_child : forall es, source_part f (listed es) -> examined sc ns es = true ->
  forall e, In e es -> W.expression sc e = true -> actual e.
Proof.
  induction es as [|u us IH]; intros Part Test e Here; [contradiction|].
  apply andb_prop in Test as [X Y]. apply Forall_app in Part as [A B].
  destruct Here as [<-|H].
  - exact (at_site _ A X).
  - exact (IH B Y _ H).
Qed.

Lemma site_list : forall es, source_part f (listed es) -> examined sc ns es = true ->
  forallb (W.expression sc) es = true -> forall e, In e es -> actual e.
Proof.
  intros * Part Test Plain e Here. apply (site_child es Part Test e Here).
  exact (proj1 (forallb_forall _ _) Plain e Here).
Qed.

Lemma source_declaration : forall kind current t x rhs k Q,
  In (x,t) (function_binders f) -> source_part f (init_expressions rhs) ->
  W.statement sc (SDecl t x rhs) = true -> walk sc ns (SDecl t x rhs) = true ->
  (forall key, rhs = IEq (EIndex term_receiver key) -> reference_write x t = true ->
    direct_target ns term_receiver = true ->
    runs (run key) gives -> runs (run (EIndex term_receiver key)) target) ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, ready (extend_names sc (SDecl t x rhs) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SDecl t x rhs) k) Q.
Proof.
  intros * Here Part Safe Use Index Scope Tail.
  apply andb_prop in Safe as [Decl Plain]. apply andb_prop in Use as [Want Demand].
  eapply declare_names; [exact Found|exact Before|exact Here|exact Decl|exact Want|
    |exact Scope|exact Tail].
  destruct rhs as [|e|es|es]; [intros u []| |exact (site_list _ Part Demand Plain)|
    exact (site_list _ Part Demand Plain)].
  pose proof (at_site e Part Demand Plain) as Get.
  refine (conj Part (conj Demand (conj Get _))). intro Write.
  unfold write_initializer in Want. rewrite Write in Want.
  apply orb_true_iff in Want as [Direct|Special]; [exact (proj2 Get Direct)|].
  apply andb_prop in Special as [Form Base]. destruct (term_index_shape _ Form) as [key ->].
  apply Index; [reflexivity|exact Write|exact Base|].
  apply Forall_inv_tail, Forall_app in Part as [_ Key].
  exact (site_value _ Key (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ Demand))))
    (proj2 (andb_prop _ _ Plain))).
Qed.

Lemma source_test : forall c k Q,
  (forall t x e, c = CDecl t x e -> In (x,t) (function_binders f)) ->
  source_part f (condition_expressions c) -> W.condition_test sc c = true ->
  (match c with CExpr e | CDecl _ _ e => examine sc ns e end) = true ->
  (forall ls b, @linked stack_only unobserved ls -> regular (k ls b)) ->
  (forall ls b, ready (tested_names c ns) ls -> checked (k ls b) Q) ->
  checked (Text.test kernel_names kernel_global kernel_layout kernel_tables marks
    sc env c k) Q.
Proof.
  intros [e|t x e] k Q Here Site Safe Use Scope Tail.
  - cbn [Text.test]. eapply open_bind; [exact (site_value _ Site Use Safe)|].
    intros r Good. eapply open_bind; [apply A.truth_result; exact Good|].
    intros b _. exact (Tail _ b Before).
  - apply andb_prop in Safe as [Plain Valid].
    eapply conditional_names; [exact Found|exact Before|exact (Here _ _ _ eq_refl)|exact Plain|
      exact (site_value _ Site Use Valid)|exact Scope|exact Tail].
Qed.
End Expressions.
