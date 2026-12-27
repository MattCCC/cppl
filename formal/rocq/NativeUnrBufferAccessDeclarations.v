(* Transfer the environment through each source declaration. Only a
   reference used as a destination needs authority on its initializer. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation.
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

Section Declaration.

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

Lemma held_names : forall kind current t x rhs k Q,
  In (x,t) (function_binders f) -> W.plain t = false -> W.declared x t rhs = true ->
  (forall ls, ready (extend_names sc (SDecl t x rhs) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SDecl t x rhs) k) Q.
Proof.
  intros * Here Mark Decl Tail.
  eapply marked_local_flow; [exact Found|exact Here|exact Mark|exact Decl|].
  intros b u Handle. apply Tail. cbn [extend_names]. unfold local_type_role. rewrite Mark.
  apply fresh_read; [exact Before| |intros; discriminate].
  apply locals_cons; [exact (proj1 Before)|exact I|].
  cbn [local_right]. now rewrite (binder_mark _ _ _ _ Found Here), Mark.
Qed.

Lemma lambda_names : forall kind current t x cap ps r body k Q,
  W.plain t = true -> W.declared x t (IEq (ELambda cap ps r body)) = true ->
  source_term f (ELambda cap ps r body) ->
  examine sc ns (ELambda cap ps r body) = true ->
  (forall ls, ready (extend_names sc (SDecl t x (IEq (ELambda cap ps r body))) ns) ls ->
    checked (k ls) Q) ->
  checked (execute sc kind current env (SDecl t x (IEq (ELambda cap ps r body))) k) Q.
Proof.
  intros * Plain Decl Site Demand Tail.
  eapply lambda_declared; [exact Decl|exact (proj1 Before)|].
  intros g Created New. apply Tail. cbn [extend_names]. unfold local_type_role. rewrite Plain.
  eapply scope_cons; [exact Before|exact New| |exact I].
  intros v Eq. injection Eq as <-. destruct Before as [Env [State Calls]].
  exact (capture_local z path i a _ _ _ _ _ _ _ _ _ Found
    (proj1 (site_head _ _ Site)) (proj2 (andb_prop _ _ Demand)) State Env Calls Created).
Qed.

Lemma written_names : forall kind current t x e k Q,
  In (x,t) (function_binders f) -> W.plain t = true -> D.data_init (IEq e) = true ->
  reference_write x t = true -> runs (run e) target ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, ready (extend_names sc (SDecl t x (IEq e)) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SDecl t x (IEq e)) k) Q.
Proof.
  intros * Here Plain Data Write Init Scope Tail.
  assert (Ref : is_reference t = true) by (destruct t; first [discriminate Write|reflexivity]).
  pose proof (binder_mark _ _ _ _ Found Here) as Name. rewrite Plain in Name.
  eapply target_reference; [exact Plain|exact Ref|exact Data|exact Name|exact (proj1 Before)|
    exact Init|exact Scope|].
  intros u p Right New. apply Tail. cbn [extend_names].
  rewrite (local_mode _ _ _ _ Plain Data), Ref, Write. now apply fresh_reference.
Qed.

Definition collects t x rhs :=
  match rhs with
  | IEq e => source_term f e /\ examine sc ns e = true /\ actual e /\
      (reference_write x t = true -> runs (run e) target)
  | _ => forall e, In e (init_terms rhs) -> actual e
  end.

Theorem declare_names : forall kind current t x rhs k Q,
  In (x,t) (function_binders f) -> W.declared x t rhs = true ->
  write_initializer ns t x rhs = true -> collects t x rhs ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, ready (extend_names sc (SDecl t x rhs) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SDecl t x rhs) k) Q.
Proof.
  intros * Here Decl Want Init Scope Tail.
  destruct (W.plain t) eqn:Plain; [|eapply held_names; eassumption].
  destruct (D.data_init rhs) eqn:Data.
  2: { destruct rhs as [|e| |]; try discriminate Data. destruct e; try discriminate Data.
       destruct Init as [Source [Use _]]. eapply lambda_names; eassumption. }
  destruct (reference_write x t) eqn:Write.
  - unfold write_initializer in Want. rewrite Write in Want.
    destruct rhs as [|e| |]; try discriminate Want.
    destruct Init as [_ [_ [_ Right]]].
    eapply written_names; [exact Here|exact Plain|exact Data|exact Write|now apply Right|
      exact Scope|exact Tail].
  - eapply ordinary_declaration; [exact Found|exact Here|exact Plain|exact Data|exact (proj1 Before)|
      |exact Scope|].
    + intros e InE. destruct rhs as [|u| |]; try exact (proj1 (Init e InE)).
      destruct InE as [<-|[]]. exact (proj1 (proj1 (proj2 (proj2 Init)))).
    + intros l Link New. apply Tail. eapply local_names; eassumption.
Qed.

Lemma alias_names : forall kind current x t k Q, W.statement sc (SUsing x t) = true ->
  (forall ls, ready (extend_names sc (SUsing x t) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SUsing x t) k) Q.
Proof.
  intros * Use Tail. eapply type_alias; [exact (proj1 Before)|exact Use|].
  intros l Class New. apply Tail. cbn [extend_names].
  eapply fresh_read; [exact Before|exact New|]. intros g Eq. subst l. contradiction.
Qed.

Lemma conditional_names : forall t x e k Q, In (x,t) (function_binders f) ->
  W.plain t = true -> runs (run e) gives ->
  (forall ls b, @linked stack_only unobserved ls -> regular (k ls b)) ->
  (forall ls b, ready (tested_names (CDecl t x e) ns) ls -> checked (k ls b) Q) ->
  checked (Text.test kernel_names kernel_global kernel_layout kernel_tables marks
    sc env (CDecl t x e) k) Q.
Proof.
  intros * Here Plain Get Scope Tail.
  pose proof (binder_mark _ _ _ _ Found Here) as Name. rewrite Plain in Name.
  eapply condition_declaration; [exact Plain|exact Name|exact (proj1 Before)|exact Get|exact Scope|].
  intros r ls b _ (l & -> & Bound & New). apply Tail. cbn [tested_names].
  eapply test_names; eassumption.
Qed.

Lemma destructure_names : forall kind current t xs e k Q,
  (forall x, In x xs -> W.named sc x = false) -> runs (run e) gives ->
  (forall ls, binds_names xs env ls -> regular (k ls)) ->
  (forall ls, ready (extend_names sc (SBind t xs e) ns) ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SBind t xs e) k) Q.
Proof.
  intros * Plain Get Scope Tail. eapply bind_statement; [exact Get|exact Scope|].
  intros ls Links. apply Tail. cbn [extend_names]. eapply read_bindings; eassumption.
Qed.
End Declaration.
