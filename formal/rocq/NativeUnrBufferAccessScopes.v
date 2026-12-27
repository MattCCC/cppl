(* The same environment links carry read and write authority, the origin
   of local storage and the source of every callable binding. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange.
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

Section Binding.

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

Definition scoped_names sc ns env :=
  known sc env /\ state_ok ns env /\ callbacks z path i a env.

Lemma scope_cons : forall sc ns env x l mode,
  scoped_names sc ns env -> known sc ((x,l)::env) ->
  (forall g, l = LFun g -> captured_here z path i a g) ->
  fulfills z path i a ((x,l)::env) x (Some mode) ->
  scoped_names sc ((x,mode)::ns) ((x,l)::env).
Proof.
  intros * [_ [Old Calls]] New Func Role.
  exact (conj New (conj (matches_cons _ _ _ _ _ _ _ _ _ Old Role)
    (callbacks_cons _ _ _ _ _ _ _ Calls Func))).
Qed.

Lemma fresh_read : forall sc ns env x l,
  scoped_names sc ns env -> known sc ((x,l)::env) ->
  (forall g, l <> LFun g) ->
  scoped_names sc ((x,ReadsOnly)::ns) ((x,l)::env).
Proof.
  intros * Old New Away. eapply scope_cons; [exact Old|exact New| |].
  - intros g Eq. exact (False_rect _ (Away g Eq)).
  - intros g Eq. cbn [assoc] in Eq. rewrite String.eqb_refl in Eq.
    injection Eq as E. exact (False_rect _ (Away g E)).
Qed.

Lemma fresh_object : forall sc ns env x u p,
  scoped_names sc ns env -> known sc ((x,LObj u p)::env) -> writes p ->
  scoped_names sc ((x,WritesHere)::ns) ((x,LObj u p)::env).
Proof.
  intros * Old New Right. eapply scope_cons; [exact Old|exact New|intros; discriminate|].
  exists p. split; [exists u; left; cbn [assoc]; now rewrite String.eqb_refl|exact Right].
Qed.

Lemma fresh_reference : forall sc ns env x u p,
  scoped_names sc ns env -> known sc ((x,LRef u p)::env) -> writes p ->
  scoped_names sc ((x,WritesHere)::ns) ((x,LRef u p)::env).
Proof.
  intros * Old New Right. eapply scope_cons; [exact Old|exact New|intros; discriminate|].
  exists p. split; [exists u; right; cbn [assoc]; now rewrite String.eqb_refl|exact Right].
Qed.

Lemma test_names : forall sc ns env t x r l,
  scoped_names sc ns env -> binding_right i a t r l -> known sc ((x,l)::env) ->
  scoped_names sc ((x,if is_reference t then ReadsOnly else WritesHere)::ns) ((x,l)::env).
Proof.
  intros * Old Right New. destruct l; try contradiction.
  - destruct Right as [Ref (_ & _ & Write)]. rewrite Ref. now apply fresh_object.
  - destruct Right as [Ref _]. rewrite Ref. apply fresh_read; [exact Old|exact New|intros; discriminate].
Qed.

Lemma destructured : forall xs env ls, read_names i a xs env ls -> binds_names xs env ls.
Proof.
  intros * Names. induction Names; [constructor|]. econstructor; [|eassumption]. exact I.
Qed.

Lemma read_bindings : forall sc ns env xs ls, scoped_names sc ns env ->
  (forall x, In x xs -> W.named sc x = false) -> read_names i a xs env ls ->
  scoped_names sc (add_names xs ns) ls.
Proof.
  intros * [Env [State Calls]] Plain Get. pose proof (destructured _ _ _ Get) as Bind.
  split; [eapply read_extensions; eassumption|].
  split; [eapply lambda_parameters|eapply callbacks_bound]; eassumption.
Qed.

Lemma range_names : forall sc ns t xs p env ls, scoped_names sc ns env ->
  (forall x, In x xs -> W.named sc x = false) -> range_binding i a t xs p env ls ->
  (forall x, xs = [x] -> range_write t x = false \/ writes p) ->
  scoped_names sc (binding_keys t xs ns) ls.
Proof.
  intros sc ns t [|x [|y ys]] p env ls Old Plain Bind Rule;
    try solve [eapply read_bindings; eassumption].
  pose proof (range_extension z i a _ _ _ _ _ _ (proj1 Old) Plain Bind) as New.
  destruct Bind as (l & -> & Bound). cbn [binding_keys].
  destruct (range_write t x) eqn:Mutable.
  - rewrite andb_false_r. destruct (Rule x eq_refl) as [Eq|Write]; [congruence|].
    destruct l; try contradiction.
    + destruct Bound as [_ (_ & _ & Right)]. now apply fresh_object.
    + destruct Bound as [_ [_ [_ Eq]]]. subst.
      now apply fresh_reference.
  - rewrite andb_true_r. eapply test_names; eassumption.
Qed.

Lemma local_mode : forall sc x t rhs, W.plain t = true -> D.data_init rhs = true ->
  local_type_role sc x t rhs =
  if is_reference t then if reference_write x t then WritesHere else ReadsOnly
  else if self_initializer sc t rhs then OwnCell else WritesHere.
Proof.
  intros * Plain Data. unfold local_type_role. rewrite Plain.
  destruct rhs as [|e| |]; try destruct e; try discriminate; reflexivity.
Qed.

Lemma local_names : forall sc ns env t x rhs l,
  W.plain t = true -> D.data_init rhs = true -> reference_write x t = false ->
  scoped_names sc ns env -> local_binding z path i a sc t rhs l ->
  known sc ((x,l)::env) ->
  scoped_names sc (extend_names sc (SDecl t x rhs) ns) ((x,l)::env).
Proof.
  intros * Plain Data Read Old Link New. cbn [extend_names].
  rewrite (local_mode _ _ _ _ Plain Data), Read.
  destruct Link as [u b Right Birth|u p Ref Right].
  - destruct (is_reference t).
    + apply fresh_read; [exact Old|exact New|intros; discriminate].
    + destruct (self_initializer _ _ _) eqn:Self; [|now apply fresh_object].
      eapply scope_cons; [exact Old|exact New|intros; discriminate|].
      exists b. split; [exists u; left; cbn [assoc]; now rewrite String.eqb_refl|].
      exact (conj Right (Birth eq_refl)).
  - rewrite Ref. apply fresh_read; [exact Old|exact New|intros; discriminate].
Qed.
End Binding.
