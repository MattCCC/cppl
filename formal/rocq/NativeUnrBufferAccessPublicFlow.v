(* Carry the caller's proposition through the guard, validation and
   check_under, including either exception handler of the public entry. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection NativeUnrBufferAccessMarked NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessPayloadLaunch.
From CppL Require NativeKernelGuardWalks NativeKernelGuardEntry NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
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



Module Walk := NativeKernelGuardWalks.
Module Entry := NativeKernelGuardEntry.

Definition public_roles : names_at :=
  [("limits",WritesHere);("proof",ReadsOnly);("proposition",ReadsOnly);("context",WritesHere)].
Definition checking_text := STry (SBlock Walk.check_block) Entry.check_handlers.

Section EntryPoint.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.

Lemma entry_roles : forall c p e l, write_place i a c -> write_place i a l ->
  matches z path i a public_roles (public_names c p e l).
Proof.
  intros * C L. unfold public_roles, public_names.
  apply matches_cons; [|exists l; split; [exists (RClass C_CoreLimits); now right|exact L]].
  apply matches_cons; [|intros g H; discriminate H].
  apply matches_cons; [|intros g H; discriminate H].
  apply matches_cons; [apply matches_nil|].
  exists c. split; [exists (RClass C_Context); now right|exact C].
Qed.

Lemma handle_region : forall f n h ns s hs,
  finishes z path i a f n h ns s ->
  Forall (fun u => finishes z path i a f n h ns (snd u)) hs ->
  finishes z path i a f n h ns (STry s hs).
Proof.
  intros * Body Cases kind [Names [Test [Site Values]]] cur env Env Origin.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Ns Names].
  apply andb_prop in Test as [Test _]. apply andb_prop in Test as [Ts Test].
  cbn [stmt_expressions] in Site. apply incl_app_inv in Site as [Ss Site].
  assert (Code : source_region f kind s).
  { exact (conj Ns (conj Ts (conj Ss (fun H => Values (in_or_app _ _ _ (or_introl H)))))). }
  unfold inner. cbn [Text.exec_stmt].
  eapply then_flow; [|apply done_scope|apply control_done; exact I].
  apply try_flow; [exact (Body kind Code cur env Env Origin)|].
  unfold returns_of in Values. cbn [simple_statements] in Values.
  intro ex. induction Cases as [|[t u] hs Pass _ IH]; [intros r H; contradiction|].
  cbn beta iota in Names,Site,Values. apply incl_app_inv in Names as [N Names].
  apply andb_prop in Test as [T Test]. apply incl_app_inv in Site as [S Site].
  intros r [<-|Member].
  - assert (Part : source_region f kind u).
    { exact (conj N (conj T (conj S
        (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl H)))))))). }
    exact (Pass kind Part (Some ex) env Env Origin).
  - apply IH; try assumption. intros H. apply Values. apply in_or_app.
    apply in_app_or in H as [Here|There]; [now left|right; apply in_or_app; now right].
Qed.

Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.

Lemma checking_flow : forall f, kernel_function 323 = Some f -> scope_of f = check_scope ->
  finishes z path i a f n (ParameterName "proposition") public_roles checking_text.
Proof.
  intros f Found Here. apply handle_region.
  - apply finish_flowing. apply nested_block. unfold Walk.check_block.
    do 2 (eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|]).
    eapply sequence_end; [exact Found| |].
    + eapply input_local; [exact Found|exact Linear|exact NoMap|exact Calls|discriminate|
        reflexivity|reflexivity|statement_check Here].
    + eapply sequence_end; [exact Found|test_validator Found Linear NoMap Calls Here|].
      close_region Found Linear NoMap Calls Here.
  - unfold Entry.check_handlers. do 2 (constructor; [cbn [snd]; close_region Found Linear NoMap Calls Here|]).
    constructor.
Qed.

Theorem checking_body : forall f, kernel_function 323 = Some f ->
  invoked_body z path i a n 323 f.
Proof.
  intros f Found s kind env Source Kind _ _ Named State [_ Goal].
  assert (Facts : fn_body f = Some checking_text /\ scope_of f = check_scope /\
    fn_names 323 f = public_roles).
  { assert (Eq : kernel_function 323 = Some Walk.check_tree) by exact Walk.check_tree_is.
    rewrite Eq in Found. injection Found as <-. repeat split; reflexivity. }
  destruct Facts as [Text [Here Names]]. rewrite Text in Source. injection Source as <-.
  pose proof (entry_names z path i a 323 f env Named State) as Env. rewrite Names in Env.
  apply body_kind.
  exact (checking_flow _ Found Here kind (function_region 323 f Found _ _ Text Kind)
    None env Env (Goal eq_refl)).
Qed.

Theorem checked_public : public_input (track := Via path) z i a n.
Proof.
  intros c p e l Named C P E L Source.
  pose proof Walk.check_tree_is as Found.
  assert (Body : fn_body Walk.check_tree = Some checking_text) by reflexivity.
  assert (Parent : parent_input i 323 (public_names c p e l)) by (intros H; discriminate H).
  pose proof (checking_body Walk.check_tree Found checking_text Entry.check_kind
    (public_names c p e l) Body eq_refl (W.body_uses _ _ _ Found Body)
    (function_demands _ _ _ Found Body) Named (entry_roles _ _ _ _ C L)
    (conj Parent (fun _ => Source))) as Valid.
  intros K k Catch Return Scope. apply Valid; [exact Catch| |exact Scope].
  intros r _. exact (Return r I).
Qed.
End EntryPoint.
