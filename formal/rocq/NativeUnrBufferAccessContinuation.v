(* A source region can either finish the current block or continue with
   one distinguished binding. The ordinary induction applies again once
   the last use of that binding has been handled. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessValidation.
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


(* These instructions always restore the environment of their caller. *)
Definition unchanged_names s :=
  match s with
  | SSeq _ _ | SDecl _ _ _ | SBind _ _ _ | SUsing _ _ => false
  | _ => true end.
Lemma restored_names : forall sc s ns, unchanged_names s = true ->
  extend_names sc s ns = ns.
Proof. intros sc [] ns; first [discriminate|reflexivity]. Qed.

Section Source.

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

Definition carries_on h ns s :=
  forall kind, region kind s -> forall cur env k, ready ns env -> carried h env ->
  (forall ls, regular (k ls)) ->
  (forall ls, ready (extend_names sc s ns) ls -> carried h ls ->
    handles (k ls) (controls kind)) ->
  handles (execute sc kind cur env s k) (controls kind).

Definition finishes h ns s :=
  forall kind, region kind s -> forall cur env, ready ns env -> carried h env ->
  handles (inner sc kind cur env s) (controls kind).

Lemma completed_region : forall h ns s, region_check f ns s = true -> finishes h ns s.
Proof.
  intros * Plain kind Info cur env Env Origin. exact (nested_stmt z path i a f s (fully s) kind ns
    (region_regular _ _ _ _ Info Plain) n Calls cur env Env).
Qed.

Lemma finish_flowing : forall h ns s, carries_on h ns s -> finishes h ns s.
Proof.
  intros * Pass kind Info cur env Env Origin. apply (Pass kind Info cur env _ Env Origin).
  - intros. apply done_scope.
  - intros. apply control_done. exact I.
Qed.

Lemma sequence_end : forall h ns s u, carries_on h ns s ->
  finishes h (extend_names sc s ns) u -> finishes h ns (SSeq s u).
Proof.
  intros * Pass Finish kind Info cur env Env Origin.
  destruct (region_sequence _ _ _ _ Info) as [First Last].
  apply (Pass kind First cur env _ Env Origin).
  - intro ls. apply (region_scope j f Found _ kind Last). intros. apply done_scope.
  - intros ls Next Source. exact (Finish kind Last cur ls Next Source).
Qed.

Lemma nested_block : forall h ns s, finishes h ns s -> carries_on h ns (SBlock s).
Proof.
  intros * Pass kind Info cur env k Env Origin Scope Tail.
  cbn [Text.exec_stmt]. eapply then_flow; [exact (Pass kind Info cur env Env Origin)|
    exact (Scope env)|exact (Tail env Env Origin)].
Qed.

Lemma ordinary_step : forall h ns s, unchanged_names s = true ->
  region_check f ns s = true -> carries_on h ns s.
Proof.
  intros * Fixed Plain kind Info cur env k Env Origin Scope Tail.
  assert (Same : execute sc kind cur env s k =
    execute sc kind cur env s (fun _ => k env)).
  { destruct s; first [discriminate Fixed|reflexivity]. }
  rewrite Same. apply (fully s kind ns (region_regular _ _ _ _ Info Plain) n Calls cur env _ Env).
  - intro. exact (Scope env).
  - intros. rewrite (restored_names sc s ns Fixed) in Tail. exact (Tail env Env Origin).
Qed.

Lemma input_local : forall h ns t x rhs, spelling h <> x ->
  D.data_init rhs = true -> reference_write x t = false ->
  region_check f ns (SDecl t x rhs) = true -> carries_on h ns (SDecl t x rhs).
Proof.
  intros * Away Data Ref Plain kind Info cur env k Env Origin Scope Tail.
  destruct (region_regular _ _ _ _ Info Plain) as [[Vars [_ [Part _]]] [_ [Safe Use]]].
  pose proof (Vars (x,t) (or_introl eq_refl)) as Here.
  apply andb_prop in Safe as [Decl Check]. apply andb_prop in Use as [_ Demand].
  destruct (W.plain t) eqn:Class.
  - eapply ordinary_declaration; [exact Found|exact Here|exact Class|exact Data|exact (proj1 Env)|
      |intros; apply Scope|].
    + destruct Calls as [R [I B]]. intros e InE. destruct rhs as [|u|es|es]; [contradiction| | |].
      * destruct InE as [<-|[]]. exact (proj1 (at_site z path i a n j f ns env Found Env Linear NoMap
          R I B _ Part Demand Check)).
      * exact (proj1 (site_list z path i a n j f ns env Found Env Linear NoMap R I B es Part Demand Check e InE)).
      * exact (proj1 (site_list z path i a n j f ns env Found Env Linear NoMap R I B es Part Demand Check e InE)).
    + intros l Link New. apply Tail; [eapply local_names; eassumption|now apply kept_input].
  - eapply marked_local_flow; [exact Found|exact Here|exact Class|exact Decl|].
    intros b u Handle. apply Tail; [|now apply kept_input].
    cbn [extend_names]. unfold local_type_role. rewrite Class.
    apply fresh_read; [exact Env| |intros; discriminate].
    apply locals_cons; [exact (proj1 Env)|exact I|].
    cbn [local_right]. now rewrite (binder_mark _ _ _ _ Found Here), Class.
Qed.

Lemma validation_declaration : forall h ns x es, spelling h <> x ->
  valid_call f ns es = true -> directs h es = true ->
  carries_on h ns (SDecl TyAuto x (IEq (validator es))).
Proof.
  intros * Away Good Goal kind Info cur env k Env Origin Scope Tail.
  eapply validation_binding; [exact Found|exact Linear|exact NoMap|exact Calls|exact Env|exact Info|
    exact Good|exact (direct_source _ _ _ _ _ _ Origin Goal)|exact Scope|].
  intros l New. exact (Tail _ New (kept_input _ _ _ _ _ _ _ Origin Away)).
Qed.

Lemma validation_end : forall h ns es, valid_call f ns es = true -> directs h es = true ->
  finishes h ns (SReturn (Some (validator es))).
Proof.
  intros * Good Goal kind Info cur env Env Origin.
  eapply validation_return; [exact Found|exact Linear|exact NoMap|exact Calls|exact Env|exact Info|
    exact Good|exact (direct_source _ _ _ _ _ _ Origin Goal)].
Qed.
End Source.
