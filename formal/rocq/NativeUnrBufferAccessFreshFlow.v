(* The two factory results are born locally. Earlier variant tests cannot
   match either result. After selecting Exists, use the same projected
   child proof as for a binder read directly from the caller. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection NativeUnrBufferAccessMarked NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessPayloadFresh NativeUnrBufferAccessPayloadObjects NativeUnrBufferAccessValidationTests NativeUnrBufferAccessPayloadSnapshot.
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



Module Selection := NativeUnrBufferSelector.AtSelection.
Local Abbreviation result := Selection.source_kind.

Definition early_exit s := match s with
  | SBlock (SReturn (Some (ECall _ _))) | SBlock (SReturnList []) => true
  | _ => false end.

Lemma immediate_return : forall s, early_exit s = true ->
  forall sc env later k,
    L.then_ (inner sc result None env s) later k = inner sc result None env s k.
Proof.
  intros s Exit. destruct s; try discriminate. destruct s; try discriminate.
  - destruct o as [e|]; try discriminate. destruct e; try discriminate. reflexivity.
  - destruct l; try discriminate. reflexivity.
Qed.

Lemma validation_result : forall f, kernel_function 320 = Some f ->
  declared_kind f = Some result.
Proof.
  assert (Check : match kernel_function 320 with Some f =>
    declared_kind f = Some result | None => False end) by (vm_compute; reflexivity).
  intros f Found. now rewrite Found in Check.
Qed.

Section Generated.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable f : func.
Hypothesis Found : kernel_function 320 = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.
Local Abbreviation sc := (scope_of f).
Local Abbreviation ready := (scoped_names z path i a sc validation_names).
Local Abbreviation region := (source_region f result).
Local Abbreviation controls := (kind_control i a result).
Local Abbreviation fresh := (fresh_reference i a path).
Local Abbreviation at_heap := (on_heap i a n).
Local Abbreviation held := (bound_on i a n).
Local Abbreviation run := (inner sc result None).
Local Abbreviation body := (statement_permissions z path i a 320 f Found Linear NoMap).

Definition before_projection s :=
  region s -> forall env M, ready env -> fresh env M ->
  held M (run env s) controls.

Definition heap_test e :=
  forall env M K k, ready env -> fresh env M -> (forall b, at_heap M K (k b)) ->
  at_heap M K (evaluated sc env e (fun r => Text.truth (casts kernel_tables) r k)).

Lemma initial_checks : heap_test depth_guard /\ heap_test false_guard.
Proof.
  destruct (validation_tree f Found) as [_ [Here _]]. split.
  - intros env M K k Env _ Next. rewrite Here in Env |- *. exact (depth_heap i a n z M K env k (proj1 Env) Next).
  - intros env M K k Env (b & t & [[Read _] _] & Bound) Next.
    rewrite Here in Env |- *. eapply falsity_heap; [| |exact Bound|exact Read|exact Next];
      (eapply (locally_free z path i a); [exact Env|reflexivity]).
Qed.

Lemma read_guard : forall flag e yes rest, heap_test e ->
  early_exit yes = true -> region_check f validation_names yes = true ->
  before_projection rest ->
  before_projection (SSeq (SIf flag SSkip (CExpr e) yes SSkip) rest).
Proof.
  intros * Eval Exit Plain Tail Info env M Env Fresh K ret Catch Next Scope.
  destruct (region_sequence _ _ _ _ Info) as [Guard Last].
  destruct (branch_regions _ _ _ _ _ _ _ Guard) as (_ & _ & _ & Y & _).
  pose proof (nested_stmt z path i a f yes (body yes) result validation_names
    (region_regular _ _ _ _ Y Plain) n Calls None env Env) as Run.
  apply (Eval _ M K _ Env Fresh). intros [|].
  - change (at_heap M K (L.then_ (run env yes) (run env rest) ret)).
    rewrite (immediate_return _ Exit). intros s _. exact (Run K ret Catch Next Scope s).
  - exact (Tail Last env M Env Fresh K ret Catch Next Scope).
Qed.

Lemma skip_selector : forall flag name x ty yes rest,
  assoc name validation_names = None -> W.named check_scope x = false ->
  resolved kernel_names check_scope (TyName name []) = Some ty ->
  has_type ty (VObj C_Eq []) = false -> has_type ty (VObj C_Exists []) = false ->
  before_projection rest ->
  before_projection (SSeq (SIf flag SSkip (selected_test name "proposition" x) yes SSkip) rest).
Proof.
  intros * Free Plain Resolved Eq Ex Tail Info env M Env Fresh K ret Catch Next Scope.
  destruct (region_sequence _ _ _ _ Info) as [_ Last].
  pose proof (Tail Last env M Env Fresh K ret Catch Next Scope) as Later.
  destruct (validation_tree f Found) as [_ [Here _]]. rewrite Here in Env,Later |- *.
  eapply (fresh_condition z path i a n M K validation_names env name x ty);
    [exact Linear|exact Env|exact Catch|reflexivity|exact Free|exact Fresh|exact Resolved|exact Plain| |].
  - intros p b ls _ _ [H|H]; congruence.
  - intros b q ls. apply heap_end. exact Later.
Qed.

Lemma last_selector : forall flag name x ty yes rest,
  assoc name validation_names = None -> W.named check_scope x = false ->
  resolved kernel_names check_scope (TyName name []) = Some ty ->
  finishes z path i a f n (ValidatorChild x)
    (tested_names (selected_test name "proposition" x) validation_names) yes ->
  region_check f validation_names rest = true ->
  before_projection (SSeq (SIf flag SSkip (selected_test name "proposition" x) yes SSkip) rest).
Proof.
  intros * Free Plain Resolved Selected Ordinary Info env M Env Fresh K ret Catch Next Scope.
  destruct (region_sequence _ _ _ _ Info) as [Guard Last].
  destruct (branch_regions _ _ _ _ _ _ _ Guard) as (_ & _ & _ & Y & _).
  pose proof (nested_stmt z path i a f rest (body rest) result validation_names
    (region_regular _ _ _ _ Last Ordinary) n Calls None env Env) as Tail.
  assert (Regular : @respects stack_only unobserved _ (run env rest)).
  { apply (region_scope 320 f Found rest result Last). intros. apply done_scope. }
  destruct (validation_tree f Found) as [_ [Here _]]. rewrite Here in Env |- *.
  eapply (fresh_condition z path i a n M K validation_names env name x ty);
    [exact Linear|exact Env|exact Catch|reflexivity|exact Free|exact Fresh|exact Resolved|exact Plain| |].
  - intros p b ls Local Pointer _. rewrite <- Here in Local |- *.
    apply (Selected result Y None ls Local (ex_intro _ p Pointer)).
    + now apply catch_automatic.
    + intros c Good. apply protect_leave. destruct c;
        first [exact (Tail K ret Catch Next Scope)|exact (Next _ Good)].
    + intros c. destruct c;
        first [exact (Regular K ret Scope)|apply Scope].
  - intros b q ls. apply heap_end. rewrite <- Here. intros s _. exact (Tail K ret Catch Next Scope s).
Qed.

Lemma fresh_flow : before_projection validation_text.
Proof.
  destruct (validation_tree f Found) as [_ [Here _]].
  unfold validation_text.
  eapply read_guard; [exact (proj1 initial_checks)|reflexivity|statement_check Here|].
  do 4 (eapply skip_selector; [reflexivity|reflexivity|vm_compute; reflexivity|reflexivity|reflexivity|]).
  eapply read_guard; [exact (proj2 initial_checks)|reflexivity|statement_check Here|].
  eapply last_selector; [reflexivity|reflexivity|vm_compute; reflexivity| |statement_check Here].
  apply finish_flowing. apply nested_block.
  eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
  eapply sequence_end; [exact Found|checked_push true Linear Here|].
  eapply sequence_end; [exact Found|validate_local Found Linear NoMap Calls Here|].
  close_region Found Linear NoMap Calls Here.
Qed.

Lemma fresh_invocation : forall env M, parameters z i a sc env ->
  matches z path i a (fn_names 320 f) env -> fresh env M ->
  held M (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    sc result (SBlock validation_text) env) (kind_result i a result).
Proof.
  intros env M Names State Fresh K k Catch Return Scope.
  destruct (validation_tree f Found) as [Source [_ Roles]].
  pose proof (entry_names z path i a 320 f env Names State) as Env. rewrite Roles in Env.
  pose proof (function_region 320 f Found _ _ Source (validation_result f Found)) as Code.
  unfold Text.body_in. cbn [Text.exec_stmt].
  apply (fresh_flow Code env M Env Fresh); [exact Catch| |].
  - intros c Good. destruct c; apply (returned_kind i a n result _ Good K k Catch Return).
  - intros c. destruct c; apply result_scope; exact Scope.
Qed.
End Generated.

Theorem generated_validator : forall z path i a n, Trace.linear i z path -> ~ prior_row_map z i a ->
  nested_calls z path i a n -> fresh_body z path i a n.
Proof.
  intros z path i a n Linear NoMap Calls m Lt f s kind env M Found Source Kind _ _ Params Names Fresh.
  destruct (validation_tree f Found) as [Text _]. rewrite Source in Text. injection Text as ->.
  change (declared_kind f = Some kind) in Kind. rewrite (validation_result f Found) in Kind.
  injection Kind as <-.
  exact (fresh_invocation z path i a f Found Linear NoMap m
    (earlier_calls z path i a m n (Nat.lt_le_incl _ _ Lt) Calls) env M Params Names Fresh).
Qed.
