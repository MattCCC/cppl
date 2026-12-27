(* Both introduction rules select from the current goal. The successful
   comparison supplies the operand at the push, even when the goal was
   constructed inside check_under and has no public input slot. *)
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
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection NativeUnrBufferAccessMarked NativeUnrBufferAccessValidatorFlow.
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



Module G := NativeUnrBufferAccessPayloadGuards.

Section Introductions.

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

(* These blocks require only the lexical names. The origin of the proof
   is restored on return from the enclosing if. *)
Definition local_block ns s :=
  forall kind, region kind s -> forall cur env, ready ns env ->
  handles (inner sc kind cur env s) (controls kind).

Lemma ordinary_prefix : forall ns u v, region_check f ns u = true ->
  local_block (extend_names sc u ns) v -> local_block ns (SSeq u v).
Proof.
  intros * Plain Run kind Info cur env Env.
  destruct (region_sequence _ _ _ _ Info) as [First Last].
  apply (fully u kind ns (region_regular _ _ _ _ First Plain) n Calls cur env _ Env).
  - intro ls. apply (region_scope j f Found _ kind Last). intros. apply done_scope.
  - intros ls Next. exact (Run kind Last cur _ Next).
Qed.

Lemma guard_tail : forall ns deep fn args tail,
  test_at f ns (ECall fn args) = true -> region_check f ns tail = true ->
  local_block ns (G.guarded_statements deep (ECall fn args) tail).
Proof.
  intros * Checked Plain kind Info cur env Env.
  unfold G.guarded_statements in Info |- *.
  destruct (region_sequence _ _ _ _ Info) as [Guard Rest].
  destruct (region_sequence _ _ _ _ Rest) as [_ Tail].
  destruct (branch_regions _ _ _ _ _ _ _ Guard) as (_ & _ & _ & [_ [_ [Site _]]] & _).
  pose proof (evaluation_test z path i a j f Found Linear NoMap n Calls ns env (ECall fn args) Env Site Checked) as Eval.
  pose proof (nested_stmt z path i a f tail (fully tail) kind ns
    (region_regular _ _ _ _ Tail Plain) n Calls cur env Env) as End.
  intros K ret Catch Next Scope. rewrite ScopeEq in Env,Eval,End |- *.
  eapply (G.guarded_push_in i a n z kind cur env deep fn args tail);
    [exact (proj1 Env)|exact Catch| |].
  - apply Eval; [exact Catch|]. intros r Good.
    pose proof (finish_kind i a n kind r Good K ret Catch Next Scope) as Finish.
    destruct kind; [exact Finish|destruct r; exact Finish].
  - intros p r s Handle Good _ Operand.
    eapply (member_push (track:=Via path) z i a n (G.method_number deep) p r K _ s);
      [destruct deep; [now right|now left]|exact Handle|exact Good|exact Operand|exact Catch|].
    intros. exact (End K ret Catch Next Scope).
Qed.

Definition test_in_scope ns c :=
  forallb ordinary_term (condition_expressions c) && W.condition_test sc c &&
  match c with CExpr e | CDecl _ _ e => examine sc ns e end.

Lemma introduction_step : forall h ns flag c body,
  test_in_scope ns c = true -> local_block (tested_names c ns) body ->
  step_at h ns (SIf flag SSkip c (SBlock body) SSkip).
Proof.
  intros * Checked Pass kind Info cur env k Env Origin Scope Tail.
  destruct (branch_regions _ _ _ _ _ _ _ Info) as (_ & _ & Part & Yes & _).
  destruct Info as [Names _]. cbn [stmt_binders app] in Names. apply incl_app_inv in Names as [Vars _].
  apply andb_prop in Checked as [Checked Use]. apply andb_prop in Checked as [Simple Safe].
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env Origin)].
  destruct Calls as [R [I B]]. eapply (source_test z path i a n j f ns env Found Env Linear NoMap
    R I B c); [|exact (region_part f _ Part Simple)|exact Safe|exact Use| |].
  - intros t x e Eq. subst c. exact (Vars _ (or_introl eq_refl)).
  - intros ls [|] _; [apply (region_scope j f Found (SBlock body) kind Yes cur ls (fun _ => L.done CNext)); intro|]; apply done_scope.
  - intros ls [|] New.
    + eapply then_flow; [exact (Pass kind Yes cur ls New)|apply done_scope|apply control_done; exact Logic.I].
    + apply control_done. exact Logic.I.
Qed.
End Introductions.
