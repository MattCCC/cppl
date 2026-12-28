(* An initializer is executed once. The test inherits the resulting
   names and a loop body may reuse the proof at every shorter suffix. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops.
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


Section Branches.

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
Local Abbreviation eval_here := (expression_at z path i a j f Found Linear NoMap).
Local Abbreviation inside := (nested_stmt z path i a f).
Local Abbreviation simple := (regular_inner j f Found).

Lemma execute_if : forall flag first c yes no, performs first -> performs yes -> performs no ->
  performs (SIf flag first c yes no).
Proof.
  intros * First Then Else kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Nf Names].
  apply incl_app_inv in Names as [Nc Names]. apply incl_app_inv in Names as [Ny Nn].
  apply andb_prop in Test as [Test Tn]. apply andb_prop in Test as [Test Ty].
  apply andb_prop in Test as [Tf Tc].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Sf Site].
  apply Forall_app in Site as [Sc Site]. apply Forall_app in Site as [Sy Sn].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. repeat rewrite forallb_app in Ord.
  apply andb_prop in Ord as [Of Ord]. apply andb_prop in Ord as [_ Ord].
  apply andb_prop in Ord as [Oy On].
  apply andb_prop in Safe as [Safe Vn]. apply andb_prop in Safe as [Safe Vy].
  apply andb_prop in Safe as [Vf Vc].
  apply andb_prop in Use as [Use Un]. apply andb_prop in Use as [Use Uy].
  apply andb_prop in Use as [Uf Uc].
  assert (F : regular_code f kind ns first).
  { split; [|exact (conj Of (conj Vf Uf))]. exact (conj Nf (conj Tf (conj Sf
      (fun H => Values (in_or_app _ _ _ (or_introl H)))))). }
  set (ns' := extend_names sc first ns).
  assert (Y : regular_code f kind (tested_names c ns') yes).
  { split; [|exact (conj Oy (conj Vy Uy))]. exact (conj Ny (conj Ty (conj Sy
      (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl H)))))))). }
  assert (N : regular_code f kind (tested_names c ns') no).
  { split; [|exact (conj On (conj Vn Un))]. exact (conj Nn (conj Tn (conj Sn
      (fun H => Values (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror H)))))))). }
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env)].
  apply (First kind ns F n Calls cur env _ Env).
  - intro ls. apply test_scope; [discriminate 1|exact Tc|apply ordinary_links|].
    intros ls' [|] _; [exact (simple _ _ _ Y cur ls')|exact (simple _ _ _ N cur ls')].
  - intros ls New. destruct Calls as [R [I B]].
    eapply (source_test z path i a n j f ns' ls Found New Linear NoMap R I B c);
      [|exact Sc|exact Vc|exact Uc| |].
    + intros t x e Eq. subst c. exact (Nc _ (or_introl eq_refl)).
    + intros ls' [|] _; [exact (simple _ _ _ Y cur ls')|exact (simple _ _ _ N cur ls')].
    + intros ls' [|] Next.
      * exact (inside _ Then kind _ Y n (conj R (conj I B)) cur _ Next).
      * exact (inside _ Else kind _ N n (conj R (conj I B)) cur _ Next).
Qed.

Lemma execute_while : forall c s, performs s -> performs (SWhile c s).
Proof.
  intros * Step kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Vars Names].
  apply andb_prop in Test as [_ Test].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Here Site].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. rewrite forallb_app in Ord.
  apply andb_prop in Ord as [_ Ord]. apply andb_prop in Safe as [Valid Safe].
  apply andb_prop in Use as [Demand Use].
  assert (Code : regular_code f kind (tested_names c ns) s).
  { exact (conj (conj Names (conj Test (conj Site Values))) (conj Ord (conj Safe Use))). }
  destruct c as [e|t x e]; cbn [Text.exec_stmt];
    apply then_flow; [|exact (Scope env)|exact (Tail env Env)| |exact (Scope env)|exact (Tail env Env)].
  - apply loop_flow; [| |apply done_scope|intros; apply control_done; exact I].
    + intros m Le. eapply bind_result; [exact (eval_here m (earlier_calls _ _ _ _ _ _ Le Calls)
        ns env e Env Here Demand Valid)|intros r Good; now apply A.truth_result].
    + intros m Le. exact (inside s Step kind ns Code m (earlier_calls _ _ _ _ _ _ Le Calls) cur env Env).
  - apply loop_flow; [intros; apply done_result; exact I| |apply done_scope|intros; apply control_done; exact I].
    intros m Le. pose proof (earlier_calls _ _ _ _ _ _ Le Calls) as Short.
    destruct Short as [R [I' B]].
    eapply (source_test z path i a m j f ns env Found Env Linear NoMap R I' B (CDecl t x e));
      [|exact Here|exact Valid|exact Demand| |].
    + intros u y d Eq. injection Eq as <- <- <-. exact (Vars _ (or_introl eq_refl)).
    + intros ls [|] _; [exact (simple _ _ _ Code cur ls)|apply done_scope].
    + intros ls [|] Next; [exact (inside s Step kind _ Code m (conj R (conj I' B)) cur _ Next)|
        apply control_done; exact I].
Qed.

Lemma execute_for : forall first c inc s, performs first -> performs s ->
  performs (SFor first c inc s).
Proof.
  intros * First Step kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Nf Names].
  apply incl_app_inv in Names as [_ Names]. apply incl_app_inv in Names as [_ Names].
  apply andb_prop in Test as [Test Ts]. apply andb_prop in Test as [Test Ti].
  apply andb_prop in Test as [Tf Tc].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Sf Site].
  apply Forall_app in Site as [Sc Site]. apply Forall_app in Site as [Si Ss].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. repeat rewrite forallb_app in Ord.
  apply andb_prop in Ord as [Of Ord]. apply andb_prop in Ord as [_ Ord].
  apply andb_prop in Ord as [_ Os].
  apply andb_prop in Safe as [Safe Vs]. apply andb_prop in Safe as [Safe Vi].
  apply andb_prop in Safe as [Vf Vc].
  apply andb_prop in Use as [Use Us]. apply andb_prop in Use as [Use Ui].
  apply andb_prop in Use as [Uf Uc].
  assert (F : regular_code f kind ns first).
  { split; [|exact (conj Of (conj Vf Uf))]. exact (conj Nf (conj Tf (conj Sf
      (fun H => Values (in_or_app _ _ _ (or_introl H)))))). }
  set (ns' := extend_names sc first ns).
  assert (Code : regular_code f kind ns' s).
  { split; [|exact (conj Os (conj Vs Us))]. exact (conj Names (conj Ts (conj Ss
      (fun H => Values (in_or_app _ _ _ (or_intror H)))))). }
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env)].
  apply (First kind ns F n Calls cur env _ Env).
  - intro ls. apply loop_scope; [|exact (simple _ _ _ Code cur ls)|].
    + apply bind_scope; [apply (@eval_scope stack_only unobserved c Tc); [discriminate 1|apply ordinary_links]|apply NativeUnrBufferOperands.truth_scope].
    + apply bind_scope; [apply (@eval_scope stack_only unobserved inc Ti); [discriminate 1|apply ordinary_links]|intro; apply done_scope].
  - intros ls Next. apply loop_flow.
    + intros m Le. eapply bind_result; [exact (eval_here m (earlier_calls _ _ _ _ _ _ Le Calls)
        ns' ls c Next Sc Uc Vc)|intros r Good; now apply A.truth_result].
    + intros m Le. exact (inside s Step kind ns' Code m (earlier_calls _ _ _ _ _ _ Le Calls) cur _ Next).
    + apply bind_scope; [apply (@eval_scope stack_only unobserved inc Ti); [discriminate 1|apply ordinary_links]|intro; apply done_scope].
    + intros m Le. eapply open_bind; [exact (eval_here m (earlier_calls _ _ _ _ _ _ Le Calls)
        ns' ls inc Next Si Ui Vi)|intros; apply control_done; exact I].
Qed.
End Branches.
