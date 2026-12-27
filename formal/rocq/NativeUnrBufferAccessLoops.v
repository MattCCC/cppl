(* Forward traversal uses the ordinary read permission. Only a source
   with a writable iteration variable needs the stronger owner proof. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements.
From CppL Require Import NativeUnrBufferAccessRangeEntry.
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


Lemma writable_range : forall ns t x e, range_test t [x] ns e = true ->
  range_write t x = true ->
  (e = result_monomials /\ has_authority ns "result" = true) \/
  (e = reverse_premises /\ self_name ns "premises" = true).
Proof.
  intros * Test Write. cbn [range_test] in Test. rewrite Write in Test.
  destruct e; try discriminate Test.
  - destruct e; try discriminate Test. destruct l; try discriminate Test.
    apply andb_prop in Test as [Term Own]. apply andb_prop in Term as [Name Field].
    apply String.eqb_eq in Name, Field. subst. left. now split.
  - destruct e; try discriminate Test. destruct l0; try discriminate Test.
    destruct l as [|u [|v rest]]; try discriminate Test.
    2: { destruct u; try discriminate Test. destruct l; discriminate Test. }
    destruct u; try discriminate Test. destruct l; try discriminate Test.
    apply andb_prop in Test as [Pair Own]. apply andb_prop in Pair as [Name Base].
    apply String.eqb_eq in Name, Base. subst. right. now split.
Qed.

Lemma range_mode : forall t xs, (forall x, xs = [x] -> range_write t x = false) \/
  exists x, xs = [x] /\ range_write t x = true.
Proof.
  intros t [|x [|y ys]]; try (left; discriminate).
  destruct (range_write t x) eqn:E.
  - right. exists x. split; [reflexivity|exact E].
  - left. intros y H. injection H as <-. exact E.
Qed.

Section Ranges.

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

Lemma regular_inner : forall s kind ns, regular_code f kind ns s ->
  forall cur ls, regular (inner sc kind cur ls s).
Proof.
  intros * Code cur ls. apply (regular_statement j f Found s kind (proj1 Code)).
  intros. apply done_scope.
Qed.

Lemma execute_range : forall t xs e s, performs s -> performs (SForRange t xs e s).
Proof.
  intros * Pass kind ns [[Names [Test [Site Values]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [Vars Names].
  apply incl_app_inv in Names as [_ Names]. apply andb_prop in Test as [_ Test].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [Here Site].
  unfold local_text in Ord. cbn [stmt_expressions] in Ord. rewrite forallb_app in Ord.
  apply andb_prop in Ord as [_ Ord]. apply andb_prop in Safe as [Good Safe].
  apply andb_prop in Good as [Plain Valid]. apply andb_prop in Use as [Good Use].
  apply andb_prop in Good as [Range Demand].
  assert (Unmarked : forall x, In x xs -> W.named sc x = false).
  { intros x H. destruct xs as [|y [|v ys]]; [contradiction| |].
    - destruct H as [<-|[]]. rewrite (binder_mark j f y t Found (Vars _ (or_introl eq_refl))).
      now rewrite Plain.
    - rewrite (binder_mark j f x TyAuto Found); [reflexivity|].
      exact (Vars _ (in_map (fun v => (v,TyAuto)) _ _ H)). }
  assert (Code : regular_code f kind (binding_keys t xs ns) s).
  { exact (conj (conj Names (conj Test (conj Site Values))) (conj Ord (conj Safe Use))). }
  pose proof (regular_inner _ _ _ Code cur) as Inner.
  destruct (range_mode t xs) as [Read|(x & -> & Write)].
  - eapply range_statement; [exact Plain| |intros; apply Inner| |apply Scope|exact (Tail env Env)].
    + destruct (range_operand _ _ Valid) as [Operand Sub].
      apply (expression_at z path i a j f Found Linear NoMap n Calls ns env _ Env);
        [|exact (range_demand _ _ _ Demand)|exact Operand].
      apply Forall_forall. intros u H. exact (proj1 (Forall_forall _ _) Here _ (Sub u H)).
    + intros p ls _ Bind. apply (nested_stmt z path i a f _ Pass kind _ Code n Calls).
      eapply range_names; [exact Env|exact Unmarked|exact Bind|].
      intros. left. now apply Read.
  - assert (Body : forall p ls, write_place i a p -> range_binding i a t [x] p env ls ->
      bound_result i a n (inner sc kind cur ls s) (kind_control i a kind)).
    { intros p ls Access Name. apply (nested_stmt z path i a f _ Pass kind _ Code n Calls).
      eapply range_names; [exact Env|exact Unmarked|exact Name|]. intros. now right. }
    destruct (writable_range ns t x e Range Write) as [[-> Own]|[-> Own]].
    + eapply monomials_loop; [|exact Plain|intros; apply Inner|exact Body|apply Scope|exact (Tail env Env)].
      exact (assigned z path i a _ _ _ (proj1 (proj2 Env)) Own).
    + destruct (known_owner z path i a _ _ _ (proj1 (proj2 Env)) Own) as (b & Bind & Right & Birth).
      eapply premises_loop; [exact Linear|exact Birth|exact Right|exact Bind|exact Plain|
        intros; apply Inner|exact Body|apply Scope|exact (Tail env Env)].
Qed.
End Ranges.
