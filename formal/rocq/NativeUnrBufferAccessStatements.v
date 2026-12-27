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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections.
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

Lemma standalone_head : forall sc e, forallb (standalone sc) (expressions e) = true ->
  standalone sc e = true.
Proof.
  intros * Pass. apply (proj1 (forallb_forall _ _) Pass). destruct e; now left.
Qed.

Lemma range_demand : forall sc ns e, examine sc ns e = true ->
  examine sc ns (range_source e) = true.
Proof.
  intros * Demand. destruct e; try exact Demand.
  destruct e; try exact Demand. destruct l as [|arg [|b es]]; try exact Demand.
  unfold range_source. cbn [on_reversed]. destruct (String.eqb _ _); [|exact Demand].
  exact (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ Demand)))).
Qed.

Definition nested_calls z path i a n :=
  shorter_bodies z path i a n /\ shorter_initializers z path i a n /\ shorter_blocks z path i a n.
Lemma earlier_calls : forall z path i a m n, m <= n ->
  nested_calls z path i a n -> nested_calls z path i a m.
Proof.
  intros * Le [Calls [Fields Blocks]].
  split; [intros r Lt; exact (Calls _ (Nat.lt_le_trans _ _ _ Lt Le))|].
  split; intros r Lt; [exact (Fields _ (Nat.lt_le_trans _ _ _ Lt Le))|
                       exact (Blocks _ (Nat.lt_le_trans _ _ _ Lt Le))].
Qed.

Section Execution.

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

Local Abbreviation support := (nested_calls z path i a).
Definition executes_at s :=
  forall kind ns, regular_code f kind ns s ->
  forall n, support n -> forall current env k, ready ns env ->
  (forall ls, regular (k ls)) ->
  (forall ls, ready (extend_names sc s ns) ls -> bound_result i a n (k ls) (kind_control i a kind)) ->
  bound_result i a n (execute sc kind current env s k) (kind_control i a kind).

Lemma nested_stmt : forall s, executes_at s -> forall kind ns, regular_code f kind ns s ->
  forall n, support n -> forall current env, ready ns env ->
  bound_result i a n (execute sc kind current env s (fun _ => L.done CNext)) (kind_control i a kind).
Proof.
  intros * Pass * Code n Calls cur env Env. apply (Pass kind ns Code n Calls cur env _ Env).
  - intros. apply done_scope.
  - intros. apply control_done. exact I.
Qed.

Lemma expression_at : forall n, support n -> forall ns env e, ready ns env ->
  source_term f e -> examine sc ns e = true -> W.expression sc e = true ->
  delivers i a n (run env e) gives.
Proof.
  intros n [Resume [Fields Blocks]] ns env e Before.
  exact (site_value z path i a n j f ns env Found Before Linear NoMap Resume Fields Blocks e).
Qed.

Lemma execute_sequence : forall u v, executes_at u -> executes_at v -> executes_at (SSeq u v).
Proof.
  intros * First Next kind ns Both n Calls cur env k Env Scope Tail.
  destruct (regular_sequence _ _ _ _ _ Both) as [A B]. cbn [Text.exec_stmt].
  apply (First kind ns A n Calls cur env _ Env).
  - intro ls. exact (regular_statement j f Found v kind (proj1 B) cur ls k Scope).
  - intros ls Ready. exact (Next kind _ B n Calls cur ls k Ready Scope Tail).
Qed.

Lemma execute_block : forall u, executes_at u -> executes_at (SBlock u).
Proof.
  intros * Pass kind ns Code n Calls cur env k Env Scope Tail.
  cbn [Text.exec_stmt]. eapply then_flow; [|exact (Scope env)|exact (Tail env Env)].
  exact (nested_stmt _ Pass kind ns Code n Calls cur env Env).
Qed.

Lemma execute_expression : forall e, executes_at (SExpr e).
Proof.
  intros * kind ns [[_ [_ [Part _]]] [Ord [Safe Use]]] n Calls cur env k Env Scope Tail.
  pose proof (standalone_head _ _ Ord) as Head.
  unfold standalone in Head. apply negb_true_iff in Head.
  apply orb_true_iff in Use as [Bad|Demand]; [congruence|].
  cbn [Text.exec_stmt]. eapply open_bind; [exact (expression_at n Calls ns env e Env Part Demand Safe)|].
  intros r _. exact (Tail env Env).
Qed.

Lemma execute_declaration : forall t x rhs, executes_at (SDecl t x rhs).
Proof.
  intros * kind ns [[Names [_ [Part _]]] [_ [Safe Use]]] n [Resume [Fields Blocks]]
    cur env k Env Scope Tail.
  eapply source_declaration; [exact Found|exact Env|exact Linear|exact NoMap|exact Resume|
    exact Fields|exact Blocks|exact (Names (x,t) (or_introl eq_refl))|exact Part|exact Safe|
    exact Use| |intros; apply Scope|exact Tail].
  intros key _ _ Own Key.
  apply (indexed_term z path i a n sc env key).
  - exact (assigned z path i a ns env "result" (proj1 (proj2 Env)) Own).
  - exact (compared_bodies z path i a n Resume).
  - exact Key.
Qed.

Lemma execute_bind : forall t xs e, executes_at (SBind t xs e).
Proof.
  intros * kind ns [[Names [_ [Part _]]] [_ [Safe Use]]] n Calls cur env k Env Scope Tail.
  eapply destructure_names; [exact Env| |exact (expression_at n Calls ns env e Env Part Use
    (proj2 (andb_prop _ _ Safe)))|intros; apply Scope|exact Tail].
  intros x Here. rewrite (binder_mark j f x TyAuto Found); [reflexivity|].
  apply Names. apply in_or_app. left. exact (in_map (fun y => (y,TyAuto)) xs x Here).
Qed.

Lemma execute_return : forall o, executes_at (SReturn o).
Proof.
  intros [e|] kind ns [[_ [_ [Part Values]]] [_ [Safe Use]]] n Calls cur env k Env Scope Tail.
  - apply return_expression; [exact (expression_at n Calls ns env e Env Part Use Safe)|].
    exact (ordinary_return _ _ _ _ _ _ (proj1 Env) Safe).
  - exact (bare_return _ _ _ _ _ _ _ _ Values).
Qed.

Lemma execute_return_list : forall es, executes_at (SReturnList es).
Proof.
  intros * kind ns [[_ [_ [Part _]]] [_ [Safe Use]]] n [Resume [Fields Blocks]]
    cur env k Env Scope Tail. apply return_list. intros e Here.
  exact (observed_result z path i a n _ _ _ _ (site_list z path i a n j f ns env Found Env
    Linear NoMap Resume Fields Blocks es Part Use Safe e Here)).
Qed.

Lemma execute_throw : forall o, executes_at (SThrow o).
Proof.
  intros [e|] kind ns Code n Calls cur env k Env Scope Tail.
  - destruct e; try apply unbound_result, fault_result.
    destruct c; try apply unbound_result, fault_result.
    destruct l; [apply throw_flow|apply unbound_result, fault_result].
  - destruct cur; [apply throw_flow|apply unbound_result, fault_result].
Qed.
End Execution.
