(* Source regions are split without losing the enclosing function.
   Recover the regular statement proof as soon as the exceptional
   position has been consumed by its own execution lemma. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches NativeUnrBufferAccessGroups NativeUnrBufferAccessConstructionSites.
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


Lemma region_sequence : forall f kind u v, source_region f kind (SSeq u v) ->
  source_region f kind u /\ source_region f kind v.
Proof.
  intros * [Names [Test [Site Values]]].
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [A B].
  change (@instructions stack_only unobserved u && @instructions stack_only unobserved v = true) in Test.
  apply andb_prop in Test as [C D].
  cbn [stmt_expressions] in Site. apply incl_app_inv in Site as [E F].
  split.
  - exact (conj A (conj C (conj E (fun P => Values (in_or_app _ _ _ (or_introl P)))))).
  - exact (conj B (conj D (conj F (fun P => Values (in_or_app _ _ _ (or_intror P)))))).
Qed.

Definition region_check f ns s :=
  forallb ordinary_term (stmt_expressions s) && local_text f s &&
  W.statement (scope_of f) s && walk (scope_of f) ns s.

Lemma region_part : forall f es, incl es (function_expressions f) ->
  forallb ordinary_term es = true -> source_part f es.
Proof.
  intros * Here All. apply Forall_forall. intros x H.
  exact (conj (Here x H) (proj1 (forallb_forall _ _) All x H)).
Qed.

Lemma region_regular : forall f kind ns s, source_region f kind s ->
  region_check f ns s = true -> regular_code f kind ns s.
Proof.
  intros * [Names [Test [Site Values]]] Check. apply andb_prop in Check as [Check Walk].
  apply andb_prop in Check as [Check Valid]. apply andb_prop in Check as [Dest Local].
  exact (conj (conj Names (conj Test (conj (region_part f _ Site Dest) Values)))
    (conj Local (conj Valid Walk))).
Qed.

Section Calls.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Local Abbreviation support := (nested_calls z path i a).

Lemma entry_names : forall j f ls, parameters z i a (scope_of f) ls ->
  matches z path i a (fn_names j f) ls -> scoped_names z path i a (scope_of f) (fn_names j f) ls.
Proof.
  intros * Named State. exact (conj (proj1 Named)
    (conj State (callbacks_parameters z path i a _ _ Named))).
Qed.

Lemma ordinary_body : forall n, support n -> forall j f, kernel_function j = Some f ->
  separate_body j = false -> named_body z path i a n j f.
Proof.
  intros n Calls j f Found Ordinary s kind ls Source Kind _ _ Named State.
  apply (regular_body z path i a j f Found Linear NoMap s kind (fn_names j f)
    (regular_function _ _ _ _ Found Ordinary Source Kind) n Calls).
  exact (entry_names _ _ _ Named State).
Qed.

Lemma initial_permissions : forall n, support n -> forall j f, kernel_function j = Some f ->
  value_constructor j = true -> named_initializers z path i a n j f.
Proof.
  intros n Calls j f Found Initial env Names State e Site Test.
  apply andb_prop in Test as [Valid Walk].
  apply (expression_at z path i a j f Found Linear NoMap n Calls (fn_names j f) env e
    (entry_names _ _ _ Names State)); [|exact Walk|exact Valid].
  apply (ordinary_source j f _ Found); [intros ->; discriminate| |exact Site].
  unfold value_constructor in Initial. apply existsb_exists in Initial as (k & InK & Eq).
  apply Pos.eqb_eq in Eq. subst j. destruct InK as [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

Definition function_permissions n :=
  forall j f, kernel_function j = Some f -> named_body z path i a n j f.

(* One induction on the distance to the selected client suffices.
   Calls from a lambda and from an initializer use the same smaller
   distance as calls from an ordinary function body. *)
Theorem invocation_induction : forall n,
  (forall m, m < n -> support m -> forall j f, kernel_function j = Some f -> invoked_body z path i a m j f) -> support n.
Proof.
  induction n as [n IH] using lt_wf_ind. intro Step.
  assert (Before : forall m, m < n -> support m).
  { intros m Lt. apply (IH m Lt). intros k Earlier. exact (Step k (Nat.lt_trans _ _ _ Earlier Lt)). }
  split; [intros m Lt; exact (Step m Lt (Before m Lt))|]. split.
  - intros m Lt. exact (initial_permissions m (Before m Lt)).
  - intros m Lt j f cap ps r s kind ns ls Found Place Walk Safe Ret Known State Functions.
    exact (regular_body z path i a j f Found Linear NoMap s kind (block_names ps ns)
      (regular_lambda _ _ _ _ _ _ _ _ Found Place Walk Safe Ret) m (Before m Lt)
      ls (conj Known (conj State Functions))).
Qed.

Theorem calls_induction : forall n,
  (forall m, m < n -> support m -> function_permissions m) -> support n.
Proof.
  intros n Step. apply invocation_induction.
  intros m Lt Calls j f Found. apply named_invocation. exact (Step m Lt Calls j f Found).
Qed.
End Calls.
