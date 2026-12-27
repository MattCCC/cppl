(* Normal statement induction handles every source position except
   the iterator update, the two copied members and the seven marked
   appends. Check that decomposition on the captured functions. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite.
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

Definition field_loop e :=
  match e with
  | EMember (EId x []) fld => String.eqb x "result" && String.eqb fld "monomials"
  | _ => false end.
Definition standalone sc e :=
  negb (marked_push_statement sc e || term_index e || field_loop e).
Definition local_text f s :=
  forallb (standalone (scope_of f)) (stmt_expressions s).
Definition local_lambda_text f e :=
  match e with ELambda _ _ _ s => local_text f s | _ => true end.
Definition separate_body (j : positive) :=
  existsb (Pos.eqb j) [299;301;462]%positive || goal_client j.
Definition separated (jf : positive * func) :=
  let f := snd jf in at_heap_level f ||
    (forallb (local_lambda_text f) (function_expressions f) &&
     (separate_body (fst jf) ||
       match fn_body f with Some s => local_text f s | None => true end)).
Lemma separated_text : forallb separated kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition regular_code f kind ns s :=
  block_info f kind s /\ local_text f s = true /\
  W.statement (scope_of f) s = true /\ walk (scope_of f) ns s = true.

Lemma split_body : forall j f, kernel_function j = Some f ->
  forallb (local_lambda_text f) (function_expressions f) = true /\
  (separate_body j || match fn_body f with Some s => local_text f s | None => true end) = true.
Proof.
  intros * Found.
  pose proof (proj1 (forallb_forall _ _) separated_text _ (proj1 (W.function_uses _ _ Found))) as All.
  unfold separated in All. cbn [snd fst] in All. rewrite (client_code _ _ Found) in All.
  exact (andb_prop _ _ All).
Qed.

Lemma regular_lambda : forall j f cap ps r s kind ns, kernel_function j = Some f ->
  source_term f (ELambda cap ps r s) ->
  walk (scope_of f) (block_names ps ns) s = true ->
  W.statement (scope_of f) s = true -> returns_of kind s ->
  regular_code f kind (block_names ps ns) s.
Proof.
  intros * Found Site Walk Valid Returns. split; [eapply lambda_info; eassumption|].
  pose proof (proj1 (split_body _ _ Found)) as All.
  exact (conj (proj1 (forallb_forall _ _) All _ (proj1 (site_head _ _ Site))) (conj Valid Walk)).
Qed.

Lemma regular_function : forall j f s kind, kernel_function j = Some f ->
  separate_body j = false -> fn_body f = Some s -> declared_kind f = Some kind ->
  regular_code f kind (fn_names j f) s.
Proof.
  intros * Found Std Source Kind.
  pose proof (proj2 (split_body _ _ Found)) as All. rewrite Std, Source in All.
  split.
  - eapply function_info; [exact Found|exact Source|exact Kind|].
    apply (ordinary_source j f _ Found).
    + intros ->. discriminate.
    + exact (proj2 (proj1 (orb_false_iff _ _) Std)).
    + unfold function_expressions. rewrite Source. intros e Here.
      apply in_or_app. right. apply in_or_app. now right.
  - exact (conj All (conj (W.body_uses _ _ _ Found Source) (function_demands _ _ _ Found Source))).
Qed.

Lemma regular_sequence : forall f kind ns u v, regular_code f kind ns (SSeq u v) ->
  regular_code f kind ns u /\ regular_code f kind (extend_names (scope_of f) u ns) v.
Proof.
  intros * [[Names [Test [Site Values]]] [Plain [Use Walk]]].
  cbn [stmt_binders] in Names. apply incl_app_inv in Names as [A B].
  change (@instructions stack_only unobserved u && @instructions stack_only unobserved v = true) in Test.
  apply andb_prop in Test as [C D].
  cbn [stmt_expressions] in Site. apply Forall_app in Site as [E F]. unfold local_text in Plain.
  cbn [stmt_expressions] in Plain. rewrite forallb_app in Plain. apply andb_prop in Plain as [G H].
  apply andb_prop in Use as [I J]. apply andb_prop in Walk as [K L].
  split.
  - split; [|exact (conj G (conj I K))].
    exact (conj A (conj C (conj E (fun P => Values (in_or_app _ _ _ (or_introl P)))))).
  - split; [|exact (conj H (conj J L))].
    exact (conj B (conj D (conj F (fun P => Values (in_or_app _ _ _ (or_intror P)))))).
Qed.
