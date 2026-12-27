(* Match the declarations of a captured lambda to its defining
   function. Callback execution uses the same block scope rule as
   every other statement, including automatic cleanup. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints.
From CppL Require Import NativeUnrBufferPushText.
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

Lemma matched_type : forall x y, same_type x y = true -> x = y.
Proof.
  fix IH 1. intros x y. destruct x as [name xs|v| | | | | | |]; destruct y;
    try discriminate; try reflexivity.
  - intro Test. apply andb_prop in Test as [Head Rest].
    apply String.eqb_eq in Head. subst name. f_equal.
    revert l Rest. induction xs as [|u us More]; intros [|v vs] Both;
      try discriminate; [reflexivity|].
    apply andb_prop in Both as [First Tail].
    exact (f_equal2 (@cons cty) (IH _ _ First) (More _ Tail)).
  - intro Eq. now apply Z.eqb_eq in Eq; subst.
  - intro Eq. f_equal. now apply IH.
  - intro Eq. f_equal. now apply IH.
  - intro Eq. f_equal. now apply IH.
  - intro Eq. f_equal. now apply IH.
  - intro Eq. f_equal. now apply IH.
  - intro Eq. f_equal. now apply String.eqb_eq.
Qed.

Definition binder_present (bs : list (string * cty)) b :=
  existsb (fun a => String.eqb (fst b) (fst a) && same_type (snd b) (snd a)) bs.

Lemma binder_member : forall bs b, binder_present bs b = true -> In b bs.
Proof.
  intros bs [x t] Match. apply existsb_exists in Match as ([y u] & Here & Test).
  apply andb_prop in Test as [Name Ty]. apply String.eqb_eq in Name. apply matched_type in Ty.
  cbn [fst snd] in Name,Ty. now subst.
Qed.

Definition lambda_binders f e :=
  match e with
  | ELambda _ _ _ s => forallb (binder_present (function_binders f)) (stmt_binders s)
  | _ => true end.
Lemma captured_binders : forallb (fun jf => at_heap_level (snd jf) ||
    forallb (lambda_binders (snd jf)) (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition block_info f kind s :=
  incl (stmt_binders s) (function_binders f) /\
  @instructions stack_only unobserved s = true /\
  source_part f (stmt_expressions s) /\ returns_of kind s.

Section Blocks.
Variable j : positive.
Variable f : func.
Hypothesis Found : kernel_function j = Some f.
Local Abbreviation sc := (scope_of f).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Lemma client_code : at_heap_level f = false.
Proof.
  unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Test; [discriminate|]. injection Found as ->. exact Test.
Qed.

Lemma lambda_info : forall cap ps r s kind, source_term f (ELambda cap ps r s) ->
  returns_of kind s -> block_info f kind s.
Proof.
  intros * Site Returns.
  pose proof (proj1 (site_head _ _ Site)) as Here.
  pose proof (proj1 (W.function_uses _ _ Found)) as Member.
  pose proof (proj1 (forallb_forall _ _) captured_binders _ Member) as Names.
  pose proof (proj1 (forallb_forall _ _) lambda_sites _ Member) as Sites.
  cbn [snd] in Names,Sites. rewrite client_code in Names,Sites.
  pose proof (proj1 (forallb_forall _ _) Names _ Here) as Binders.
  pose proof (proj1 (forallb_forall _ _) Sites _ Here) as Location.
  apply andb_prop in Location as [_ Test].
  change (unmarked_locals s && @instructions with_closures unobserved s = true) in Test.
  split; [intros b InB; apply binder_member; exact (proj1 (forallb_forall _ _) Binders b InB)|].
  exact (conj (checked_instructions _ (proj2 (andb_prop _ _ Test)))
    (conj (Forall_inv_tail Site) Returns)).
Qed.

Definition source_region kind s :=
  incl (stmt_binders s) (function_binders f) /\
  @instructions stack_only unobserved s = true /\
  incl (stmt_expressions s) (function_expressions f) /\ returns_of kind s.

Lemma function_region : forall s kind, fn_body f = Some s -> declared_kind f = Some kind ->
  source_region kind s.
Proof.
  intros * Source Kind.
  pose proof (proj1 (forallb_forall _ _) (@checked_bodies stack_only unobserved) _
    (proj1 (W.function_uses _ _ Found))) as Check.
  unfold body_ok in Check. cbn [snd] in Check. rewrite client_code, Source in Check.
  pose proof (proj2 (function_returns _ _ _ Found Kind)) as Values. rewrite Source in Values.
  split.
  - unfold function_binders. rewrite Source. intros b Here. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. now right.
  - split; [exact (proj2 (andb_prop _ _ Check))|]. split; [|exact Values].
    unfold function_expressions. rewrite Source. intros e Here. apply in_or_app. right.
    apply in_or_app. now right.
Qed.

Lemma function_info : forall s kind, fn_body f = Some s -> declared_kind f = Some kind ->
  source_part f (stmt_expressions s) -> block_info f kind s.
Proof.
  intros * Source Kind Part.
  destruct (function_region s kind Source Kind) as [Names [Test [_ Values]]].
  exact (conj Names (conj Test (conj Part Values))).
Qed.

Lemma syntax_scope : forall s kind, incl (stmt_binders s) (function_binders f) ->
  @instructions stack_only unobserved s = true ->
  forall current env k, (forall ls, regular (k ls)) -> regular (execute sc kind current env s k).
Proof.
  intros * Names Test current env k Tail.
  assert (Typed : forall x t n types, In (x,t) (function_binders f) ->
    named_class (mk_classes marks) t = Some n ->
    sc = check_scope /\ n = "FrameBuffer" /\
    exists c, local_type kernel_names sc types t = Some (RVec (RClass c))).
  { intros * Here Mark. destruct (W.function_uses _ _ Found) as [Member [Heap _]].
    split; [|exact (marked_local _ _ _ _ _ _ Member Heap Here Mark)].
    rewrite <- (W.exact_name _ _ _ _ Found Here) in Mark.
    exact (proj1 (local_objects _ _ _ Mark)). }
  eapply (@statements_scope stack_only unobserved sc (function_binders f) Typed s Names Test);
    [apply ordinary_links|intros; apply Tail].
Qed.

Lemma regular_statement : forall s kind, block_info f kind s ->
  forall current env k, (forall ls, regular (k ls)) -> regular (execute sc kind current env s k).
Proof.
  intros * [Names [Test _]]. exact (syntax_scope s kind Names Test).
Qed.

Lemma region_scope : forall s kind, source_region kind s ->
  forall current env k, (forall ls, regular (k ls)) -> regular (execute sc kind current env s k).
Proof.
  intros * [Names [Test _]]. exact (syntax_scope s kind Names Test).
Qed.
End Blocks.
