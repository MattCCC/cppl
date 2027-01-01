(* Constructors invoked by the captured client. Every call supplies the
   complete list here. Other uses of Text.complete, including the default
   constructor nested inside a member initializer, retain their defaults. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations.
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

Definition value_constructor k := existsb (Pos.eqb k) [10;38;372]%positive.
Definition constructor_site e :=
  match e with
  | ECall (EFunction k) es =>
    match kernel_function k with Some g =>
      if initializing g && negb (no_receiver g) then
        Nat.eqb (List.length es) (List.length (fn_params g)) &&
        Nat.eqb (List.length (fn_defaults g)) (List.length (fn_params g)) &&
        negb (self_call e) && negb (materialized e) && (stores_references k || value_constructor k)
      else true
    | _ => true end
  | _ => true end.
Lemma all_constructor_sites : forallb (fun jf => at_heap_level (snd jf) ||
  forallb constructor_site (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem construction_site : forall j f k g es, kernel_function j = Some f ->
  In (ECall (EFunction k) es) (function_expressions f) -> kernel_function k = Some g ->
  initializing g = true -> no_receiver g = false ->
  List.length es = List.length (fn_params g) /\
  List.length (fn_defaults g) = List.length (fn_params g) /\
  self_call (ECall (EFunction k) es) = false /\
  materialized (ECall (EFunction k) es) = false /\
  (stores_references k = true \/ value_constructor k = true).
Proof.
  intros * Found Here Called Ctor Method.
  pose proof (proj1 (forallb_forall _ _) all_constructor_sites _
    (proj1 (W.function_uses _ _ Found))) as All.
  cbn [snd] in All. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [h|]; [|discriminate].
  destruct (at_heap_level h) eqn:Client; [discriminate|]. injection Found as ->.
  rewrite Client in All. pose proof (proj1 (forallb_forall _ _) All _ Here) as Test.
  unfold constructor_site in Test. rewrite Called, Ctor, Method in Test.
  cbn [negb andb] in Test. repeat rewrite andb_true_iff in Test.
  destruct Test as [[[[Size Count] Result] Category] Form].
  split; [now apply Nat.eqb_eq|]. split; [now apply Nat.eqb_eq|].
  split; [now apply negb_true_iff|]. split; [now apply negb_true_iff|now apply orb_true_iff].
Qed.

Definition initial_demand k f e :=
  W.expression (scope_of f) e && examine (scope_of f) (fn_names k f) e.
Definition initial_demands k f :=
  forallb (fun q => forallb (initial_demand k f) (init_terms (snd q))) (fn_inits f) &&
  forallb (fun fld => forallb (simple_term false (scope_of f)) (init_terms (fld_init fld)))
    (fields_of_class kernel_names (fn_class f)).

Lemma initial_values : forall k f, value_constructor k = true -> kernel_function k = Some f ->
  W.plan k = None /\ fn_body f = Some (SBlock SSkip) /\ initial_demands k f = true.
Proof.
  intros * Key Found. unfold value_constructor in Key.
  apply existsb_exists in Key as (l & Inside & Eq). apply Pos.eqb_eq in Eq. subst k.
  assert (Test : match kernel_function l with Some g =>
    W.plan l = None /\ fn_body g = Some (SBlock SSkip) /\ initial_demands l g = true
    | None => False end).
  { destruct Inside as [<-|[<-|[<-|[]]]]; vm_compute; repeat split; reflexivity. }
  now rewrite Found in Test.
Qed.

Lemma reference_selected : forall k f, W.plan k = None ->
  forall x, referenced_name x = true -> write_param k f x = true.
Proof.
  intros * Ordinary x Use. unfold write_param. rewrite Ordinary.
  apply orb_true_iff. left. unfold referenced_name in Use. cbn [member_of] in Use.
  repeat rewrite orb_true_iff in Use. destruct Use as [Eq|[Eq|[Eq|[Eq|[Eq|Bad]]]]];
    try discriminate Bad; apply String.eqb_eq in Eq; now subst x.
Qed.

Lemma initial_member : forall f x v e, In (x,v) (fn_inits f) -> In e (init_terms v) ->
  incl (expressions e) (function_expressions f).
Proof.
  intros * Here Part u InU. unfold function_expressions. apply in_or_app. right.
  apply in_or_app. left. apply in_flat_map. exists (x,v). split; [exact Here|].
  cbn [snd]. destruct v; cbn [init_terms] in Part; try contradiction.
  1: { destruct Part as [<-|[]]. exact InU. }
  all: clear Here; cbn [init_expressions];
    match type of Part with In _ ?es => induction es as [|a es IH] end; [contradiction|];
    destruct Part as [<-|Tail]; apply in_or_app; [now left|right; now apply IH].
Qed.
