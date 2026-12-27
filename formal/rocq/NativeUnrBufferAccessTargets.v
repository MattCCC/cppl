(* A mutable glvalue can name an ordinary object, an explicit reference
   or an implicit member. A copied object value can also expose a reference
   field, so the field case uses the stored reference permission. *)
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
  NativeUnrBufferAccessApplications NativeUnrBufferAccessTest.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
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

Section Targets.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).
Local Abbreviation destination_ok := (method_object i a true).

Lemma target_place : forall p, writes p -> destination_ok (RLoc p).
Proof.
  intros p Write. split; [now apply writable_read|].
  intros _ q Eq. injection Eq as <-. exact Write.
Qed.

Lemma target_value : forall v, results v -> destination_ok (RVal v).
Proof. intros v Good. split; [exact Good|intros _ p Eq; discriminate]. Qed.

Lemma target_field : forall ref fld r, destination_ok r ->
  runs (Text.field_access ref fld r) destination_ok.
Proof.
  intros ref fld [v|p|p] [Value Place].
  - destruct v; try apply fault_result. cbn [Text.field_access].
    destruct (field_get _ _) as [w|] eqn:Found; [|apply fault_result].
    assert (Good : results w).
    { intros u Here. apply Value. right. exact (O.nodes_field_get _ _ _ Found u Here). }
    destruct w; apply done_result; first [apply target_value; exact Good|
      apply target_place; exact (Good _ (O.nodes_self _))].
  - eapply widen_result; [apply located_field; exact (Place eq_refl p eq_refl)|].
    intros q (x & -> & W). now apply target_place.
  - pose proof (writable_field i a p fld Value) as Right.
    assert (Move : destination_ok (RMove (NativeCxxValue.member p fld))).
    { split; [exact Right|intros _ x E; discriminate]. }
    destruct ref; [|now apply done_result].
    eapply bind_result; [apply peek_result, writable_read; exact Right|].
    intros w Good. apply done_result.
    destruct w; first [exact Move|apply target_place; exact (Good _ (O.nodes_self _))].
Qed.

Theorem target_member : forall sc env obj name, runs (evaluated sc env obj) destination_ok ->
  runs (evaluated sc env (EMember obj name)) destination_ok.
Proof.
  intros * Get. unfold evaluated. cbn [Text.eval]. eapply bind_result; [exact Get|].
  intros r Target. destruct (intern _ _); [now apply target_field|apply fault_result].
Qed.

Definition needs_reference sc env x :=
  (forall u p, assoc x env = Some (LRef u p) -> writes p) /\
  (assoc x env = None -> existsb (fun fld => String.eqb (fld_name fld) x)
    (fields_of_class kernel_names (sc_class sc)) = true ->
    forall p, Text.this_place env = Some p -> writes p).

Theorem target_identifier : forall sc env x, known sc env -> W.named sc x = false ->
  String.eqb x "std::is_same_v" = false -> needs_reference sc env x ->
  runs (evaluated sc env (EId x [])) destination_ok.
Proof.
  intros * Env Ordinary Name [Ref Field].
  unfold evaluated. cbn [Text.eval]. rewrite Name. unfold Text.variable_named.
  destruct (assoc x env) as [[t p|t p| | |]|] eqn:Bound; try apply fault_result.
  - apply done_result, target_place. pose proof (proj2 Env _ _ Bound) as Local.
    cbn [local_right] in Local. now rewrite Ordinary in Local.
  - apply done_result, target_place. exact (Ref t p eq_refl).
  - destruct (existsb _ _) eqn:Member.
    + destruct (Text.this_place env) as [p|] eqn:This; [|apply fault_result].
      destruct (intern _ _); [|apply fault_result].
      apply target_field, target_place. exact (Field eq_refl eq_refl p eq_refl).
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply done_result, target_value. exact (constant_result _ _ _ _ _ _ (proj2 static_values) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|apply fault_result].
        apply done_result, target_value. exact (constant_result _ _ _ _ _ _ (proj1 static_values) G).
Qed.

Lemma target_this : forall sc env, (forall p, Text.this_place env = Some p -> writes p) ->
  runs (evaluated sc env (EUn UDeref EThis)) destination_ok.
Proof.
  intros * Here. unfold evaluated. cbn [Text.eval].
  destruct (Text.this_place env) as [p|] eqn:At; [|apply fault_result].
  change (runs (L.done (RLoc p)) destination_ok).
  apply done_result, target_place. now apply Here.
Qed.

Lemma assignment_expression : forall sc env x y, runs (evaluated sc env x) mutable ->
  runs (evaluated sc env y) gives -> runs (evaluated sc env (EAssign x y)) gives.
Proof.
  intros * Left Right. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Right|]. intros r R.
  eapply bind_result; [exact Left|]. intros [v|p|p] Target; try apply fault_result.
  eapply widen_result; [apply assign_result; [exact (Target p eq_refl)|exact R]|].
  intros u ->. exact (writable_read i a p (Target p eq_refl)).
Qed.

(* References bound to a temporary receive a new writable cell. For
   lvalues the authority comes from the actual initializer result. *)
Theorem target_reference : forall sc env kind current t x e k Q,
  W.plain t = true -> is_reference t = true -> D.data_init (IEq e) = true ->
  W.named sc x = false -> known sc env -> runs (evaluated sc env e) destination_ok ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall u p, writes p -> known sc ((x,LRef u p)::env) -> checked (k ((x,LRef u p)::env)) Q) ->
  checked (execute sc kind current env (SDecl t x (IEq e)) k) Q.
Proof.
  intros * Plain Ref Data Name Env Get Scope Next.
  rewrite (D.declaration_form _ _ _ _ _ _ _ _ Data). unfold D.decl_program. rewrite Ref.
  eapply open_bind; [exact Get|]. intros r [Good Right].
  apply ordinary_parameter; [exact Plain|exact Good|intros; apply Scope, ordinary_links|].
  intros l Bound. pose proof (plain_extension z i a _ _ _ _ _ _ Env Name Bound) as Known.
  destruct l; try contradiction.
  - destruct Bound as [No _]. congruence.
  - apply Next; [exact (proj1 (proj2 (proj2 Bound)) (Right eq_refl))|exact Known].
Qed.
End Targets.
