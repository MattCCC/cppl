(* The lexical binding remembers an owner's Begin on the selected
   execution. Borrowing an lvalue instead keeps the original place,
   including any restriction on reading a whole receiver. *)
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
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessRoute.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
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

Lemma ordinary_links : forall env, @linked stack_only unobserved env.
Proof. split; [intros x f _ H; discriminate H|intros; reflexivity]. Qed.

Lemma plain_constructor : forall t rhs, W.plain t = true ->
  Text.constructed_class marks t rhs = None.
Proof.
  intros * Plain. unfold W.plain in Plain.
  unfold Text.constructed_class. destruct (named_class _ _); [discriminate|].
  destruct rhs as [| | |[]]; reflexivity.
Qed.

Lemma binder_mark : forall j f x t, kernel_function j = Some f ->
  In (x,t) (function_binders f) -> W.named (scope_of f) x = negb (W.plain t).
Proof.
  intros * Found Here. unfold W.named,W.plain. rewrite (W.exact_name _ _ _ _ Found Here).
  destruct (named_class _ _); reflexivity.
Qed.

Section Declarations.
Variable z : O.ghost * drawing.
Variable path : NativeUnrBufferOperandOrigin.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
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

Lemma ordinary_return : forall sc env e, known sc env -> W.expression sc e = true ->
  implicit_read i a env e.
Proof.
  intros sc env e [_ Rights] Uses. destruct e; try exact I.
  cbn [W.expression] in Uses. apply negb_true_iff in Uses.
  intros u p Bind. specialize (Rights _ _ Bind). cbn [local_right] in Rights.
  rewrite Uses in Rights. exact (writable_read i a _ Rights).
Qed.

Lemma call_value : forall sc env e,
  runs (evaluated sc env e) (returns e) -> runs (evaluated sc env e) gives.
Proof.
  intros * Get. eapply widen_result; [exact Get|exact (call_permitted _ _ e)].
Qed.

Definition initial_right sc t rhs v :=
  results v /\ (self_initializer sc t rhs = true -> self_contained v = true).

Lemma local_value : forall sc env t rhs u,
  local_type kernel_names sc (Text.declared env) t = Some u ->
  (forall e, In e (init_terms rhs) -> runs (evaluated sc env e) (returns e)) ->
  runs (initial sc env u rhs) (initial_right sc t rhs).
Proof.
  intros * Resolved Each. destruct (self_initializer sc t rhs) eqn:Shape.
  - eapply widen_result with (P := self_value i a).
    + eapply self_initial_value; [exact Shape|exact Resolved|].
      intros e -> Call. specialize (Each e (or_introl eq_refl)).
      unfold call_result in Each. now rewrite Call in Each.
    + intros v [Good Owner]. exact (conj Good (fun _ => Owner)).
  - eapply widen_result with (P := results).
    + apply init_value_result. intros e Here. apply call_value. now apply Each.
    + intros v Good. split; [exact Good|]. intro H. congruence.
Qed.

Inductive local_binding sc t rhs : link -> Prop :=
| ObjectCreated : forall u b, writes (at_cell b) ->
    (self_initializer sc t rhs = true -> self_birth z path b) ->
    local_binding sc t rhs (LObj u (at_cell b))
| ReferenceCreated : forall u p, is_reference t = true -> reads p ->
    local_binding sc t rhs (LRef u p).

Lemma local_extension : forall sc env t x rhs l,
  W.named sc x = false -> known sc env -> local_binding sc t rhs l ->
  known sc ((x,l)::env).
Proof.
  intros * Name Env Bind. destruct Bind as [u b Write Mark|u p Ref Read];
    apply locals_cons; [exact Env|exact I|cbn [local_right]; now rewrite Name
                       |exact Env|exact I|cbn [local_right]; now rewrite Name].
Qed.

Lemma owner_bound : forall sc env t x rhs l, local_binding sc t rhs l ->
  self_initializer sc t rhs = true ->
  exists b, binding_at ((x,l)::env) x (at_cell b) /\ writes (at_cell b) /\ self_birth z path b.
Proof.
  intros * Bind Shape. destruct Bind as [u b Write Birth|u p Ref Read].
  - exists b. split; [exists u; left; cbn [assoc]; now rewrite String.eqb_refl|].
    exact (conj Write (Birth Shape)).
  - unfold self_initializer in Shape. rewrite Ref in Shape. discriminate.
Qed.

Theorem ordinary_declaration : forall j f kind current env t x rhs k Q,
  kernel_function j = Some f -> In (x,t) (function_binders f) ->
  W.plain t = true -> D.data_init rhs = true -> known (scope_of f) env ->
  (forall e, In e (init_terms rhs) -> runs (evaluated (scope_of f) env e) (returns e)) ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall l, local_binding (scope_of f) t rhs l -> known (scope_of f) ((x,l)::env) ->
    checked (k ((x,l)::env)) Q) ->
  checked (execute (scope_of f) kind current env (SDecl t x rhs) k) Q.
Proof.
  intros * Found Here Plain Data Env Each Scope Next.
  pose proof (binder_mark _ _ _ _ Found Here) as Name. rewrite Plain in Name.
  assert (Go : forall l, local_binding (scope_of f) t rhs l -> checked (k ((x,l)::env)) Q).
  { intros l Bind. apply Next; [exact Bind|exact (local_extension _ _ _ _ _ _ Name Env Bind)]. }
  rewrite (D.declaration_form _ _ _ _ _ _ _ _ Data). unfold D.decl_program.
  destruct (is_reference t) eqn:Ref.
  - destruct rhs as [|e| |]; try solve [apply unbound_result, fault_result].
    eapply open_bind; [apply call_value; exact (Each e (or_introl eq_refl))|].
    intros r Good. apply ordinary_parameter; [exact Plain|exact Good| |].
    + intros. apply Scope, ordinary_links.
    + intros l Bound. apply Go. destruct l; try contradiction.
      * destruct Bound as [No _]. congruence.
      * apply ReferenceCreated; [exact Ref|exact (proj1 (proj2 Bound))].
  - destruct (local_type _ _ _ _) as [u|] eqn:Resolved; [|apply unbound_result, fault_result].
    rewrite (plain_constructor _ _ Plain).
    eapply open_bind; [exact (local_value _ _ _ _ _ Resolved Each)|].
    intros v [Good Owner]. apply recorded_object; [exact Good| |].
    + intro. apply Scope, ordinary_links.
    + intros b Write Birth. apply Go, ObjectCreated; [exact Write|].
      intro Shape. exists v. exact (conj (Owner Shape) Birth).
Qed.
End Declarations.
