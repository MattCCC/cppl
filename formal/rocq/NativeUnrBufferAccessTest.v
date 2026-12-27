(* The body of a condition declaration runs inside the lifetime of
   its binding. A type alias can name a location, but does not confer
   the right to write that location. *)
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
  NativeUnrBufferAccessLocals NativeUnrBufferAccessRange NativeUnrBufferOperands.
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

Section Tests.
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

Lemma plain_extension : forall sc env t x r l, known sc env -> W.named sc x = false ->
  binding_right i a t r l -> known sc ((x,l)::env).
Proof.
  intros * Env Name Right. apply locals_cons; [exact Env|destruct l; first [exact I|contradiction]|].
  destruct l; try contradiction; cbn [local_right]; rewrite Name.
  - destruct Right as (_ & b & _ & Write). exact Write.
  - exact (proj1 (proj2 Right)).
Qed.

Lemma read_extensions : forall sc xs env ls,
  known sc env -> (forall x, In x xs -> W.named sc x = false) ->
  read_names i a xs env ls -> known sc ls.
Proof.
  intros * Env Plain Names. revert Env Plain.
  induction Names as [env|x xs env p ls Read More IH]; intros Env Plain; [exact Env|].
  apply IH; [|intros; apply Plain; now right].
  apply locals_cons; [exact Env|exact I|].
  cbn [local_right]. now rewrite (Plain x (or_introl eq_refl)).
Qed.

Lemma range_extension : forall sc t xs p env ls, known sc env ->
  (forall x, In x xs -> W.named sc x = false) ->
  range_binding i a t xs p env ls -> known sc ls.
Proof.
  intros sc t [|x [|y ys]] p env ls Known Names Bound;
    try solve [exact (read_extensions _ _ _ _ Known Names Bound)].
  destruct Bound as (l & -> & Right).
  exact (plain_extension _ _ _ _ _ _ Known (Names x (or_introl eq_refl)) Right).
Qed.

Lemma type_alias : forall sc kind current env x t k Q, known sc env ->
  W.statement sc (SUsing x t) = true ->
  (forall l, (match l with LType _ => True | LTypeOf p => reads p | _ => False end) ->
    known sc ((x,l)::env) -> checked (k ((x,l)::env)) Q) ->
  checked (execute sc kind current env (SUsing x t) k) Q.
Proof.
  intros * Env Pass Next. cbn [Text.exec_stmt W.statement] in *.
  destruct (declared_like t) as [y|].
  - apply negb_true_iff in Pass.
    destruct (assoc y env) as [[u p|u p| | |]|] eqn:Bound; try apply unbound_result, fault_result.
    all: pose proof (proj2 Env _ _ Bound) as Local; cbn [local_right] in Local; rewrite Pass in Local;
      apply Next; first [apply locals_cons; [exact Env|exact I|]|idtac];
      first [exact Local|apply writable_read; exact Local].
  - destruct (resolved _ _ _) as [u|]; [|apply unbound_result, fault_result].
    apply Next; [exact I|now apply locals_cons].
Qed.

Definition condition_env sc t x r env ls :=
  exists l, ls = (x,l)::env /\ binding_right i a t r l /\ known sc ls.

Lemma condition_declaration : forall sc env t x e k Q,
  W.plain t = true -> W.named sc x = false -> known sc env ->
  runs (evaluated sc env e) gives ->
  (forall ls b, @linked stack_only unobserved ls -> regular (k ls b)) ->
  (forall r ls b, gives r -> condition_env sc t x r env ls -> checked (k ls b) Q) ->
  checked (Text.test kernel_names kernel_global kernel_layout kernel_tables marks
    sc env (CDecl t x e) k) Q.
Proof.
  intros * Plain Name Env Eval Scope Next. cbn [Text.test].
  eapply open_bind; [exact Eval|]. intros r Good.
  apply ordinary_parameter; [exact Plain|exact Good| |].
  - intros l Obj. destruct l; try contradiction;
      apply bind_scope; [apply truth_scope|intro; apply Scope, ordinary_links
                        |apply truth_scope|intro; apply Scope, ordinary_links].
  - intros l Bound.
    assert (Ready : condition_env sc t x r env ((x,l)::env)).
    { exists l. exact (conj eq_refl (conj Bound (plain_extension _ _ _ _ _ _ Env Name Bound))). }
    destruct l as [u p|u p| | |]; try contradiction.
    + destruct Bound as (_ & b & _ & Write). eapply open_bind.
      * apply A.truth_result. exact (writable_read i a _ Write).
      * intros. exact (Next r _ _ Good Ready).
    + eapply open_bind; [apply A.truth_result; exact (proj1 (proj2 Bound))|].
      intros. exact (Next r _ _ Good Ready).
Qed.
End Tests.
