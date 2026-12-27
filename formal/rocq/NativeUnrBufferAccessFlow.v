(* Statement continuations keep the ordinary lexical scope already
   checked for the captured program. The only control result carrying
   permissions across a function boundary is a return. *)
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
  NativeUnrBufferAccessOperands
  NativeUnrBufferControl.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions KernelEntry NativeKernelGuardWalks NativeKernelGuardEntry.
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

Section Control.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).

Definition accepts (P : rv -> Prop) c := match c with
  | CReturn r => P r
  | _ => True
  end.
Definition allowed_control := accepts gives.
Local Abbreviation flows := (fun p => checked p allowed_control).

Lemma open_bind : forall B C (p : L.prog B) (q : B -> L.prog C) P Q,
  runs p P -> (forall v, P v -> checked (q v) Q) -> checked (L.sequel p q) Q.
Proof.
  intros * Get Next K k Catch ReturnTo Tail. apply Get; [exact Catch|].
  intros v Value. exact (Next v Value K k Catch ReturnTo Tail).
Qed.

Lemma scoped_bind : forall B C (p : L.prog B) (q : B -> L.prog C) P Q,
  checked p P -> (forall v, regular (q v)) -> (forall v, P v -> checked (q v) Q) ->
  checked (L.sequel p q) Q.
Proof.
  intros * Get Scope Next K k Catch ReturnTo Tail. apply Get; [exact Catch| |].
  - intros v Value. exact (Next v Value K k Catch ReturnTo Tail).
  - intro v. exact (Scope v K k Tail).
Qed.

Section Returns.
Variable outcome : rv -> Prop.
Local Abbreviation passing := (fun p => checked p (accepts outcome)).
Lemma control_done : forall c, (accepts outcome) c -> passing (L.done c).
Proof. intros. apply unbound_result, done_result. assumption. Qed.

Lemma then_flow : forall p q, passing p -> regular q -> passing q -> passing (L.then_ p q).
Proof.
  intros * P Scope Q. unfold L.then_. eapply scoped_bind; [exact P| |].
  - intros []; first [exact Scope|apply done_scope].
  - intros [] H; first [exact Q|apply control_done; exact H].
Qed.

Lemma throw_flow : forall e, passing (L.throw e).
Proof. intros e K k Catch Ret Tail. now apply protect_raise. Qed.

Lemma handler_flow : forall p h, passing p -> (forall e q, h e = Some q -> passing q) ->
  passing (L.catching p h).
Proof.
  intros * Body Hand K k Catch Ret Tail. apply protect_enter, Body.
  - apply catch_handler; [exact Catch|]. intros e c H.
    destruct (h e) as [q|] eqn:Found; [|discriminate H]. injection H as <-.
    exact (Hand e q Found K k Catch Ret Tail).
  - intros x X. apply protect_leave. exact (Ret x X).
  - exact Tail.
Qed.

Lemma try_flow : forall p hs (one : exception_kind -> stmt -> L.prog control),
  passing p -> (forall ex h, In h hs -> passing (one ex (snd h))) ->
  passing (L.catching p (fun ex => Text.handler ex (one ex) hs)).
Proof.
  intros * Body All. apply handler_flow; [exact Body|]. intro ex.
  induction hs as [|[t s] hs IH]; [discriminate|]. cbn [Text.handler].
  destruct (NativeCxxSemantics.catches t ex).
  - intros q Eq. injection Eq as <-. exact (All ex (t,s) (or_introl eq_refl)).
  - apply IH. intros. apply All. now right.
Qed.
End Returns.

Lemma finish_flow : forall kind r, gives r -> flows (Text.finish kernel_layout kind r).
Proof.
  intros [t|] r R; cbn [Text.finish].
  - eapply open_bind; [apply into_result; exact R|intros]. now apply control_done.
  - destruct r; first [apply unbound_result, fault_result|apply control_done;
      first [exact R|apply writable_read; exact R]].
Qed.

Lemma returned_result : forall kind c, allowed_control c ->
  runs (Text.returned kind c) gives.
Proof.
  intros kind [] V; cbn [Text.returned]; try apply fault_result;
    try solve [apply done_result; exact V].
  destruct kind as [t|]; [destruct t|]; first [apply fault_result|apply done_result;
    apply O.every_leaf; [reflexivity|exact I]].
Qed.

Lemma body_flow : forall sc kind stmt env,
  flows (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind None env stmt (fun _ => L.done CNext)) ->
  checked (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind stmt env) gives.
Proof.
  intros * Body. unfold Text.body_in. eapply scoped_bind; [exact Body|apply result_scope|].
  intros c Good. apply unbound_result. now apply returned_result.
Qed.

Section Groups.
Variable outcome : rv -> Prop.
Local Abbreviation passing := (fun p => checked p (accepts outcome)).
Lemma run_groups_flow : forall gs, Forall (fun p => regular p /\ passing p) gs ->
  regular (L.run_groups gs) /\ passing (L.run_groups gs).
Proof.
  intros gs All. induction All as [|p ps [Scope Flow] Rest [Scoped Tail]]; cbn [L.run_groups].
  - split; [apply done_scope|apply control_done; exact I].
  - split.
    + apply bind_scope; [exact Scope|intros []; first [exact Scoped|apply done_scope]].
    + eapply scoped_bind; [exact Flow| |].
      * intros []; first [exact Scoped|apply done_scope].
      * intros [] X; first [exact Tail|apply control_done; first [exact X|exact I]].
Qed.

Lemma selected_groups : forall (P : L.prog control -> Prop) v gs,
  Forall P (map snd gs) ->
  Forall P (match L.select v gs with Some qs => qs | None => L.select_default gs end).
Proof.
  intros P v gs All. induction gs as [|[ls p] gs IH]; [constructor|].
  specialize (IH (Forall_inv_tail All)). cbn [L.select L.select_default].
  destruct (existsb _ _); [exact All|].
  destruct (L.select v gs) eqn:S; [exact IH|].
  destruct (existsb _ _); assumption.
Qed.

Lemma switch_flow : forall v sc gs one,
  (forall g, In g gs -> regular (one (snd g)) /\ passing (one (snd g))) ->
  passing (L.switch v (Text.switch_groups kernel_names sc one v gs)).
Proof.
  intros * All.
  assert (Safe : Forall (fun p => regular p /\ passing p)
    (map snd (Text.switch_groups kernel_names sc one v gs))).
  2: { pose proof (selected_groups _ v _ Safe) as Ready. unfold L.switch.
       destruct (L.select v _); exact (proj2 (run_groups_flow _ Ready)). }
  induction gs as [|[ls s] gs IH]; [constructor|]. constructor.
  - exact (All (ls,s) (or_introl eq_refl)).
  - apply IH. intros. apply All. now right.
Qed.

(* Induction is on the suffix of an actual prefix ending in an access.
   It consumes a transition at Turn None even for a loop with empty body. *)
Theorem loop_flow : forall test body last,
  (forall m, m <= n -> delivers i a m test (fun _ => True)) ->
  (forall m, m <= n -> bound_result i a m body (accepts outcome)) ->
  regular last -> (forall m, m <= n -> bound_result i a m last (accepts outcome)) ->
  passing (L.repeat test body last).
Proof.
  intros * Test Body LastScope Last K k Catch Ret Tail. unfold L.repeat.
  apply protect_loop. intros m Le Back.
  assert (Exit : forall c, (accepts outcome) c -> protects i a m K (k c)).
  { intros c Value. eapply protect_fewer; [exact Le|now apply Ret]. }
  apply (Test m Le); [apply catch_turns; exact (catch_fewer i a m n K Le Catch)|]. intros [|] _.
  - apply (Body m Le); [apply catch_turns; exact (catch_fewer i a m n K Le Catch)| |].
    + intros [] C; first [apply finish_turn; apply Exit; first [exact C|exact I]|
        apply (Last m Le); [apply catch_turns; exact (catch_fewer i a m n K Le Catch)|intros; exact Back|intro; exact I]].
    + intros []; first [exact I|apply LastScope; intro; exact I].
  - apply finish_turn, Exit. exact I.
Qed.
End Groups.
End Control.
Arguments control_done {_ _} _ _ _ {outcome} _ _.
