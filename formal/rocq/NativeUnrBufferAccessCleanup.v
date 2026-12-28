(* A Scope may update the referenced counter even during unwinding.
   A FrameBuffer destructor instead runs with the receiver grant.
   The continuation after either destructor leaves the automatic cell. *)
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
  NativeUnrBufferControl NativeUnrBufferAccessFlow.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel.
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
Module Fuel := NativeUnrBufferFuel.

#[local] Instance policy : reference_policy := SeparateMembers.
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation scoped_at := (@scoped stack_only unobserved).

Section Cleanup.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation checked := (bound_result i a n).

Lemma writable_field : forall p f, writes p -> writes (NativeCxxValue.member p f).
Proof.
  intros * W. eapply write_projection; [exact W|]. split; [reflexivity|now exists [PField f]].
Qed.

Lemma reference_target : forall v p, results v -> writes p ->
  writes (match v with VRef q => q | _ => p end).
Proof. intros v p V W. destruct v; try exact W. exact (V _ (O.nodes_self _)). Qed.

Lemma fuel_release : forall p, writes p ->
  runs (Text.call 25 [RLoc p]) (fun r => r = RVal VUnit).
Proof.
  intros p Right K k Catch Next. apply protect_call. intros m Less.
  eapply protect_fewer; [exact (Nat.lt_le_incl _ _ Less)|].
  rewrite Fuel.fuel_body. apply protect_enter.
  assert (Exit : safe (Noexcept :: Caller k :: K) Fuel.finish_cleanup).
  { apply protect_leave, protect_return, Next. reflexivity. }
  assert (Flag : gives (RLoc (Fuel.entered_flag p))).
  { apply writable_read, writable_field. exact Right. }
  apply (A.truth_result i a n _ Flag); [apply catch_noexcept|].
  intros yes _. rewrite Fuel.condition_result. destruct yes; [|exact Exit].
  assert (Slot : writes (Fuel.fuel_at p)) by (now apply writable_field).
  apply protect_peek; [now apply writable_read|]. intros v V. rewrite Fuel.actual_increment.
  unfold Fuel.increase. apply A.compound_result.
  - apply writable_field, reference_target; assumption.
  - apply O.every_leaf; [reflexivity|exact I].
  - apply catch_noexcept.
  - intros. exact Exit.
Qed.

Definition release j p := L.sequel (Text.call j [RLoc p]) (fun _ => L.done tt).

Lemma ordinary_destructor : forall t j, destructor kernel_tables t = Some j ->
  j = 25%positive.
Proof.
  assert (D : destructors kernel_tables = [(9%positive,25%positive)]) by (vm_compute; reflexivity).
  intros t j Found. destruct t; try discriminate Found.
  cbn [destructor] in Found. rewrite D in Found. cbn [for_class] in Found.
  destruct (Pos.eqb _ _); [now injection Found|discriminate].
Qed.

Lemma release_scope : forall p, regular (release 25 p).
Proof.
  intro. unfold release. apply bind_scope; [apply ordinary_call; reflexivity|intro; apply done_scope].
Qed.

Lemma protect_cleanup : forall B last (body : L.prog B) Q K k,
  runs last (fun _ : unit => True) ->
  (forall c, scoped_at K closed c -> scoped_at K closed (L.quiet last (fun _ => c))) ->
  checked body Q -> caught K -> (forall v, Q v -> safe K (k v)) ->
  (forall v, scoped_at K closed (k v)) -> safe K (L.destroying last body k).
Proof.
  intros * Last Scope Body Catch Next Tail. apply protect_enter, Body.
  - apply catch_destructor. intro e. apply Last; [apply catch_unwinding|].
    intros _ _. now apply protect_cleaned.
  - intros x X. apply protect_leave. apply quiet_result with (Q := fun _ => True);
      [exact Last|exact Catch|intros; exact (Next x X)].
  - intro v. exact (Scope _ (Tail v)).
Qed.

Theorem recorded_object : forall B t v (body : place -> L.prog B) Q, results v ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> recorded b v -> checked (body (at_cell b)) Q) ->
  checked (Text.with_object kernel_tables marks None t v body) Q.
Proof.
  intros * V Scope Body. unfold Text.with_object.
  cbn [Text.constructor_of Text.destructor_of].
  destruct (destructor kernel_tables t) as [j|] eqn:Found; [|now apply recorded_cell].
  rewrite (ordinary_destructor _ _ Found).
  apply recorded_cell; [exact V| |].
  - intro p. apply destroy_scope; [exact (release_scope p)|apply Scope].
  - intros b W Mark K k Catch Next Tail. eapply protect_cleanup; [| |apply Body; assumption|exact Catch|exact Next|exact Tail].
    + eapply bind_result; [apply fuel_release; exact W|intros; apply done_result; exact I].
    + intros c C. apply quiet_scope; [apply release_scope|intros; exact C].
Qed.

Theorem ordinary_object : forall B t v (body : place -> L.prog B) Q, results v ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> checked (body (at_cell b)) Q) ->
  checked (Text.with_object kernel_tables marks None t v body) Q.
Proof. intros * V Scope Body. apply recorded_object; [exact V|exact Scope|intros; now apply Body]. Qed.
End Cleanup.

Section Marked.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation held := (handle i z).

Lemma held_cleanup_scope : forall b K c,
  scoped_at (Automatic b::K) closed c ->
  scoped_at (Automatic b::K) closed (L.quiet (release 88 (at_cell b)) (fun _ => c)).
Proof.
  intros * Tail. split; [exact I|]. split; [exact I|].
  apply cleanup; [reflexivity|now right; left|intro; exact Tail].
Qed.

Lemma marked_object : forall B cl (body : place -> L.prog B) Q,
  (forall b, held (at_cell b) -> checked (body (at_cell b)) Q) ->
  checked (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass cl))
    (VVec (RClass cl) []) body) Q.
Proof.
  intros * Body K k Catch Next Tail. unfold Text.with_object.
  assert (Ctor : Text.constructor_of marks (Some "FrameBuffer") = Some 83%positive) by reflexivity.
  assert (Dtor : Text.destructor_of marks (Some "FrameBuffer") = Some 88%positive) by reflexivity.
  rewrite Ctor,Dtor. apply protect_begin; [apply O.every_leaf; [reflexivity|exact I]|].
  intros b Fresh.
  apply (constructor_result z i a n 83 (at_cell b) eq_refl eq_refl (or_introl Fresh));
    [now apply catch_automatic|].
  intros r [_ Handle]. eapply protect_cleanup.
  - exact (cleanup_result z i a n _ Handle).
  - apply held_cleanup_scope.
  - exact (Body b Handle).
  - now apply catch_automatic.
  - intros x Good. apply protect_leave. exact (Next x Good).
  - exact Tail.
Qed.

Theorem marked_local_flow : forall j f env kind current t x init k Q,
  kernel_function j = Some f -> In (x,t) (function_binders f) ->
  W.plain t = false -> W.declared x t init = true ->
  (forall b u, held (at_cell b) -> checked (k ((x,LObj u (at_cell b))::env)) Q) ->
  checked (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    (scope_of f) kind current env (SDecl t x init) k) Q.
Proof.
  intros * Found Binder Class Decl Body.
  destruct (W.function_uses _ _ Found) as [Member [Client _]].
  destruct (W.marked_declaration _ _ _ _ _ Found Binder Class Decl) as [-> Sites].
  assert (Ref : is_reference t = false).
  { destruct Sites as [(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; reflexivity. }
  unfold W.plain in Class.
  destruct (named_class _ _) as [name|] eqn:Mark; [|discriminate].
  destruct (marked_local _ _ _ _ _ (Text.declared env) Member Client Binder Mark) as [-> [cl Ty]].
  intros K ret Catch Next Tail.
  rewrite (Survey.declaration_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mark Ref (or_introl eq_refl) Ty).
  apply marked_object with (Q:=Q); [intros; now apply Body|exact Catch|exact Next|exact Tail].
Qed.
End Marked.
