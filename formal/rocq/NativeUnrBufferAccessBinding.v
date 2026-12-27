(* The existing scope check excludes a marked constructor at the
   beginning of an ordinary parameter's lifetime. Carry the original
   continuation through the extra Leave of each such lifetime. *)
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
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic.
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

Local Abbreviation ordinary_scope := (@scoped stack_only unobserved).
Local Abbreviation regular := (@respects stack_only unobserved _).

Lemma no_open : forall K c, ordinary_scope K closed c -> forall b v, ~ builds b v c.
Proof.
  intros * Checked b v (cl & j & k & _ & -> & Beg).
  destruct (proj1 Checked Beg) as [p [_ []]].
Qed.

Section Bind.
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

Definition bound_result {B} (p : L.prog B) (Q : B -> Prop) :=
  forall K k, caught K -> (forall v, Q v -> safe K (k v)) ->
    (forall v, ordinary_scope K closed (k v)) -> safe K (p k).

Lemma unbound_result : forall B (p : L.prog B) Q, runs p Q -> bound_result p Q.
Proof. intros * Get K k Catch Next _. exact (Get K k Catch Next). Qed.
Lemma recorded_cell : forall B v (body : place -> L.prog B) Q, results v ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> recorded b v -> bound_result (body (at_cell b)) Q) ->
  bound_result (L.with_cell v body) Q.
Proof.
  intros * Value Scoped Body K k Catch Next Tail. apply protect_recorded; [exact Value| |].
  - intro b. refine (no_open (Automatic b::K) _ _ b v).
    apply Scoped. intro u. exact (Tail u).
  - intros b Right Mark. apply Body; [exact Right|exact Mark|now apply catch_automatic| |].
    + intros u H. apply protect_leave. exact (Next u H).
    + intro u. exact (Tail u).
Qed.

Lemma ordinary_cell : forall B v (body : place -> L.prog B) Q, results v ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> bound_result (body (at_cell b)) Q) ->
  bound_result (L.with_cell v body) Q.
Proof. intros * V Scope Body. apply recorded_cell; [exact V|exact Scope|intros; now apply Body]. Qed.

(* If a reference is initialized from an lvalue it receives exactly
   that address. Temporaries have their own distinct writable cell. *)
Definition reference_place r p :=
  reads p /\ (mutable r -> writes p) /\
  match r with
  | RVal _ => exists b, p = at_cell b
  | RLoc q | RMove q => p = q
  end.

Lemma reference_result : forall B t r (body : place -> L.prog B) Q, gives r ->
  (forall p, regular (body p)) ->
  (forall p, reference_place r p -> bound_result (body p) Q) ->
  bound_result (L.bind_reference kernel_layout t r body) Q.
Proof.
  intros B t [v|p|p] body Q Value Scoped Body K k Catch Next Tail.
  - apply (initialize_result i a n t v Value); [exact Catch|]. intros w W.
    apply ordinary_cell with (Q:=Q); [exact W|exact Scoped| |exact Catch|exact Next|exact Tail].
    intros b Right. apply Body. split; [now apply writable_read|].
    split; [exact (fun _ => Right)|now exists b].
  - assert (Ref : reference_place (RLoc p) p).
    { exact (conj Value (conj (fun Target => Target p eq_refl) eq_refl)). }
    specialize (Body p Ref K k Catch Next Tail).
    destruct t; try exact Body; apply protect_peek;
      first [exact Value|intros v _; destruct (_ || _); [exact Body|apply protect_fault]].
  - assert (Ref : reference_place (RMove p) p).
    { exact (conj (writable_read i a _ Value) (conj (fun _ => Value) eq_refl)). }
    specialize (Body p Ref K k Catch Next Tail).
    destruct t; try exact Body; apply protect_peek;
      first [exact (proj1 Ref)|intros v _; destruct (_ || _); [exact Body|apply protect_fault]].
Qed.

Definition binding_right t r l :=
  match l with
  | LObj _ p => is_reference t = false /\ exists b, p = at_cell b /\ writes p
  | LRef _ p => is_reference t = true /\ reference_place r p
  | _ => False
  end.

Lemma object_result : forall B t r (body : place -> L.prog B) Q, gives r ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> bound_result (body (at_cell b)) Q) ->
  bound_result (L.sequel (L.into kernel_layout t r) (fun v => L.with_cell v body)) Q.
Proof.
  intros * Value Scoped Body K k Catch Next Tail.
  apply (into_result i a n t r Value); [exact Catch|]. intros v V.
  exact (ordinary_cell _ _ _ _ V Scoped Body K k Catch Next Tail).
Qed.

Lemma spanned_object : forall B r (body : place -> L.prog B) Q, gives r ->
  (forall p, regular (body p)) ->
  (forall b, writes (at_cell b) -> bound_result (body (at_cell b)) Q) ->
  bound_result (L.spanned r (fun q =>
    L.sequel (L.into kernel_layout RSpan q) (fun v => L.with_cell v body))) Q.
Proof.
  intros B [v|p|p] body Q Value Scoped Body; try solve [apply object_result; assumption].
  destruct v; try solve [apply object_result; assumption].
  apply ordinary_cell; [exact Value| |].
  - intro p. apply bind_scope; [apply into_scope|]. intro. apply cell_scope. exact Scoped.
  - intros b W. apply object_result; [apply writable_read; exact W|exact Scoped|exact Body].
Qed.

Theorem ordinary_parameter : forall B sc t x r env (body : links -> L.prog B) Q,
  W.plain t = true -> gives r ->
  (forall l, object_link l -> regular (body ((x,l)::env))) ->
  (forall l, binding_right t r l -> bound_result (body ((x,l)::env)) Q) ->
  bound_result (Text.declare kernel_names kernel_layout marks sc t x r env body) Q.
Proof.
  intros * Plain Value Scoped Body. unfold Text.declare.
  destruct (resolved _ _ _) as [u|]; [|apply unbound_result, fault_result].
  destruct (is_reference t) eqn:Ref.
  - unfold W.plain in Plain. destruct (named_class _ _); [discriminate Plain|].
    apply reference_result; [exact Value|intro; apply Scoped; exact I|].
    intros p Here. apply Body. exact (conj Ref Here).
  - assert (Right : forall u b, writes (at_cell b) ->
      bound_result (body ((x,LObj u (at_cell b))::env)) Q).
    { intros u' b Free. apply Body. split; [exact Ref|now exists b]. }
    destruct u; first [apply spanned_object | apply object_result];
      first [exact Value|intro; apply Scoped; exact I|apply Right].
Qed.
End Bind.
