(* Eliminate a client target across one ordinary source operation.
   The continuation sees only what that operation actually returns.
   In particular Part extends the existing path and Anchor preserves it. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferPermissions NativeUnrBufferDistance.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Section Commands.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation memory_ok := (permits i (permitted_node i a)).
Local Abbreviation results := (permitted_value i a).

Lemma protect_command : forall K c,
  (forall p, reads_writes c p -> root p <> a) ->
  (forall s, provides (permitted_node i a) (Running c K s)) ->
  (forall s E pick ev y, memory_ok (Running c K s) ->
    perform E enter open pick c K s = (ev,y) -> excludes i a n y) ->
  safe K c.
Proof.
  intros * Ordinary Given Next s G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try Ordinary (Given s))
    as (m & E & pick & ev & y & Le & Step & Pending).
  destruct Try as (_ & _ & _ & _ & _ & Heap & _).
  exact (Next s E pick ev y Heap Step _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma protect_load : forall K p k, read_place i a p ->
  (forall v, results v -> safe K (k v)) -> safe K (Load p k).
Proof.
  intros K p k [Seen Plain] Next. apply protect_command.
  - intros q [-> Whole]. exact (Plain Whole).
  - intros. exact I.
  - intros * Heap Step. cbn [perform] in Step.
    destruct (fetch (memory s) p) as [v|] eqn:Read;
      [|injection Step as _ <-; apply no_stop].
    pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Read) as Value.
    destruct v; injection Step as _ <-; first [apply no_stop|exact (Next _ Value s)].
Qed.
Lemma protect_peek : forall K p k, read_place i a p ->
  (forall v, results v -> safe K (k v)) -> safe K (Peek p k).
Proof.
  intros K p k [Seen Plain] Next. apply protect_command.
  - intros q [-> Whole]. exact (Plain Whole).
  - intros. exact I.
  - intros * Heap Step. cbn [perform] in Step.
    destruct (fetch (memory s) p) as [v|] eqn:Read; injection Step as _ <-; [|apply no_stop].
    exact (Next v (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Read) s).
Qed.

Lemma protect_write : forall K b p w k, write_place i a p -> results w ->
  safe K k -> safe K (Write b p w k).
Proof.
  intros * [_ Other] Value Next. apply protect_command.
  - intros q ->. exact Other.
  - intros s M Put. exact Value.
  - intros * Heap Step. cbn [perform] in Step. destruct (assign _ _ _ _);
      injection Step as _ <-; [apply Next|apply no_stop].
Qed.

Local Ltac ordinary := apply protect_command; [intros p0 []|intro; exact I|intros * Heap Step; cbn [perform] in Step].

Lemma protect_part : forall K p st k,
  (forall g, safe K (k (extend g p st))) -> safe K (Part p st k).
Proof.
  intros * Next. ordinary. destruct (lookup _ _) as [c|]; [destruct (current p c)|];
    injection Step as _ <-; [apply Next|apply no_stop|apply no_stop].
Qed.
Lemma protect_anchor : forall K p k,
  (forall g, safe K (k (Place (root p) (Some g) (NativeCxxValue.path p)))) -> safe K (Anchor p k).
Proof.
  intros * Next. ordinary. destruct (lookup _ _) as [c|]; [destruct (current p c)|];
    injection Step as _ <-; [apply Next|apply no_stop|apply no_stop].
Qed.

Lemma protect_acquire : forall K ds k, catches i a n K -> safe K k -> safe K (Acquire ds k).
Proof.
  intros * Catch Next. ordinary. destruct (serve _ _ _ _); injection Step as _ <-;
    [apply Catch|apply Next].
Qed.
Lemma protect_issue : forall K k, (forall v, safe K (k v)) -> safe K (Issue k).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma protect_choose : forall K k, (forall v, safe K (k v)) -> safe K (Choose k).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma protect_arrange : forall K k, (forall v, safe K (k v)) -> safe K (Arrange k).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma protect_inspect : forall K k ask, (forall M, safe K (k M)) -> safe K (NativeUnrMachine.Inspect k ask).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma protect_remember : forall K k, (forall M, safe K (k M)) -> safe K (Remember k).
Proof. intros. apply protect_inspect. assumption. Qed.
Lemma protect_unchanged : forall K M k, safe K k -> safe K (Unchanged M k).
Proof.
  intros * Next. ordinary. match type of Step with (if ?b then _ else _) = _ => destruct b end; injection Step as _ <-; [apply Next|apply no_stop].
Qed.
Lemma protect_fault : forall K op, safe K (Stuck op).
Proof. intros. ordinary. injection Step as _ <-. apply no_stop. Qed.

Lemma protect_recorded : forall K v k, results v ->
  (forall b, ~ builds b v (k (at_cell b))) ->
  (forall b, write_place i a (at_cell b) -> recorded b v -> safe (Automatic b :: K) (k (at_cell b))) ->
  safe K (Begin v k).
Proof.
  intros * Value Plain Next s G sigma Try. pose proof Try as (_ & _ & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run (Plain _)) as Right.
  exact (Next _ Right (record_begin _ _ _ _ _ _ _ _ _ Try) _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma protect_ordinary : forall K v k, results v ->
  (forall b, ~ builds b v (k (at_cell b))) ->
  (forall b, write_place i a (at_cell b) -> safe (Automatic b :: K) (k (at_cell b))) ->
  safe K (Begin v k).
Proof. intros * V Scope Body. apply protect_recorded; [exact V|exact Scope|intros; now apply Body]. Qed.

(* A declared buffer may use its own cell. It must still be a fresh
   address. A consumer of the handle has no general right to read it. *)
Lemma protect_begin : forall K v k, results v ->
  (forall b, next (store_at i) <= b -> safe (Automatic b :: K) (k (at_cell b))) ->
  safe K (Begin v k).
Proof.
  intros * Value Next s G sigma Try. pose proof Try as (Check & Ow & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[Clock _]]]].
  - exact (checking_safe _ _ _ Check Ow Run Bad).
  - exact (Next (next s) Clock _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.
End Commands.
