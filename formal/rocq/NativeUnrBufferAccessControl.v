(* Unwinding follows the actual saved handler, automatic, destructor,
   caller and loop frames. Each recursive call or turn uses a shorter
   suffix of the very same access prefix. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Section Frames.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation caught := (catches i a n).

Lemma unwind_into : forall K,
  (forall e s ev y, unwind e K s = (ev,y) -> excludes i a n y) -> caught K.
Proof.
  intros K Next e s G sigma Try.
  assert (Away : ~ access_at i a (G,(sigma,Unwound e K s))).
  { intros (H & tau & c & J & t & p & Eq & _). discriminate. }
  destruct (continue_prefix _ _ _ _ _ _ Try Away I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as Eq. exact (Next e s ev y Eq _ _
    (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma catch_nil : caught [].
Proof. apply unwind_into. intros * Step. injection Step as _ <-. apply no_stop. Qed.
Lemma catch_automatic : forall b K, caught K -> caught (Automatic b :: K).
Proof.
  intros b K Catch. apply unwind_into. intros * Step. cbn [unwind] in Step.
  destruct (release _ _); injection Step as _ <-; [apply Catch|apply no_stop].
Qed.
Lemma catch_handler : forall h K, caught K ->
  (forall e c, h e = Some c -> safe K c) -> caught (Handler h :: K).
Proof.
  intros h K Catch Body. apply unwind_into. intros * Step. cbn [unwind] in Step.
  destruct (h e) as [c|] eqn:Found; injection Step as _ <-; [exact (Body e c Found s)|apply Catch].
Qed.
Lemma catch_noexcept : forall K, caught (Noexcept :: K).
Proof. intro. apply unwind_into. intros * Step. injection Step as _ <-. apply no_stop. Qed.
Lemma catch_unwinding : forall e K, caught (Unwinding e :: K).
Proof. intros. apply unwind_into. intros * Step. injection Step as _ <-. apply no_stop. Qed.
Lemma catch_destructor : forall last K,
  (forall e, safe (Unwinding e :: K) last) -> caught (Destructor last :: K).
Proof. intros * Last. apply unwind_into. intros * Step. injection Step as _ <-. apply Last. Qed.
Lemma catch_turns : forall turn k K, caught K -> caught (Turns turn k :: K).
Proof. intros * Catch. apply unwind_into. intros * Step. injection Step as _ <-. apply Catch. Qed.
Lemma catch_caller : forall k K, caught K -> caught (Caller k :: K).
Proof. intros * Catch. apply unwind_into. intros * Step. injection Step as _ <-. apply Catch. Qed.

Local Ltac ordinary := apply protect_command; [intros p []|intro; exact I|intros * Heap Step; cbn [perform] in Step].

Lemma protect_raise : forall K e, caught K -> safe K (Raise e).
Proof. intros * Catch. ordinary. injection Step as _ <-. apply Catch. Qed.
Lemma protect_cleaned : forall K e, caught K -> safe (Unwinding e :: K) Cleaned.
Proof. intros * Catch. ordinary. injection Step as _ <-. apply Catch. Qed.
Lemma protect_enter : forall K f k, safe (f :: K) k -> safe K (Enter f k).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma protect_leave : forall K f k, safe K k -> safe (f :: K) (Leave k).
Proof.
  intros * Next. ordinary. destruct f; try (injection Step as _ <-; first [apply Next|apply no_stop]).
  destruct (release _ _); injection Step as _ <-; [apply Next|apply no_stop].
Qed.
Lemma protect_return : forall K k r, safe K (k r) -> safe (Caller k :: K) (Return r).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma return_out : forall r, safe [] (Return r).
Proof. intro. ordinary. injection Step as _ <-. apply no_stop. Qed.

(* Supply the precise grant at a marked call. All other calls can drop
   the information and use the same return and unwinding rules. *)
Lemma enter_call : forall K j args k,
  (forall m, m < n -> forall s G sigma,
    ~ pending i a m (ghosted G (Running (Invoke j args k) K s)) sigma
      (Running (enter j args) (Caller k :: K) s)) ->
  safe K (Invoke j args k).
Proof.
  intros * Body s G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. exact (Body m Le s G sigma Pending).
Qed.
Lemma protect_call : forall K j args k,
  (forall m, m < n -> protects i a m (Caller k :: K) (enter j args)) ->
  safe K (Invoke j args k).
Proof. intros * Body. apply enter_call. intros m Less s G sigma. apply Body. exact Less. Qed.
Lemma protect_apply : forall K f args k,
  (forall m, m < n -> protects i a m (Caller k :: K) (open f args)) ->
  safe K (Apply f args k).
Proof.
  intros * Body s G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. exact (Body m Le s _ _ Pending).
Qed.

Lemma finish_turn : forall K turn k r,
  safe K (k r) -> safe (Turns turn k :: K) (Turn (Some r)).
Proof. intros * Next. ordinary. injection Step as _ <-. apply Next. Qed.
Lemma restart_turn : forall K turn k,
  (forall m, m < n -> protects i a m (Turns turn k :: K) turn) ->
  safe (Turns turn k :: K) (Turn None).
Proof.
  intros * Repeat s G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. exact (Repeat m Le s _ _ Pending).
Qed.
End Frames.

Theorem protect_loop {refs : reference_policy} {focus : prefix_kind} : forall i a n K turn k,
  (forall m, m <= n -> protects i a m (Turns turn k :: K) (Turn None) ->
    protects i a m (Turns turn k :: K) turn) ->
  protects i a n K (Loop turn k).
Proof.
  intros * Body.
  assert (All : forall m, m <= n -> protects i a m (Turns turn k :: K) turn).
  { induction m as [m IH] using lt_wf_ind. intro Size. apply Body; [exact Size|].
    apply restart_turn. intros j Smaller. apply IH; [exact Smaller|].
    exact (Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ Smaller) Size). }
  apply protect_command; [intros p []|intro; exact I|].
  intros * Heap Step. injection Step as _ <-. exact (All n (le_n _) s).
Qed.
