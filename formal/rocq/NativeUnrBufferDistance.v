(* Reason backwards from a single client access. The index is the number
   of edges left in that finite prefix. It is universally quantified,
   including through recursive calls. Each edge is the original stepping
   relation, with its particular reply and residual stream of picks. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferPermissions NativeUnrBufferCounts NativeUnrBufferStructural NativeUnrBufferWholeStore NativeUnrBufferAccessTransfer.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

(* In the first-access case use the same path rules, retaining the
   receiver checks on this path and fixing its terminal world. *)
Inductive route :=
| AnyRoute
| Via (path : (O.ghost * drawing) -> (O.ghost * drawing) -> Prop).
Existing Class route.
#[global] Instance unrestricted_route : route | 100 := AnyRoute.
Inductive prefix_kind := AnyPrefix | FirstOn (r : route) (last : O.ghost * drawing).
Definition FirstPrefix {track : route} := FirstOn track.
Existing Class prefix_kind.
#[global] Instance unrestricted_prefix : prefix_kind | 100 := AnyPrefix.
Section Prefix.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a : nat.

Definition client_at (u : O.ghost * drawing) :=
  exists G sigma c K s p, u = (G,(sigma,Running c K s)) /\
    client_target i G sigma c K s p /\ root p = a.

(* To replay a prior candidate append, permit its granted receiver as an
   earlier endpoint. Keep a real client violation beyond it at the same
   address. This is an analysis of a prefix of that very violation. *)
Definition access_at (u : O.ghost * drawing) :=
  exists G sigma c K s p, u = (G,(sigma,Running c K s)) /\
    (client_target i G sigma c K s p \/
       (bad_receiver payload i a u /\ exists v, follows i u v /\ client_at v)) /\
    root p = a.

Lemma access_client : forall u, access_at u -> exists v, follows i u v /\ client_at v.
Proof.
  intros u (G & sigma & c & K & s & p & Eq & [Hit|[_ Tail]] & Root); [|exact Tail].
  exists u. split; [apply rt_refl|].
  exists G,sigma,c,K,s,p. exact (conj Eq (conj Hit Root)).
Qed.

Definition before_access (u : O.ghost * drawing) P : Prop :=
  match focus with
  | AnyPrefix => P
  | FirstOn _ _ => checked_client i (fst u) (snd u) /\ P
  end.

Definition at_access (u : O.ghost * drawing) :=
  match focus with
  | AnyPrefix => access_at u
  | FirstOn _ z => u = z /\ access_at u /\
    match snd (snd u) with
    | Running (Write b p w _) _ s => written_element i u (memory s) p b w
    | _ => True
    end
  end.

Definition selected_edge (u v : O.ghost * drawing) (P : Prop) :=
  match focus with
  | FirstOn (Via path) _ => path u v /\ P
  | _ => P
  end.

Fixpoint distance (n : nat) (u : O.ghost * drawing) : Prop :=
  match n with
  | O => at_access u
  | S m => before_access u (exists v, advances i u v /\ selected_edge u v (distance m v))
  end.

Lemma distance_end : forall u, distance 0 u -> access_at u.
Proof. intros u. unfold distance, at_access. destruct focus; [exact (fun H => H)|intros [_ [H _]]; exact H]. Qed.

Lemma distance_next : forall m u, distance (S m) u -> exists v, advances i u v /\ distance m v.
Proof.
  intros m u. cbn [distance]. unfold before_access, selected_edge.
  destruct focus as [|[|path] z]; [exact (fun H => H)|intros [_ H]; exact H|].
  intros [_ (v & Edge & _ & Tail)]. now exists v.
Qed.

Lemma distance_path : forall n u, distance n u -> exists z, follows i u z /\ distance 0 z.
Proof.
  induction n as [|n IH]; intros u Reach.
  - exists u. split; [apply rt_refl|exact Reach].
  - destruct (distance_next n u Reach) as (v & Edge & Tail). destruct (IH v Tail) as (z & Rest & End).
    exists z. split; [eapply rt_trans; [apply rt_step; exact Edge|exact Rest]|exact End].
Qed.

Lemma distance_suffix : forall n u, distance n u -> exists z, follows i u z /\ client_at z.
Proof.
  intros * Reach. destruct (distance_path _ _ Reach) as (z & Walk & End).
  destruct (access_client _ (distance_end _ End)) as (v & Tail & Client).
  exists v. split; [eapply rt_trans; [exact Walk|exact Tail]|exact Client].
Qed.

Definition pending n G sigma x :=
  checking i /\ owed i /\ NativeUnrKernelMembers.fit (environment i) /\
  next (store_at i) <= a /\ led i G (sigma,x) /\ permits i (permitted_node i a) x /\
  exists m, m <= n /\ distance m (G,(sigma,x)).

Definition excludes n x := forall G sigma, ~ pending n G sigma x.
Definition protects n K c := forall s, excludes n (Running c K s).
Definition catches n K := forall e s, excludes n (Unwound e K s).

Lemma fewer : forall m n G sigma x, m <= n -> pending m G sigma x -> pending n G sigma x.
Proof.
  intros * Le (C & Owed & F & Bound & Run & Heap & j & J & D).
  exact (conj C (conj Owed (conj F (conj Bound (conj Run (conj Heap
    (ex_intro _ j (conj (Nat.le_trans _ _ _ J Le) D)))))))).
Qed.
Lemma protect_fewer : forall m n K c, m <= n -> protects n K c -> protects m K c.
Proof. intros * Le Ex s G sigma Try. exact (Ex s G sigma (fewer _ _ _ _ _ Le Try)). Qed.
Lemma catch_fewer : forall m n K, m <= n -> catches n K -> catches m K.
Proof. intros * Le Ex e s G sigma Try. exact (Ex e s G sigma (fewer _ _ _ _ _ Le Try)). Qed.

Lemma pending_held : forall n G sigma x, pending n G sigma x ->
  exists z, follows i (G,(sigma,x)) z /\ In a (O.held (world_at z)).
Proof.
  intros * (_ & _ & _ & _ & _ & _ & m & _ & Tail).
  destruct (distance_suffix m _ Tail) as (z & Path & H & tau & c & K & s & p &
    -> & (_ & _ & _ & _ & [Held _] & Use & _) & <-).
  eexists. split; [exact Path|]. destruct c; try contradiction; exact Held.
Qed.

Lemma no_stop : forall n o, excludes n (Stopped o).
Proof.
  intros n o G sigma (_ & _ & _ & _ & _ & _ & [|m] & _ & Tail).
  - destruct (distance_end _ Tail) as (H & tau & c & K & s & p & Eq & _). discriminate.
  - destruct (distance_next _ _ Tail) as (u & [_ (b & ev & Edge)] & _). discriminate.
Qed.

Lemma current_access : forall G sigma c K s,
  access_at (G,(sigma,Running c K s)) ->
  (ready_command payload (memory s) c -> O.grant G <> Some a) /\
  exists p, reads_writes c p /\ root p = a.
Proof.
  intros * (H & tau & cmd & J & t & p & Eq & [Hit|[Bad _]] & Root).
  - destruct Hit as (_ & Acc & _ & _ & [Held _] & Read & _).
    injection Eq as <- <- <- <- <-. split.
    + intros _. rewrite <- Root. exact (no_grant _ _ _ Acc (proj2 (listed_in _ _) Held)).
    + now exists p.
  - destruct Bad as (B & mu & q & h & L & r & v & Seen & _ & _ & [Whole _] & Addr & _ & Read & No).
    injection Seen as <- <- -> <- <-. split.
    + intros Ready _. exact (No (Ready _ Read)).
    + exists q. exact (conj (conj eq_refl Whole) Addr).
Qed.

(* Record the source of a fresh address in the selected execution.
   A terminal access is always a read or a write, never a Begin. *)
Definition recorded b v : Prop :=
  match focus with
  | FirstOn (Via path) _ =>
      exists k K s G sigma y, path (G,(sigma,Running (Begin v k) K s)) y /\ next s = b
  | _ => True
  end.

Lemma record_begin : forall n G sigma v k K s,
  pending n G sigma (Running (Begin v k) K s) -> recorded (next s) v.
Proof.
  intros * (_ & _ & _ & _ & _ & _ & [|m] & _ & Tail).
  - destruct (proj2 (current_access _ _ _ _ _ (distance_end _ Tail))) as (p & Use & _).
    contradiction.
  - cbn [distance] in Tail. unfold before_access, selected_edge in Tail.
    unfold recorded. destruct focus as [|[|path] z]; try exact I.
    destruct Tail as [_ (y & _ & Here & _)].
    exists k,K,s,G,sigma,y. now split.
Qed.

Lemma continue_prefix : forall n G sigma x,
  pending n G sigma x -> ~ access_at (G,(sigma,x)) ->
  provides (permitted_node i a) x ->
  exists m E pick ev y, m < n /\ NativeUnrMachine.step E enter open pick x = Some (ev,y) /\
    pending m (ghosted G x) (rest_of x sigma) y.
Proof.
  intros * (Check & Ow & Fit & Bound & Run & Heap & [|m] & Size & Tail) Outside Add.
  { exact (False_rect _ (Outside (distance_end _ Tail))). }
  destruct (distance_next _ _ Tail) as ([H d] & [Eq (resp & ev & Edge)] & Rest).
  cbn [fst snd] in Eq,Edge. subst H. pose proof (LedNext i _ _ _ _ _ Run Edge) as Next.
  unfold stepping, pace in Edge. cbn [fst snd] in Edge.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[event y]|] eqn:One; [|discriminate].
  injection Edge as <- <-.
  pose proof (preserve_permissions i _ _ _ _ _ _ _ _ Check Ow Run Heap Add One) as New.
  eexists m,_,_,event,y. split; [exact Size|]. split; [exact One|].
  exact (conj Check (conj Ow (conj Fit (conj Bound (conj Next (conj New
    (ex_intro _ m (conj (le_n _) Rest)))))))).
Qed.

Lemma continue_command : forall n G sigma c K s,
  pending n G sigma (Running c K s) ->
  (forall p, reads_writes c p -> root p <> a) ->
  provides (permitted_node i a) (Running c K s) ->
  exists m E pick ev y, m < n /\ perform E enter open pick c K s = (ev,y) /\
    pending m (ghosted G (Running c K s)) (rest_of (Running c K s) sigma) y.
Proof.
  intros * Try Clear Add.
  assert (Away : ~ access_at (G,(sigma,Running c K s))).
  { intro Hit. destruct (proj2 (current_access _ _ _ _ _ Hit)) as (p & Use & Root).
    exact (Clear _ Use Root). }
  destruct (continue_prefix _ _ _ _ Try Away Add) as (m & E & pick & ev & y & Le & Step & Next).
  exists m,E,pick,ev,y. split; [exact Le|]. split; [now injection Step|exact Next].
Qed.

Lemma ordinary_begin : forall n G sigma v k K s,
  pending n G sigma (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)) ->
  forall H, G = ghosted H (Running (Begin v k) K s) ->
  led i H (sigma,Running (Begin v k) K s) ->
  (builds (next s) v (k (at_cell (next s))) -> False) -> write_place i a (at_cell (next s)).
Proof.
  intros * Try H -> Run Ordinary. pose proof Try as [Check [Ow _]].
  split.
  - left. destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[Clock _]]]].
    + exact (False_rect _ (checking_safe _ _ _ Check Ow Run Bad)).
    + exact Clock.
  - change (next s <> a). intro Equal.
    destruct (pending_held _ _ _ _ Try) as (z & Path & Held).
    rewrite <- Equal in Held. apply Ordinary. refine (held_allocation i z _ v k Check Ow _ Held).
    exists H,sigma,K,s. exact (conj Run (conj eq_refl Path)).
Qed.
End Prefix.

Lemma distance_start : forall i a G d, led i G d -> forall n, distance i a n (G,d) ->
  exists sigma m, distance i a m (O.Ghost (next (store_at i)) [] [(None,O.Shared)],begun i sigma).
Proof.
  intros * Run. induction Run as [sigma|G d b e d' Run IH Step]; intros n Tail.
  - now exists sigma,n.
  - apply (IH (S n)). exists (ghosted G (snd d),d'). split; [|exact Tail].
    split; [reflexivity|now exists b,e].
Qed.

(* No change of the domain. Every offending prefix has a finite index
   by the very derivation of led, independently of call and loop depth. *)
Theorem stays_prefix {refs : reference_policy} : stays <-> forall i a n, excludes i a n (launched i (symbol i)).
Proof.
  rewrite stays_access, client_targets. split.
  - intros Safe i a n G sigma (Check & Ow & Fit & _ & _ & _ & m & _ & Tail).
    destruct (distance_suffix i a _ _ Tail) as (z & _ & H & tau & c & K & s & p & _ & Hit & _).
    exact (Safe _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Start i G sigma c K s p Check Ow Fit Hit.
    pose proof Hit as [Run [_ [_ [_ [[_ [_ [Bound _]]] _]]]]].
    assert (At : distance i (root p) 0 (G,(sigma,Running c K s))).
    { exists G,sigma,c,K,s,p. exact (conj eq_refl (conj (or_introl Hit) eq_refl)). }
    destruct (distance_start i (root p) _ _ Run 0 At) as (tau & m & Path).
    eapply (Start i (root p) m _ tau).
    refine (conj Check (conj Ow (conj Fit (conj Bound (conj (LedFirst i tau) (conj _ _)))))).
    + eapply initial_permissions; [exact Check|exact Ow|reflexivity].
    + exists m. exact (conj (le_n _) Path).
Qed.

(* Lift a suffix through the checked part of the original derivation.
   The endpoint, including its choices and store, stays fixed. *)
Definition lift_prefix i G d := forall a z m,
  @distance (FirstPrefix z) i a m (G,d) ->
  exists sigma n, @distance (FirstPrefix z) i a n
    (O.Ghost (next (store_at i)) [] [(None,O.Shared)],begun i sigma).

Lemma first_endpoint : forall i addr G d, checking i -> owed i -> access_at i addr (G,d) ->
  exists a z tau n, next (store_at i) <= a /\
    @distance (FirstPrefix z) i a n
      (O.Ghost (next (store_at i)) [] [(None,O.Shared)],begun i tau) /\
    access_at i a z /\ clock_of (snd (snd z)) <= clock_of (snd d).
Proof.
  intros * Check Ow Hit.
  assert (Run : led i G d).
  { destruct Hit as (H & mu & c & K & s & p & Eq & [Target|[Bad _]] & _).
    - injection Eq as <- ->. exact (proj1 Target).
    - destruct Bad as (B & tau & q & h & L & t & v & Seen & Before & _).
      injection Seen as <- ->. exact Before. }
  assert (Start : forall mu, lift_prefix i
    (O.Ghost (next (store_at i)) [] [(None,O.Shared)]) (begun i mu)).
  { intros mu a z m Tail. now exists mu,m. }
  assert (Step : forall H d F u, lift_prefix i H d -> checked_client i H d ->
    client_clear H (snd d) -> advances i (H,d) (F,u) -> lift_prefix i F u).
  { intros H e F u Back Ready _ Edge a z m Tail.
    apply (Back a z (S m)). split; [exact Ready|]. now exists (F,u). }
  destruct (receiver_before i _ Start Step _ _ Check Ow Run)
    as [(H & mu & cmd & J & t & q & Back & _ & Target & Walk & Detail)|(_ & Clear & Back)].
  - set (z := (H,(mu,Running cmd J t))).
    assert (End : @distance (FirstPrefix z) i (root q) 0 z).
    { split; [reflexivity|]. split; [|exact Detail].
      exists H,mu,cmd,J,t,q. exact (conj eq_refl (conj (or_introl Target) eq_refl)). }
    destruct (Back _ _ _ End) as (tau & m & Tail).
    pose proof (O.later_bound _ _ (proj2 (suffix_later _ _ _ Check Ow Walk (proj1 Target)))) as Clock.
    destruct Target as (_ & _ & _ & _ & [_ [_ [Bound _]]] & _).
    exists (root q),z,tau,m. exact (conj Bound (conj Tail (conj (proj1 (proj2 End)) Clock))).
  - pose proof Hit as (H & mu & c & K & s & p & Eq & [Target|[Bad _]] & _).
    + injection Eq as <- ->. destruct Target as (_ & A & _ & _ & [Held _] & RW & _).
      exact (False_rect _ (silent_outside _ _ _ _ _ Clear A RW (proj2 (listed_in _ _) Held))).
    + destruct Bad as (B & tau & q & h & L & t & v & Seen & _ & _ & _ & _ & Bound & _).
      injection Seen as <- ->.
      assert (End : @distance (FirstPrefix (G,(tau,Running (Load q h) L t))) i addr 0
        (G,(tau,Running (Load q h) L t))) by exact (conj eq_refl (conj Hit I)).
      destruct (Back _ _ _ End) as (sigma & m & Tail).
      exists addr,(G,(tau,Running (Load q h) L t)),sigma,m. exact (conj Bound (conj Tail (conj Hit (le_n _)))).
Qed.

Lemma first_distance : forall i G sigma c K s p, checking i -> owed i ->
  client_target i G sigma c K s p ->
  exists a z tau n, next (store_at i) <= a /\
    @distance (FirstPrefix z) i a n
      (O.Ghost (next (store_at i)) [] [(None,O.Shared)],begun i tau).
Proof.
  intros * Check Ow Hit.
  assert (End : access_at i (root p) (G,(sigma,Running c K s))).
  { exists G,sigma,c,K,s,p. exact (conj eq_refl (conj (or_introl Hit) eq_refl)). }
  destruct (first_endpoint _ _ _ _ Check Ow End) as (a & z & tau & n & Bound & Path & _).
  exists a,z,tau,n. exact (conj Bound Path).
Qed.

Theorem stays_first_prefix {refs : reference_policy} : stays <-> forall i a n z,
  @excludes refs (FirstPrefix z) i a n (launched i (symbol i)).
Proof.
  rewrite stays_access, client_targets. split.
  - intros Safe i a n z G sigma (Check & Ow & Fit & _ & _ & _ & m & _ & Tail).
    destruct (distance_suffix i a _ _ Tail) as (u & _ & H & tau & c & K & s & p & _ & Hit & _).
    exact (Safe _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Exclude * Check Ow Fit Hit.
    destruct (first_distance _ _ _ _ _ _ _ Check Ow Hit) as (a & z & tau & m & Bound & Path).
    eapply (Exclude i a m z _ tau).
    refine (conj Check (conj Ow (conj Fit (conj Bound (conj (LedFirst i tau) (conj _ _)))))).
    + eapply initial_permissions; [exact Check|exact Ow|reflexivity].
    + exists m. exact (conj (le_n _) Path).
Qed.

Lemma pending_later {refs : reference_policy} {track : route} :
  forall z i a n G sigma x, @pending refs (FirstPrefix z) i a n G sigma x ->
  O.later (world_at (G,(sigma,x))) (world_at z).
Proof.
  intros * (Check & Ow & _ & _ & Run & _ & m & _ & Tail).
  destruct (distance_path i a _ _ Tail) as (u & Walk & Eq & _). subst u.
  exact (proj2 (suffix_later _ _ _ Check Ow Walk Run)).
Qed.

Lemma checked_before {refs : reference_policy} {track : route} :
  forall z i a n G sigma x, @pending refs (FirstPrefix z) i a n G sigma x ->
  ~ access_at i a (G,(sigma,x)) -> checked_client i G (sigma,x).
Proof.
  intros * (_ & _ & _ & _ & _ & _ & [|m] & _ & Tail) Outside.
  - exact (False_rect _ (Outside (distance_end _ _ _ Tail))).
  - exact (proj1 Tail).
Qed.
