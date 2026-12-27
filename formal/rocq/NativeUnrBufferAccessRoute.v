(* Keep the actual sequence of edges while using the public call rule.
   A local birth and a later operand read can consequently be compared
   by the same linear order as the reserve and selector arguments. *)
From Stdlib Require Import List Arith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferCounts
  NativeUnrBufferStructural NativeUnrBufferWholeStore NativeUnrBufferAccessLaunch.
From CppL Require NativeUnrBufferOperandOrigin.
Module Trace := NativeUnrBufferOperandOrigin.

Lemma record_suffix : forall i a z n u path,
  led i (fst u) (snd u) -> Trace.linear i u path ->
  @distance (FirstPrefix z) i a n u ->
  exists full, Trace.linear i z full /\
    (forall x y, path x y -> full x y) /\
    @distance (FirstOn (Via full) z) i a n u.
Proof.
  intros i a z n. induction n as [|n IH]; intros [G d] path Run Prefix Here.
  - pose proof (proj1 Here) as Eq. subst z.
    exists path. exact (conj Prefix (conj (fun _ _ H => H) Here)).
  - destruct Here as [Clear ([H e] & Step & Rest)].
    pose proof (Trace.extend_path _ _ _ _ Prefix Run Step) as Longer.
    assert (Next : led i H e).
    { destruct Step as [Eq (b & ev & Edge)]. cbn [fst snd] in Eq,Edge,Run.
      subst H. exact (LedNext i _ _ _ _ _ Run Edge). }
    destruct (IH (H,e) _ Next Longer Rest) as (full & Ordered & Include & Suffix).
    exists full. split; [exact Ordered|]. split.
    + intros x y P. apply Include. now left.
    + split; [exact Clear|]. exists (H,e). split; [exact Step|].
      split; [apply Include; now right|exact Suffix].
Qed.

Lemma pending_edge {refs : reference_policy} : forall path z i a n G sigma x,
  @pending refs (FirstOn (Via path) z) i a n G sigma x ->
  ~ access_at i a (G,(sigma,x)) -> exists y, path (G,(sigma,x)) y.
Proof.
  intros * (_ & _ & _ & _ & _ & _ & [|m] & _ & Tail) Outside.
  - exact (False_rect _ (Outside (distance_end _ _ _ Tail))).
  - destruct Tail as [_ (y & _ & Here & _)]. now exists y.
Qed.

Lemma pending_load {refs : reference_policy} : forall path z i a n b,
  write_place i a (at_cell b) -> forall G sigma k K s,
  @pending refs (FirstOn (Via path) z) i a n G sigma (Running (Load (at_cell b) k) K s) ->
  exists y, path (G,(sigma,Running (Load (at_cell b) k) K s)) y.
Proof.
  intros * [_ Away] * Here. eapply pending_edge; [exact Here|].
  intro Hit. destruct (proj2 (current_access _ _ _ _ _ _ _ Hit)) as (p & [Eq _] & Root).
  now subst p.
Qed.

Theorem stays_run {refs : reference_policy} : stays <-> forall z i a path,
  Trace.linear i z path -> forall n, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> next (store_at i) <= a ->
  public_body (track := Via path) z i a n.
Proof.
  split.
  - intros Safe * Ordered n Check Ow Fit Fresh c p e l Env C P E L K k Catch Next Tail s G sigma Try.
    destruct Try as (_ & _ & _ & _ & _ & _ & m & _ & Suffix).
    destruct (distance_suffix _ _ _ _ Suffix) as (u & _ & H & tau & cmd & J & t & q & _ & Hit & _).
    exact (proj1 client_targets (proj1 stays_access Safe) _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Body. apply (proj2 stays_first_prefix). intros i a n z G sigma Try.
    destruct Try as (Check & Ow & Fit & Fresh & Run & Heap & m & Le & Suffix).
    assert (Base : Trace.linear i (G,(sigma,launched i (symbol i))) (fun _ _ => False)).
    { split; intros; contradiction. }
    destruct (record_suffix i a z m (G,(sigma,launched i (symbol i))) _ Run Base Suffix)
      as (path & Ordered & _ & Exact).
    eapply (public_start (track := Via path) z i a (Body z i a path Ordered) n G sigma).
    refine (conj Check (conj Ow (conj Fit (conj Fresh (conj Run (conj Heap _)))))).
    exists m. exact (conj Le Exact).
Qed.
