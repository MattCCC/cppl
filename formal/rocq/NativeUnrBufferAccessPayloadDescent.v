(* Rule out a prior hazardous transfer by induction on the clock at
   the chosen endpoint. A different ordering can account for the row,
   so the induction covers every prefix for this invocation. *)
From Stdlib Require Import List Arith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferPermissions NativeUnrBufferCounts NativeUnrBufferDistance
  NativeUnrBufferAccessTransfer NativeUnrBufferAccessSubscript NativeUnrBufferAccessPayloadOffer
  NativeUnrBufferAccessLaunch NativeUnrBufferAccessRoute NativeUnrBufferAccessPayloadLaunch.
From CppL Require NativeUnrBufferOperandOrigin.
Module Trace := NativeUnrBufferOperandOrigin.
Import ListNotations.
Local Open Scope nat_scope.

Theorem prior_descent {refs : reference_policy} :
  (forall z i a path, ~ prior_row_map z i a -> Trace.linear i z path ->
    forall n, @excludes refs (FirstOn (Via path) z) i a n (launched i (symbol i))) -> stays.
Proof.
  intros Main. apply (proj2 stays_first_prefix). intros i a n z G sigma Try.
  destruct Try as (Check & Ow & Fit & _ & _ & _ & m & _ & Tail).
  assert (No : forall clock u addr, clock_of (snd (snd u)) <= clock ->
    ~ access_at i addr u).
  { induction clock as [clock IH] using lt_wf_ind.
    intros [H d] addr Bound Hit.
    destruct (first_endpoint _ _ _ _ Check Ow Hit)
      as (b & point & tau & steps & Fresh & Reach & Here & Time).
    assert (Before : ~ prior_row_map point i b).
    { intro Prior.
      destruct (prior_map_decreases _ _ _ Check Ow Prior) as (y & Bad & Walk & Less).
      apply (IH (clock_of (snd (snd y))) (Nat.lt_le_trans _ _ _ Less
        (Nat.le_trans _ _ _ Time Bound)) y b (le_n _)).
      destruct (access_client _ _ _ Here) as (dst & Later & Client).
      pose proof Bad as (B & mu & p & k & J & s & v & Eq & _ & _ & _ & Root & _).
      exists B,mu,(Load p k),J,s,p. split; [exact Eq|]. split; [right|exact Root].
      split; [exact Bad|]. exists dst. split; [eapply rt_trans; [exact Walk|exact Later]|exact Client]. }
    set (start := (O.Ghost (next (store_at i)) [] [(None,O.Shared)],begun i tau)).
    assert (Base : Trace.linear i start (fun _ _ => False)) by (split; intros; contradiction).
    destruct (record_suffix i b point steps start _ (LedFirst i tau) Base Reach)
      as (path & Ordered & _ & Route).
    eapply (Main point i b path Before Ordered
      steps _ tau).
    refine (conj Check (conj Ow (conj Fit (conj Fresh (conj (LedFirst i tau) (conj _ _)))))).
    - eapply initial_permissions; [exact Check|exact Ow|reflexivity].
    - exists steps. exact (conj (le_n _) Route). }
  destruct (distance_path _ _ _ _ Tail) as (u & _ & End).
  exact (No _ u a (le_n _) (distance_end _ _ _ End)).
Qed.

Theorem stays_input {refs : reference_policy} : stays <-> forall z i a path,
  ~ prior_row_map z i a -> Trace.linear i z path -> forall n, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> next (store_at i) <= a ->
  public_input (track := Via path) z i a n.
Proof.
  split.
  - intros Safe z i a path _ Whole n Check Ow Fit Fresh c p e l Env C P E L _.
    exact (proj1 stays_run Safe z i a path Whole n Check Ow Fit Fresh c p e l Env C P E L).
  - intros Main. apply prior_descent. intros z i a path Before Ordered.
    exact (input_start (track := Via path) z i a (Main z i a path Before Ordered)).
Qed.

Theorem stays_descent {refs : reference_policy} : stays <-> forall z i a path,
  ~ prior_row_map z i a -> Trace.linear i z path -> forall n, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> next (store_at i) <= a ->
  public_body (track := Via path) z i a n.
Proof.
  split.
  - intros Safe z i a path _. exact (proj1 stays_run Safe z i a path).
  - intros Main. apply prior_descent. intros z i a path Before Ordered.
    exact (public_start (track := Via path) z i a (Main z i a path Before Ordered)).
Qed.
