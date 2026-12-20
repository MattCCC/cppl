From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Fixpoint replay_events h events :=
  match events with
  | [] => Some h
  | a::tail =>
      match arena_step h a with Some mid => replay_events mid tail | None => None end
  end.

Definition audit_events := replay_events initial_arena.

Lemma replay_append : forall events suffix h,
  replay_events h (events ++ suffix) =
  match replay_events h events with Some mid => replay_events mid suffix | None => None end.
Proof.
  induction events as [|a tail IH]; intros; [reflexivity|]. cbn [replay_events app].
  destruct (arena_step h a); auto.
Qed.

Lemma replay_split : forall prefix suffix h t,
  replay_events h (prefix ++ suffix) = Some t <->
  exists mid, replay_events h prefix = Some mid /\ replay_events mid suffix = Some t.
Proof.
  intros. rewrite replay_append. destruct (replay_events h prefix) as [mid|].
  - split; [intros; eauto|intros [m [H Step]]; now injection H as ->].
  - split; [discriminate|intros [m [H _]]; discriminate].
Qed.

Theorem replay_preserves : forall events h t,
  arena_ok h -> replay_events h events = Some t -> arena_ok t.
Proof.
  induction events as [|a tail IH]; intros * Good Log.
  - now injection Log as <-.
  - cbn [replay_events] in Log. destruct (arena_step h a) as [m|] eqn:Step; [|discriminate].
    exact (IH _ _ (step_preserves _ _ _ Good Step) Log).
Qed.

Corollary audited_arena : forall events t, audit_events events = Some t -> arena_ok t.
Proof. intros. eapply replay_preserves; [exact initial_ok|eassumption]. Qed.

Fixpoint grant_count events :=
  match events with
  | [] => 0
  | GrantBlock _ _ :: tail => S (grant_count tail)
  | DropBlock _ _ :: tail => grant_count tail
  end.

Lemma serial_exact : forall events h t, replay_events h events = Some t ->
  serial t = serial h + grant_count events.
Proof.
  induction events as [|a tail IH]; intros h t Step.
  - injection Step as <-. cbn. lia.
  - cbn [replay_events] in Step. destruct (arena_step h a) as [m|] eqn:Event; [|discriminate].
    rewrite (IH _ _ Step). destruct a.
    + apply permit_block in Event as [-> [_ ->]]. cbn. lia.
    + apply drop_block in Event as [? [? [_ [_ ->]]]]. reflexivity.
Qed.

Definition lifetime_step id b a (present : Prop) :=
  match a with
  | GrantBlock k c => (k = id /\ c = b) \/ present
  | DropBlock k _ => id <> k /\ present
  end.

Lemma membership_step : forall h a t id b, arena_ok h -> arena_step h a = Some t ->
  (In (id,b) (active t) <-> lifetime_step id b a (In (id,b) (active h))).
Proof.
  intros * [_ [Unique _]] Done. destruct a as [key c|key addr].
  - apply permit_block in Done as [_ [_ ->]]. cbn [active In lifetime_step]. intuition congruence.
  - apply drop_block in Done as [c [rest [Take [_ ->]]]]. cbn [active lifetime_step].
    pose proof (take_perm _ _ _ _ Take) as Perm.
    split.
    + intro Live. split.
      * intros ->. apply (proj1 (take_unique _ _ _ _ Unique Take)). exact (in_map fst _ _ Live).
      * eapply Permutation_in; [exact (Permutation_sym Perm)|now right].
    + intros [Other Live]. destruct (Permutation_in _ Perm Live) as [Eq|Found]; [congruence|assumption].
Qed.

Definition survives id b events := fold_left (fun present a => lifetime_step id b a present) events False.

Theorem membership_history : forall events h t id b (present : Prop),
  arena_ok h -> replay_events h events = Some t -> (In (id,b) (active h) <-> present) ->
  (In (id,b) (active t) <-> fold_left (fun p a => lifetime_step id b a p) events present).
Proof.
  induction events as [|a tail IH]; intros h t id b present Good Log Entry.
  - injection Log as <-. exact Entry.
  - cbn [replay_events] in Log. destruct (arena_step h a) as [mid|] eqn:Step; [|discriminate].
    eapply IH; [exact (step_preserves _ _ _ Good Step)|exact Log|].
    rewrite (membership_step _ _ _ _ _ Good Step). destruct a; cbn [lifetime_step]; tauto.
Qed.

Theorem surviving_grants : forall events h, audit_events events = Some h ->
  forall id b, In (id,b) (active h) <-> survives id b events.
Proof.
  intros * Log id b. exact (membership_history events _ _ id b False initial_ok Log (iff_refl False)).
Qed.
