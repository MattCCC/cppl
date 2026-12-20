From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile NativeKernelAllocationCoverage
  NativeKernelAllocationRetirement NativeKernelAllocationImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Definition keeps ids e :=
  match e with GrantBlock _ _ => True | DropBlock id _ => ~ In id ids end.

Lemma selected_included : forall ids xs selected extra,
  gather_grants ids xs = Some (selected,extra) -> incl selected xs.
Proof.
  intros * Get x Member. destruct (gather_partition _ _ _ _ Get) as [_ Parts].
  eapply Permutation_in; [exact (Permutation_sym Parts)|].
  apply in_or_app. now left.
Qed.

Lemma gather_included : forall selected xs : grants,
  NoDup (map fst xs) -> NoDup (map fst selected) -> incl selected xs ->
  exists extra, gather_grants (map fst selected) xs = Some (selected,extra).
Proof.
  induction selected as [|[id b] ys IH]; intros xs Keys Dist Inside.
  - exists xs. reflexivity.
  - destruct (take_member id b xs Keys (Inside _ (or_introl eq_refl))) as [rest Take].
    pose proof (take_perm _ _ _ _ Take) as Parts.
    cbn [map fst] in Dist. inversion Dist as [|? ? Fresh Nd]; subst.
    assert (Remaining : incl ys rest).
    { intros [k c] Member.
      destruct (Permutation_in _ Parts (Inside _ (or_intror Member))) as [Same|Later].
      - injection Same as -> ->. exfalso. apply Fresh. exact (in_map fst _ _ Member).
      - exact Later. }
    destruct (IH _ (proj2 (take_unique _ _ _ _ Keys Take)) Nd Remaining) as [extra Get].
    exists extra. cbn [map fst gather_grants]. now rewrite Take,Get.
Qed.

Theorem kept_live : forall events h t selected,
  arena_ok h -> replay_events h events = Some t ->
  incl selected (active h) -> Forall (keeps (map fst selected)) events ->
  incl selected (active t).
Proof.
  induction events as [|a tail IH]; intros h t selected Good Trace Inside Keep.
  - now injection Trace as <-.
  - inversion Keep as [|? ? K Rest]; subst. cbn [replay_events] in Trace.
    destruct (arena_step h a) as [mid|] eqn:Step; [|discriminate].
    refine (IH _ _ _ (step_preserves _ _ _ Good Step) Trace _ Rest).
    intros [id b] Member. rewrite (membership_step _ _ _ _ _ Good Step).
    destruct a; cbn [lifetime_step].
    + right. now apply Inside.
    + split; [intros ->; apply K; exact (in_map fst _ _ Member)|now apply Inside].
Qed.

Theorem still_live_not_dropped : forall events h t selected,
  arena_ok h -> replay_events h events = Some t ->
  incl selected (active t) -> Forall (keeps (map fst selected)) events.
Proof.
  induction events as [|a tail IH]; intros h t selected Good Trace Inside; [constructor|].
  cbn [replay_events] in Trace. destruct (arena_step h a) as [mid|] eqn:Step; [|discriminate].
  constructor; [|exact (IH _ _ _ (step_preserves _ _ _ Good Step) Trace Inside)].
  destruct a as [id b|id addr]; [exact I|].
  destruct (retired_forever tail _ _ _ (dropping_retires _ _ _ _ Good Step) Trace) as [_ Gone].
  intro Member. apply Gone. apply in_map_iff in Member as [p [<- M]]. now apply in_map,Inside.
Qed.

Theorem reservations_kept : forall events h t ids selected extra,
  arena_ok h -> replay_events h events = Some t ->
  gather_grants ids (active h) = Some (selected,extra) ->
  (Forall (keeps ids) events <->
    exists more, gather_grants ids (active t) = Some (selected,more)).
Proof.
  intros * Good Trace Found.
  destruct (gather_partition _ _ _ _ Found) as [<- Parts].
  split.
  - intro Keep. apply gather_included.
    + exact (proj1 (proj2 (replay_preserves _ _ _ Good Trace))).
    + pose proof (gathered_keys _ _ _ _ (proj1 (proj2 Good)) Found) as Keys.
      clear - Keys. induction (map fst selected) as [|id tail IH]; [constructor|].
      inversion Keys as [|? ? Fresh Nd]. constructor.
      * intro Hit. apply Fresh. apply in_or_app. now left.
      * now apply IH.
    + exact (kept_live _ _ _ _ Good Trace (selected_included _ _ _ _ Found) Keep).
  - intros [more Last].
    exact (still_live_not_dropped _ _ _ _ Good Trace (selected_included _ _ _ _ Last)).
Qed.
