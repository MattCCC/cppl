From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The protected suffix persists through arbitrary nested allocation
   and release sequences which do not drop a protected identifier. *)
Lemma prefix_member : forall h lower own,
  owns_prefix h lower own -> incl lower (active h).
Proof.
  intros * [_ (allocated & -> & _)] x Member. apply in_or_app. now right.
Qed.

Lemma prefix_drop : forall h lower own id addr t, owns_prefix h lower own ->
  ~ In id (map fst lower) -> arena_step h (DropBlock id addr) = Some t ->
  exists b rest, addr = base b /\ Permutation own ((id,b)::rest) /\ owns_prefix t lower rest.
Proof.
  intros * Frame Outside Step. pose proof (step_preserves _ _ _ (proj1 Frame) Step) as Valid.
  destruct Frame as [[Fresh [Unique Disjoint]] (prefix & View & Order)].
  apply drop_block in Step as (b & live & Take & At & ->).
  rewrite View in Take,Unique. pose proof (take_origin _ _ _ _ Take) as Member.
  rewrite map_app in Unique. apply in_app_iff in Member as [Inside|Protected].
  - destruct (take_member id b prefix (proj1 (proj1 (nodup_app_iff _ _) Unique)) Inside)
      as [rest Taken].
    rewrite (take_under _ _ _ _ Taken lower) in Take. injection Take as <-.
    exists b,rest. split;[now symmetry|]. split.
    + exact (Permutation_trans Order (take_perm _ _ _ _ Taken)).
    + split;[exact Valid|]. exists rest. now split.
  - exfalso. apply Outside. exact (in_map fst _ _ Protected).
Qed.

Lemma prefix_step : forall h lower own action t,
  owns_prefix h lower own -> keeps (map fst lower) action ->
  arena_step h action = Some t -> exists rest, owns_prefix t lower rest.
Proof.
  intros * Frame Keep Step. destruct action as [id b|id addr].
  - eexists. exact (owns_grant _ _ _ _ _ _ Frame Step).
  - destruct (prefix_drop _ _ _ _ _ _ Frame Keep Step) as (b & rest & _ & _ & New).
    now exists rest.
Qed.

Theorem prefix_trace : forall events h lower own t,
  owns_prefix h lower own -> replay_events h events = Some t ->
  (Forall (keeps (map fst lower)) events <-> exists rest, owns_prefix t lower rest).
Proof.
  induction events as [|a tail IH];intros h lower own t Frame Done.
  - injection Done as <-. split;[intros;now exists own|constructor].
  - split.
    + intros Keep. apply Forall_cons_iff in Keep as [Head More].
      cbn [replay_events] in Done. destruct (arena_step h a) as [mid|] eqn:Step;[|discriminate].
      destruct (prefix_step _ _ _ _ _ Frame Head Step) as [rest Later].
      exact (proj1 (IH _ _ _ _ Later Done) More).
    + intros [rest Later]. exact (still_live_not_dropped _ _ _ _ (proj1 Frame) Done
        (prefix_member _ _ _ Later)).
Qed.

Theorem prefix_at_cut : forall before after h lower own t,
  owns_prefix h lower own -> replay_events h (before ++ after) = Some t ->
  Forall (keeps (map fst lower)) (before ++ after) ->
  exists mid xs, replay_events h before = Some mid /\ replay_events mid after = Some t /\
    owns_prefix mid lower xs.
Proof.
  intros * Frame History Safe. apply replay_split in History as (mid & First & Last).
  apply Forall_app in Safe as [Kept _].
  destruct (proj1 (prefix_trace _ _ _ _ _ Frame First) Kept) as [xs View].
  exists mid,xs. exact (conj First (conj Last View)).
Qed.

Theorem prefix_unwind : forall events h lower own t,
  owns_prefix h lower own -> replay_events h events = Some t ->
  Forall (keeps (map fst lower)) events ->
  exists rest, owns_prefix t lower rest /\
    replay_events h (events ++ relinquish rest) = Some (Arena (serial t) lower) /\
    Forall (keeps (map fst lower)) (events ++ relinquish rest).
Proof.
  intros * Frame Done Keep.
  destruct (proj1 (prefix_trace _ _ _ _ _ Frame Done) Keep) as [rest Last].
  exists rest. split;[exact Last|]. split.
  - rewrite replay_append,Done. exact (release_all _ _ _ Last _ (Permutation_refl _)).
  - apply Forall_app. exact (conj Keep (unwind_keeps_lower _ _ _ Last)).
Qed.
