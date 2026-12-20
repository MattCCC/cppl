From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Count even short-lived allocations that disappear before the result
   is delivered. A local allocation accounts for one or two events. *)
Lemma replay_conservation : forall events h t,
  replay_events h events = Some t ->
  length (active t) + length events = length (active h) + 2 * grant_count events.
Proof.
  induction events as [|a tail IH]; intros h t Run.
  - injection Run as <-. cbn. lia.
  - cbn [replay_events] in Run. destruct (arena_step h a) as [m|] eqn:One; [|discriminate].
    specialize (IH _ _ Run). destruct a.
    + apply permit_block in One as [_ [_ ->]]. cbn [active length grant_count] in *. lia.
    + apply drop_block in One as [b [rest [Take [_ ->]]]].
      pose proof (Permutation_length (take_perm _ _ _ _ Take)) as Len.
      cbn [active length grant_count] in *. lia.
Qed.

Theorem local_conservation : forall events h t local,
  replay_events h events = Some t -> owns_prefix t (active h) local ->
  length local + length events = 2 * grant_count events.
Proof.
  intros * Run Own. pose proof (replay_conservation _ _ _ Run).
  pose proof (Permutation_length (owns_inventory _ _ _ Own)) as Size.
  rewrite length_app in Size. lia.
Qed.

Theorem return_count : forall events h t,
  replay_events h events = Some t -> active t = active h ->
  length events = 2 * (serial t - serial h).
Proof.
  intros * Run Same. pose proof (replay_conservation _ _ _ Run) as Equal.
  rewrite Same in Equal. pose proof (serial_exact _ _ _ Run). lia.
Qed.

Lemma grant_budget : forall trace, grant_count trace <= length trace.
Proof.
  induction trace as [|[|] tail IH]; cbn [grant_count length]; lia.
Qed.

Theorem prefix_cost : forall events h t local,
  arena_ok h -> replay_events h events = Some t -> owns_prefix t (active h) local ->
  forall prefix suffix, events = prefix ++ suffix ->
    exists mid held, replay_events h prefix = Some mid /\
      owns_prefix mid (active h) held /\
      length held + length prefix = 2 * (serial mid - serial h) /\
      serial h <= serial mid <= serial t /\
      length held <= serial mid - serial h.
Proof.
  intros * Valid Run Own prefix suffix ->.
  pose proof (still_live_not_dropped _ _ _ _ Valid Run (prefix_member _ _ _ Own)) as Keeps.
  apply Forall_app in Keeps as [K _].
  apply replay_split in Run as [mid [Start End]].
  destruct (proj1 (prefix_trace _ _ _ _ _ (owns_empty _ Valid) Start) K) as [held Held].
  exists mid,held. split;[exact Start|]. split;[exact Held|].
  pose proof (serial_exact _ _ _ Start). pose proof (serial_exact _ _ _ End).
  pose proof (local_conservation _ _ _ _ Start Held). pose proof (grant_budget prefix). lia.
Qed.
