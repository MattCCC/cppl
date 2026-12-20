From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile
  NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelNodeReservations.
Import ListNotations.
Local Open Scope list_scope.

(* Retain the successful prefix even when the complete placement failed. *)
Fixpoint attempted_nodes E blocks (count : nat) :=
  match count with
  | O => []
  | S k => match first_gap E blocks with
           | Some p => p :: attempted_nodes E (node_at E p :: blocks) k
           | None => []
           end
  end.

Lemma attempt_bound : forall E n bs, length (attempted_nodes E bs n) <= n.
Proof.
  intros E n. induction n as [|n IH]; intro bs; [reflexivity|].
  cbn [attempted_nodes]. destruct (first_gap E bs); cbn [length]; [apply le_n_S,IH|lia].
Qed.

Theorem prefix_search : forall E n bs k, k <= n ->
  place_nodes E bs k =
    if Nat.leb k (length (attempted_nodes E bs n)) then Some (firstn k (attempted_nodes E bs n)) else None.
Proof.
  intros E n. induction n as [|n IH]; intros bs [|k] Bound; try reflexivity; [lia|].
  cbn [place_nodes attempted_nodes]. destruct (first_gap E bs) as [p|]; [|reflexivity].
  rewrite (IH _ k) by lia. cbn [firstn length Nat.leb].
  destruct (Nat.leb k _); reflexivity.
Qed.

Lemma attempted_packed : forall E n bs,
  let ps := attempted_nodes E bs n in place_nodes E bs (length ps) = Some ps.
Proof.
  intros E n bs ps. unfold ps. rewrite (prefix_search E n) by apply attempt_bound.
  now rewrite Nat.leb_refl,firstn_all.
Qed.

Theorem failure_at_capacity : forall E n bs, let ps := attempted_nodes E bs n in
  place_nodes E bs n = None <-> length ps < n.
Proof.
  intros E n bs ps. rewrite (prefix_search E n bs n) by lia. unfold ps.
  destruct (Nat.leb_spec0 n (length (attempted_nodes E bs n))); split; try discriminate; try reflexivity; lia.
Qed.

Theorem failed_next : forall E n bs, let k := length (attempted_nodes E bs n) in
  k < n -> place_nodes E bs (S k) = None.
Proof.
  intros E n bs k Short. rewrite (prefix_search E n) by lia.
  fold k. now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r k)).
Qed.

Theorem capacity_is_maximal : forall E n h, arena_ok h ->
  let k := length (attempted_nodes E (inventory h) n) in
  k < n ->
  ~ exists ps full, length ps = S k /\ Forall (appropriate E) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full.
Proof.
  intros E n h Good k Short. apply (proj1 (no_reservations E h _ Good)).
  now apply failed_next.
Qed.

Theorem prefix_unwind : forall E n h k, arena_ok h ->
  k <= length (attempted_nodes E (inventory h) n) ->
  let ps := firstn k (attempted_nodes E (inventory h) n) in
  replay_events h (grant_nodes E (serial h) ps ++ release_nodes E (serial h) ps) =
    Some (Arena (serial h + k)%nat (active h)).
Proof.
  intros * Good Prefix ps. apply (temporary_nodes E h k ps Good).
  rewrite (prefix_search E n) by (pose proof (attempt_bound E n (inventory h)); lia).
  now rewrite (proj2 (Nat.leb_le _ _) Prefix).
Qed.

Theorem failed_attempt_unwinds : forall E n h, arena_ok h ->
  place_nodes E (inventory h) n = None ->
  exists ps full, length ps < n /\
    replay_events h (grant_nodes E (serial h) ps) = Some full /\
    serial full = (serial h + length ps)%nat /\
    replay_events full (release_nodes E (serial h) ps) = Some (Arena (serial full) (active h)) /\
    ~ space_for E (inventory h) (S (length ps)).
Proof.
  intros * Good Failed. apply failure_at_capacity in Failed.
  pose proof (attempted_packed E n (inventory h)) as Search.
  destruct (place_nodes_sound _ _ _ _ Search) as [_ Layout].
  destruct (place_reservations _ _ _ Good Layout) as [full [Run [_ [Count [_ Drop]]]]].
  exists (attempted_nodes E (inventory h) n),full.
  split; [exact Failed|]. split; [exact Run|]. split; [exact Count|]. split; [exact Drop|].
  apply no_room_exact. now apply failed_next.
Qed.
