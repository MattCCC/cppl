(* Extracting the donor rows moves their blocks to the front of the
   allocator view. Least-fit packing cannot observe that reordering.
   The single-node search can choose a different address, but gives
   exactly the same grant or refusal. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodeSearch
  NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelSubtractSchedule.
Import ListNotations.
Local Open Scope list_scope.

Lemma room_permutation : forall E xs ys p, Permutation xs ys ->
  room_for E xs p = room_for E ys p.
Proof.
  intros E xs ys p P. induction P as [|a xs ys P IH|a b xs|xs ys zs P IH Q J].
  - reflexivity.
  - apply Bool.eq_true_iff_eq. rewrite !room_cons, IH. reflexivity.
  - apply Bool.eq_true_iff_eq. rewrite !room_cons. tauto.
  - now rewrite IH.
Qed.

Lemma least_gap_permutation : forall E xs ys, Permutation xs ys ->
  first_gap E xs = first_gap E ys.
Proof.
  intros E xs ys P. pose proof (first_gap_exact E xs) as X. pose proof (first_gap_exact E ys) as Y.
  destruct (first_gap E xs) as [p|], (first_gap E ys) as [q|]; [| | |reflexivity].
  - destruct X as [A B], Y as [C D]. f_equal. apply Z.le_antisymm.
    + apply B. now rewrite (room_permutation _ _ _ _ P).
    + apply D. now rewrite <- (room_permutation _ _ _ _ P).
  - destruct X as [A _]. rewrite (room_permutation _ _ _ _ P), Y in A. discriminate.
  - destruct Y as [A _]. rewrite <- (room_permutation _ _ _ _ P) in A. now rewrite X in A.
Qed.

Theorem packing_permutation : forall count E xs ys, Permutation xs ys ->
  place_nodes E xs count = place_nodes E ys count.
Proof.
  induction count as [|k IH]; intros E xs ys P; [reflexivity|].
  cbn [place_nodes]. rewrite (least_gap_permutation _ _ _ P).
  destruct (first_gap E ys) as [q|]; [|reflexivity].
  now rewrite (IH E _ _ (perm_skip (node_at E q) P)).
Qed.

Theorem physical_permutation : forall E xs ys ps, Permutation xs ys ->
  physical E xs ps -> physical E ys ps.
Proof.
  intros E xs ys ps P [[zs [Q L]] A]. split; [|exact A].
  exists zs. split; [|exact L]. eapply Permutation_trans; [|exact Q].
  apply Permutation_app_head, Permutation_sym, P.
Qed.

Theorem grant_in_image : forall E live reserve bs j,
  Permutation (live ++ reserve) bs ->
  (serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) live
    (automatic E reserve live)) j = None <->
   serves_node E j = None /\ exists p, room_for E bs p = true).
Proof.
  intros E live reserve bs j P. rewrite automatic_complete. split.
  - intros [Grant [p Ok]]. split; [exact Grant|]. exists p.
    now rewrite <- (room_permutation _ _ _ _ P).
  - intros [Grant [p Ok]]. split; [exact Grant|]. exists p.
    now rewrite <- (room_permutation _ _ _ _ P) in Ok.
Qed.
