From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxMachine NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelSubscriptPlacement.
From CppL Require Import NativeKernelCellTickets NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelNodeReservations NativeKernelImagePacking.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Number the copied cells in the order in which the reservation log
   grants their storage. Tree order is independent of future erasures. *)
Fixpoint number_cells start (xs : list nat) : nat -> nat :=
  match xs with
  | [] => fun _ => 0
  | x :: tail => put_ticket (number_cells (S start) tail) x start
  end.

Lemma next_number : forall x xs start, number_cells start (x::xs) x = start.
Proof. intros. cbn [number_cells]. unfold put_ticket. now rewrite Nat.eqb_refl. Qed.

Lemma ticket_tail : forall tag loc x id xs, ~In x xs ->
  tickets (put_ticket tag x id) loc xs = tickets tag loc xs.
Proof.
  intros * Fresh. apply map_ext_in. intros y Member. unfold put_ticket.
  destruct (Nat.eqb_spec y x);[subst;contradiction|reflexivity].
Qed.

Lemma number_head : forall x xs start loc, ~ In x xs ->
  tickets (number_cells start (x::xs)) loc (x::xs) =
    (start,loc x)::tickets (number_cells (S start) xs) loc xs.
Proof.
  intros * Fresh. change ((number_cells start (x::xs) x,loc x)::
    tickets (number_cells start (x::xs)) loc xs =
    (start,loc x)::tickets (number_cells (S start) xs) loc xs).
  rewrite next_number. cbn [number_cells]. now rewrite ticket_tail.
Qed.

Lemma number_range : forall xs start, NoDup xs ->
  map (number_cells start xs) xs = seq start (length xs).
Proof.
  induction xs as [|x xs IH];intros start Unique;[reflexivity|].
  inversion Unique as [|y ys Apart Tail];subst.
  cbn [map]. rewrite next_number. cbn [length seq]. f_equal.
  rewrite <- (IH (S start) Tail). apply map_ext_in. intros i Member.
  cbn [number_cells]. unfold put_ticket. destruct (Nat.eqb_spec i x);[subst;contradiction|reflexivity].
Qed.

Theorem number_at : forall xs start i x, NoDup xs -> nth_error xs i = Some x ->
  number_cells start xs x = start + i.
Proof.
  induction xs as [|y ys IH];intros start [|i] x Unique At;try discriminate.
  - injection At as ->. rewrite next_number. lia.
  - inversion Unique as [|z zs Fresh Tail];subst.
    cbn [number_cells]. unfold put_ticket. destruct (Nat.eqb_spec x y).
    + subst. exfalso. apply Fresh. exact (nth_error_In _ i At).
    + rewrite (IH (S start) i x Tail At). lia.
Qed.

Theorem grant_book : forall xs E ps h loc, arena_ok h -> NoDup xs ->
  map loc xs = map (node_at E) ps -> placement E (inventory h) ps ->
  exists full, replay_events h (grant_nodes E (serial h) ps) = Some full /\
    serial full = serial h + length xs /\
    booked full (active h) (number_cells (serial h) xs) loc xs.
Proof.
  induction xs as [|x xs IH];intros E [|p ps] h loc Ok Unique Blocks Place;try discriminate.
  - exists h. split;[reflexivity|]. split;[cbn;lia|exact (owns_empty h Ok)].
  - injection Blocks as At Rest. inversion Unique as [|y ys Fresh More];subst.
    destruct Place as [Room Plan]. pose proof (node_can_enter _ _ _ Ok Room) as Push.
    pose proof (owns_grant _ _ _ _ _ _ (owns_empty _ Ok) Push) as First.
    destruct (IH E ps (push_node E h p) loc (proj1 First) More Rest Plan)
      as (full & Run & Size & Tail).
    exists full. split;[cbn [grant_nodes replay_events];now rewrite Push|].
    split;[cbn [push_node serial length] in *;lia|].
    unfold booked. rewrite (number_head _ _ _ _ Fresh),At.
    apply (owns_reorder _ _ _ _ (join_frames _ _ _ _ _ First Tail)).
    rewrite <- (app_nil_r (tickets (number_cells (S (serial h)) xs) loc xs)) at 1. apply Permutation_middle.
Qed.

Theorem planned_book : forall E h xs loc ps, arena_ok h -> NoDup xs ->
  map loc xs = map (node_at E) ps -> place_nodes E (inventory h) (length xs) = Some ps ->
  exists full, replay_events h (grant_nodes E (serial h) ps) = Some full /\
    serial full = serial h + length xs /\
    booked full (active h) (number_cells (serial h) xs) loc xs.
Proof.
  intros * Ok Unique Blocks Plan.
  exact (grant_book _ _ _ _ _ Ok Unique Blocks (proj2 (place_nodes_sound _ _ _ _ Plan))).
Qed.

Theorem close_planned : forall E h xs loc ps, arena_ok h -> NoDup xs ->
  map loc xs = map (node_at E) ps -> place_nodes E (inventory h) (length xs) = Some ps ->
  forall order, Permutation xs order ->
  replay_events h (grant_nodes E (serial h) ps ++
    relinquish (tickets (number_cells (serial h) xs) loc order)) =
    Some (Arena (serial h + length xs) (active h)).
Proof.
  intros * Ok Unique Blocks Plan order Perm.
  destruct (planned_book _ _ _ _ _ Ok Unique Blocks Plan) as (full & Run & Size & Frame).
  rewrite replay_append,Run,(book_release _ _ _ _ _ Frame order Perm),Size. reflexivity.
Qed.
