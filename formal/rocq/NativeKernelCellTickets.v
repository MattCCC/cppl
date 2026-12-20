From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxMachine NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelSubscriptPlacement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition tickets (tag : nat -> nat) (loc : nat -> block) (xs : list nat) :=
  map (fun x => (tag x,loc x)) xs.

Definition booked h lower tag loc xs := owns_prefix h lower (tickets tag loc xs).

Definition put_ticket (tag : nat -> nat) x id :=
  fun i => if Nat.eqb i x then id else tag i.

Lemma ticket_blocks : forall tag loc xs, map snd (tickets tag loc xs) = map loc xs.
Proof. intros. unfold tickets. now rewrite map_map. Qed.

Lemma ticket_ids : forall tag loc xs, map fst (tickets tag loc xs) = map tag xs.
Proof. intros. unfold tickets. now rewrite map_map. Qed.

Theorem booked_inventory : forall h lower tag loc xs, booked h lower tag loc xs ->
  Permutation (map loc xs ++ map snd lower) (inventory h).
Proof.
  intros * Frame. rewrite <- (ticket_blocks tag loc xs). exact (owns_blocks _ _ _ Frame).
Qed.

Theorem booked_unique : forall h lower tag loc xs, booked h lower tag loc xs ->
  NoDup (map tag xs) /\ (forall x, In x xs -> ~In (tag x) (map fst lower)).
Proof.
  intros * Frame. pose proof (owns_keys _ _ _ Frame) as Keys. rewrite ticket_ids in Keys.
  apply nodup_app_iff in Keys as [One [_ Apart]].
  split;[exact One|]. intros x Member. apply Apart. now apply in_map.
Qed.

Theorem booked_alive : forall h lower tag loc xs, booked h lower tag loc xs ->
  forall x, In x xs -> In (tag x,loc x) (active h) /\ tag x < serial h.
Proof.
  intros * Frame x Member. split.
  - apply (Permutation_in _ (owns_inventory _ _ _ Frame)). apply in_or_app. left.
    exact (in_map (fun j => (tag j,loc j)) _ _ Member).
  - apply (proj1 (Forall_forall _ _) (owns_bound _ _ _ Frame) (tag x)).
    apply in_or_app. left. rewrite ticket_ids. now apply in_map.
Qed.

Lemma tickets_untouched : forall tag loc xs x id b, ~In x xs ->
  tickets (put_ticket tag x id) (put_block loc x b) xs = tickets tag loc xs.
Proof.
  intros * Fresh. unfold tickets. apply map_ext_in. intros y Member.
  unfold put_ticket,put_block. destruct (Nat.eqb_spec y x);[subst;contradiction|reflexivity].
Qed.

Lemma insert_permutation : forall A (xs : list A) i x,
  Permutation (x::xs) (insert_at i x xs).
Proof.
  intros A xs i x. unfold insert_at.
  rewrite <- (firstn_skipn i xs) at 1. apply Permutation_middle.
Qed.

Lemma remove_permutation : forall A (xs : list A) i x, nth_error xs i = Some x ->
  Permutation xs (x::remove_at i xs).
Proof.
  intros A xs i x At. unfold remove_at.
  assert (Skip : skipn i xs = x::skipn (S i) xs).
  { revert xs At. induction i as [|i IH];intros [|y ys] At;try discriminate.
    - injection At as ->. reflexivity.
    - exact (IH ys At). }
  rewrite <- (firstn_skipn i xs) at 1. rewrite Skip. symmetry. apply Permutation_middle.
Qed.

Theorem book_insert : forall h lower tag loc xs x i b t,
  booked h lower tag loc xs -> ~ In x xs ->
  arena_step h (GrantBlock (serial h) b) = Some t ->
  booked t lower (put_ticket tag x (serial h)) (put_block loc x b) (insert_at i x xs).
Proof.
  intros * Frame Fresh Grant. unfold booked.
  apply (owns_reorder _ _ _ _ (owns_grant _ _ _ _ _ _ Frame Grant)).
  eapply Permutation_trans.
  - exact (Permutation_map (fun j => (put_ticket tag x (serial h) j,put_block loc x b j))
      (Permutation_sym (insert_permutation _ xs i x))).
  - change (Permutation ((put_ticket tag x (serial h) x,put_block loc x b x)::
      tickets (put_ticket tag x (serial h)) (put_block loc x b) xs) ((serial h,b)::tickets tag loc xs)).
    rewrite (tickets_untouched _ _ _ _ _ _ Fresh).
    unfold put_ticket,put_block. now rewrite Nat.eqb_refl.
Qed.

Theorem book_remove : forall h lower tag loc xs x i,
  booked h lower tag loc xs -> nth_error xs i = Some x ->
  exists t, arena_step h (DropBlock (tag x) (base (loc x))) = Some t /\
    booked t lower tag loc (remove_at i xs) /\ retired t (tag x).
Proof.
  intros * Frame At. apply (owns_drop _ _ _ _ _ _ Frame).
  exact (Permutation_map (fun j => (tag j,loc j)) (remove_permutation _ _ _ _ At)).
Qed.

Theorem book_release : forall h lower tag loc xs, booked h lower tag loc xs ->
  forall order, Permutation xs order ->
    replay_events h (relinquish (tickets tag loc order)) = Some (Arena (serial h) lower).
Proof.
  intros * Frame order Order. apply (release_all _ _ _ Frame). now apply Permutation_map.
Qed.
