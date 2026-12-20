(* Combine slot checking with the concrete image of every public
   argument. The same allocation plan must avoid all four. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation NativeObligations
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelObjectMatch NativeKernelArgumentImage
  NativeKernelArgumentSlices NativeKernelArgumentPlacement NativeKernelPublicStack
  NativeKernelNodePacking NativeKernelImagePacking NativeKernelPhysicalNodes.
Import ListNotations.
Local Open Scope nat_scope.

Definition expected_values c :=
  [enc_context (definitions c) (revision c); enc_prop (goal c);
   enc_evid (evidence c); enc_limits (limits c)].

Lemma slots_list : forall c M, check_slots c M = true <->
  matches (matches_argument M) (public_arguments c) (expected_values c) = true.
Proof.
  intros. unfold check_slots, public_arguments, expected_values. cbn [matches].
  rewrite !andb_true_iff. tauto.
Qed.

Lemma matches_position : forall A B (test : A -> B -> bool) xs ys i x,
  matches test xs ys = true -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ test x y = true.
Proof.
  intros A B test xs. induction xs as [|a xs IH]; intros [|b ys] [|i] x T N; try discriminate.
  - injection N as <-. apply andb_true_iff in T as [Here _]. now exists b.
  - apply andb_true_iff in T as [_ Tail]. exact (IH _ _ _ Tail N).
Qed.

Definition public_view c M im i :=
  match nth_error (public_arguments c) i with
  | None => None
  | Some r => argument_image kernel_underlying M (firstn i (public_arguments c)) r im
  end.

Theorem checked_view : forall c im s i r, check_caller c im s = true ->
  nth_error (public_arguments c) i = Some r ->
  exists v sub, nth_error (expected_values c) i = Some v /\
    public_view c (memory s) im i = Some (v,sub) /\
    read_image (machine c) (low_byte_first c) kernel_underlying [v] sub = true /\
    contains_image im sub.
Proof.
  intros * Check N. unfold check_caller in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[_ Slots] Read]. apply slots_list in Slots.
  destruct (matches_position _ _ _ _ _ _ _ Slots N) as (v & Value & Match).
  apply (image_matches kernel_underlying _ (firstn i (public_arguments c)) _ im) in Match
    as (sub & Got).
  exists v,sub. split; [exact Value|]. split; [unfold public_view; now rewrite N|].
  split; [|exact (argument_contained _ _ _ _ _ _ _ Got)].
  unfold stack_objects in Read.
  assert (Shape : public_arguments c =
    firstn i (public_arguments c) ++ r :: skipn (S i) (public_arguments c)).
  { clear - N. revert N. generalize (public_arguments c). intros l. revert i. induction l as [|a xs IH];
      intros [|i] N; try discriminate.
    - injection N as <-. reflexivity.
    - cbn [firstn skipn app]. f_equal. exact (IH i N). }
  rewrite Shape in Read. exact (argument_image_valid _ _ _ _ _ _ _ _ _ _ Read Got).
Qed.

Theorem public_placements : forall c im s n ps, check_caller c im s = true ->
  place_nodes (machine c) (allocations im) n = Some ps ->
  length ps = n /\ forall i v sub, public_view c (memory s) im i = Some (v,sub) ->
    physical (machine c) (allocations sub) ps.
Proof.
  intros * Check Plan. unfold check_caller in Check. apply andb_true_iff in Check as [_ Read].
  destruct (image_storage _ _ _ _ _ Read) as [_ [D _]].
  split; [exact (proj1 (place_nodes_sound _ _ _ _ Plan))|].
  intros i v sub Got. unfold public_view in Got.
  destruct (nth_error (public_arguments c) i) as [r|]; [|discriminate].
  exact (proj2 (argument_placement _ _ _ _ _ _ _ _ _ _ D Got Plan)).
Qed.

Theorem public_exhaustion : forall c im s i v sub n, check_caller c im s = true ->
  public_view c (memory s) im i = Some (v,sub) ->
  place_nodes (machine c) (allocations sub) n = None ->
  place_nodes (machine c) (allocations im) n = None.
Proof.
  intros * Check Got Empty. unfold check_caller in Check. apply andb_true_iff in Check as [_ Read].
  destruct (image_storage _ _ _ _ _ Read) as [_ [D _]].
  unfold public_view in Got. destruct (nth_error (public_arguments c) i); [|discriminate].
  exact (argument_exhausted _ _ _ _ _ _ _ _ _ D Got Empty).
Qed.
