From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxLogic NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
Import ListNotations.
Local Open Scope Z_scope.

(* Rebuild only the table's node fields. No identifier or generation
   observed in this projection is used as a host pointer. *)
Definition decoded_node ps (m : bank) p :=
  raw_node (VInt (KU 32) (low_half (m p))) (VInt (KI 128) (read_wide m p))
    (link_value (output_link ps (node_left m p)))
    (link_value (output_link ps (node_right m p)))
    (output_link ps (node_parent m p)) (low_half (m (p+56))).

Fixpoint output_slots ps m (remaining : list Z) : heap :=
  match remaining with
  | [] => []
  | p :: rest =>
      (S (length rest), Cell 0 (decoded_node ps m p)) :: output_slots ps m rest
  end.

Definition output_heap ps m root : heap :=
  (0%nat, Cell 0 (VObj s_table [(s_root,link_value (output_link ps root))])) ::
  output_slots ps m ps.

Lemma slot_lookup : forall rest ps m i c,
  lookup i (output_slots ps m rest) = Some c <->
  output_id rest i /\ c = Cell 0 (decoded_node ps m (output_address rest i)).
Proof.
  induction rest as [|p rest IH];intros ps m i c.
  - unfold output_id. cbn [length output_slots lookup]. split;[discriminate|intros [H _];lia].
  - cbn [output_slots lookup output_address].
    destruct (Nat.eqb_spec i (S (length rest))) as [->|Ne].
    + split.
      * intros Eq. injection Eq as <-. split;[unfold output_id;cbn [length];lia|reflexivity].
      * intros [_ ->]. reflexivity.
    + rewrite IH. unfold output_id. cbn [length]. intuition lia.
Qed.

Lemma root_entry : forall ps m root t,
  (exists g, lookup 0 (output_heap ps m root) =
    Some (Cell g (VObj s_table [(s_root,owner_of t)]))) <->
  link_value (output_link ps root) = owner_of t.
Proof.
  intros. cbn [output_heap lookup Nat.eqb]. split.
  - intros [g H]. injection H as _ Eq. exact Eq.
  - intros Eq. rewrite Eq. exists 0%nat. reflexivity.
Qed.

Lemma node_entry : forall ps m root i k v l r up h,
  (exists g, lookup i (output_heap ps m root) = Some (Cell g (node k v l r up h))) <->
  output_id ps i /\ decoded_node ps m (output_address ps i) = node k v l r up h.
Proof.
  intros. unfold output_heap. cbn [lookup].
  destruct (Nat.eqb_spec i 0) as [->|Ne].
  - split;[intros [g Eq];discriminate Eq|intros [H _];unfold output_id in H;lia].
  - split.
    + intros [g Eq]. apply slot_lookup in Eq as [Id Same]. exact (conj Id (eq_sym (f_equal contents Same))).
    + intros [Id Eq]. exists 0%nat. apply slot_lookup. split;[exact Id|]. now rewrite Eq.
Qed.

Definition root_id t :=
  match t with Leaf => None | Branch _ a _ _ _ _ => Some a end.

Lemma root_number : forall t, owner_of t = link_value (root_id t).
Proof. destruct t;reflexivity. Qed.

Lemma number_exact : forall x y, link_value x = link_value y <-> x = y.
Proof.
  intros x y. split;[|congruence]. intros Eq.
  pose proof (proj2 (owner_link_exact _ x) eq_refl) as L.
  pose proof (proj2 (owner_link_exact _ y) eq_refl) as R.
  rewrite Eq,R in L. now injection L.
Qed.

Lemma numbered_child : forall ps t,
  Forall (output_id ps) (cells t) -> parent_id ps (root_id t).
Proof.
  intros ps [|l i k v h r] Ids;[exact I|].
  apply (proj1 (Forall_forall _ _) Ids i). cbn [cells]. apply in_or_app. now right;left.
Qed.

Theorem root_link : forall ps p t,
  NoDup ps -> ~ In 0 ps -> Forall (output_id ps) (cells t) ->
  (link_value (output_link ps p) = owner_of t <-> p = tree_root (output_address ps) t).
Proof.
  intros * D N Ids. rewrite root_number, number_exact, (decoded_link_exact _ _ _ D N
    (numbered_child _ _ Ids)). destruct t;reflexivity.
Qed.
