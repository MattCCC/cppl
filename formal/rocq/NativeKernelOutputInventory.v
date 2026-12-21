From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputPool.
Import ListNotations.
Local Open Scope Z_scope.

Lemma distinct_output : forall ps ids, NoDup ps -> NoDup ids ->
  Forall (output_id ps) ids -> NoDup (map (output_address ps) ids).
Proof.
  intros * Book Unique. induction Unique as [|i rest Fresh Unique IH];intros Ids;[constructor|].
  apply Forall_cons_iff in Ids as [Id Tail]. cbn [map]. constructor;[|exact (IH Tail)].
  intros Member. apply in_map_iff in Member as (j & Eq & J).
  pose proof (proj1 (Forall_forall _ _) Tail _ J) as Valid.
  apply Fresh. rewrite <- (output_address_injective _ _ _ Book Valid Id Eq). exact J.
Qed.

Lemma mapped_nodes : forall ps t, address_book ps -> Forall (output_id ps) (cells t) ->
  incl (tree_order (output_address ps) t) ps /\
  Forall node_extent (tree_order (output_address ps) t).
Proof.
  intros ps t [Ext D] Ids.
  assert (Sub : incl (tree_order (output_address ps) t) ps).
  { intros p Member. apply in_map_iff in Member as (i & <- & I).
    exact (address_member _ _ (proj1 (Forall_forall _ _) Ids _ I)). }
  split;[exact Sub|]. apply Forall_forall. intros p I. exact (proj1 (Forall_forall _ _) Ext _ (Sub p I)).
Qed.

(* Equal cardinality with an injective placement excludes detached
   allocations as well as duplicate references to a single live node. *)
Theorem inventory_covered : forall ps t, address_book ps ->
  Forall (output_id ps) (cells t) -> NoDup (cells t) ->
  length (cells t) = length ps ->
  Permutation (tree_order (output_address ps) t) ps.
Proof.
  intros * Book Ids Unique Count.
  pose proof (distinct_output _ _ (proj2 Book) Unique Ids) as Distinct.
  pose proof (proj1 (mapped_nodes _ _ Book Ids)) as Sub.
  apply NoDup_Permutation;[exact Distinct|exact (proj2 Book)|].
  intros p. split;[apply Sub|].
  assert (Reverse : incl ps (tree_order (output_address ps) t)).
  { eapply NoDup_length_incl;[exact Distinct|unfold tree_order;rewrite length_map,Count;lia|exact Sub]. }
  exact (Reverse p).
Qed.

Theorem address_partition_owned : forall ps t,
  Forall (output_id ps) (cells t) ->
  NoDup (tree_order (output_address ps) t) -> NoDup (0%nat :: cells t).
Proof.
  intros * Ids D. constructor;[|exact (NoDup_map_inv _ _ D)].
  intro I. pose proof (proj1 (Forall_forall _ _) Ids _ I) as Bad.
  unfold output_id in Bad. lia.
Qed.
