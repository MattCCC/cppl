From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputHeap NativeKernelOutputPool.
Import ListNotations.
Local Open Scope Z_scope.

Lemma parent_number : forall a b, option_map at_cell a = option_map at_cell b -> a = b.
Proof. intros [i|] [j|] H;try discriminate H;[now injection H as ->|reflexivity]. Qed.

Theorem decoded_fields : forall ps m up l i k v h r,
  address_book ps -> parent_id ps up ->
  Forall (output_id ps) (cells l) -> Forall (output_id ps) (cells r) ->
  linear_pair (k,v) ->
  (decoded_node ps m (output_address ps i) = node k v l r up h <->
   node_matches m (describe_node (output_address ps) (link_address ps up) l i k v h r)).
Proof.
  intros * Book Parent Left Right (z & u & Eq & _). injection Eq as -> ->.
  pose proof (root_link ps (node_left m (output_address ps i)) l
    (proj2 Book) (book_nonzero _ Book) Left) as L.
  pose proof (root_link ps (node_right m (output_address ps i)) r
    (proj2 Book) (book_nonzero _ Book) Right) as R.
  pose proof (decoded_link_exact ps up (node_parent m (output_address ps i))
    (proj2 Book) (book_nonzero _ Book) Parent) as P.
  unfold decoded_node, raw_node, node, node_matches, describe_node.
  cbn [slot index_bits multiplier left_link right_link up_link rank_bits row_index row_value].
  split.
  - intros E. injection E as Key Value A B C Height.
    exact (conj Key (conj Value (conj (proj1 L A) (conj (proj1 R B)
      (conj (proj1 P (parent_number _ _ C)) Height))))).
  - intros (Key & Value & A & B & C & Height).
    now rewrite Key, Value, (proj2 L A), (proj2 R B), (proj2 P C), Height.
Qed.

Theorem projected_nodes : forall t ps m root up,
  address_book ps -> parent_id ps up -> Forall linear_pair (rows t) ->
  (nodes_in (output_heap ps m root) up t <->
   Forall (output_id ps) (cells t) /\
   Forall (node_matches m) (describe_tree (output_address ps) (link_address ps up) t)).
Proof.
  induction t as [|l L i k v h r R];intros ps m root up Book Parent Terms.
  - split;[intros;split;constructor|intros;exact I].
  - cbn [rows] in Terms. apply Forall_app in Terms as [TL Terms].
    apply Forall_cons_iff in Terms as [Pair TR].
    cbn [nodes_in cells describe_tree].
    rewrite node_entry, !Forall_app, !Forall_cons_iff.
    split.
    + intros [[Id Match] [NL NR]].
      destruct (proj1 (L ps m root (Some i) Book Id TL) NL) as [IL ML].
      destruct (proj1 (R ps m root (Some i) Book Id TR) NR) as [IR MR].
      pose proof (proj1 (decoded_fields _ _ _ l i k v h r Book Parent IL IR Pair) Match) as At.
      exact (conj (conj IL (conj Id IR)) (conj ML (conj At MR))).
    + intros [[IL [Id IR]] [ML [At MR]]].
      split.
      * split;[exact Id|]. exact (proj2 (decoded_fields _ _ _ l i k v h r Book Parent IL IR Pair) At).
      * exact (conj (proj2 (L ps m root (Some i) Book Id TL) (conj IL ML))
          (proj2 (R ps m root (Some i) Book Id TR) (conj IR MR))).
Qed.
