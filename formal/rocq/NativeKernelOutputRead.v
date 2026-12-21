From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputHeap NativeKernelOutputPool.
From CppL Require Import NativeKernelOutputInventory NativeKernelOutputLinks NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead NativeKernelTableExtract.
From CppL Require Import LinearCanonical NativeCxxLogic.
Import ListNotations.
Local Open Scope Z_scope.

(* The root and links come from memory. The limit on the traversal is
   the number of grants for the returned table, independent of pointer
   values and the heights stored in the nodes. *)
Definition inspect_output ps m root R :=
  if Nat.eqb (length ps) (length R)
  then read_table (output_heap ps m root) 0 R
  else None.

Definition output_tree ps m root R t :=
  root = tree_root (output_address ps) t /\
  Forall (output_id ps) (cells t) /\
  Permutation (tree_order (output_address ps) t) ps /\
  placed_tree m (output_address ps) 0 t /\ balanced t /\ rows t = enc_terms R.

Lemma output_count : forall t R, rows t = enc_terms R -> length (cells t) = length R.
Proof. intros * Rows. rewrite cells_length,Rows. unfold enc_terms. apply length_map. Qed.

Theorem inspect_output_sound : forall ps m root R t,
  address_book ps -> rows_fit R -> increasing R ->
  inspect_output ps m root R = Some t -> output_tree ps m root R t.
Proof.
  intros * Book Fit Sort Read. unfold inspect_output in Read.
  destruct (Nat.eqb_spec (length ps) (length R)) as [Count|Ne];[|discriminate Read].
  apply (proj1 (read_table_exact _ _ _ _ Fit Sort)) in Read.
  destruct Read as [[Own Nodes Unique Keys Order Height] Rows].
  assert (Terms : Forall linear_pair (rows t)) by (rewrite Rows;exact (terms_in_range _ Fit)).
  destruct (proj1 (projected_nodes t ps m root None Book I Terms) Nodes) as [Ids Match].
  apply root_entry in Own.
  pose proof (proj1 (root_link _ _ _ (proj2 Book) (book_nonzero _ Book) Ids) Own) as Pointer.
  apply NoDup_cons_iff in Unique as [_ Distinct].
  assert (Size : length (cells t) = length ps) by (rewrite Count;exact (output_count _ _ Rows)).
  pose proof (inventory_covered _ _ Book Ids Distinct Size) as All.
  split;[exact Pointer|]. split;[exact Ids|]. split;[exact All|].
  split;[|exact (conj Height Rows)].
  exact (conj (proj2 (mapped_nodes _ _ Book Ids))
    (conj (distinct_output _ _ (proj2 Book) Distinct Ids) Match)).
Qed.

Theorem inspect_output_complete : forall ps m root R t,
  address_book ps -> rows_fit R -> increasing R ->
  output_tree ps m root R t -> inspect_output ps m root R = Some t.
Proof.
  intros * Book Fit Sort (Pointer & Ids & All & [_ [Unique Match]] & Height & Rows).
  pose proof (Permutation_length All) as Count.
  unfold tree_order in Count. rewrite length_map,(output_count _ _ Rows) in Count.
  unfold inspect_output. rewrite Count,Nat.eqb_refl.
  apply (proj2 (read_table_exact _ _ _ _ Fit Sort)). split;[|exact Rows].
  constructor.
  - apply root_entry. exact (proj2 (root_link _ _ _ (proj2 Book) (book_nonzero _ Book) Ids) Pointer).
  - assert (Terms : Forall linear_pair (rows t)) by (rewrite Rows;exact (terms_in_range _ Fit)).
    exact (proj2 (projected_nodes t ps m root None Book I Terms) (conj Ids Match)).
  - exact (address_partition_owned _ _ Ids Unique).
  - rewrite Rows. exact (scanned_keys _ Fit).
  - rewrite Rows. apply StronglySorted_Sorted. exact (scanned_order _ Sort).
  - exact Height.
Qed.

Theorem output_unique : forall ps m root R t u,
  address_book ps -> rows_fit R -> increasing R ->
  output_tree ps m root R t -> output_tree ps m root R u -> t = u.
Proof.
  intros * Book Fit Sort T U.
  pose proof (inspect_output_complete _ _ _ _ _ Book Fit Sort T) as Read.
  rewrite (inspect_output_complete _ _ _ _ _ Book Fit Sort U) in Read. now injection Read.
Qed.
