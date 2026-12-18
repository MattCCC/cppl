(* The checker can reach its map at a member path. The path, its root
   and the current map are recovered from the iterator returned by find.
   On the heap side the receiver owns tree nodes and the comparator
   denotes their strict order. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition typed_rows tv rs :=
  VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) tv rs.

Definition find_member E p x :=
  with_order (kernel E) (functors kernel_tables) p (fun less => map_find kernel_layout less p x).

Definition index_of (result : nat * bool) (size : nat) :=
  if snd result then fst result else size.

Definition refers_to V p tv rs i w :=
  exists q, fetch V q = Some (typed_rows tv rs) /\ root q = root p /\ path q = path p /\
    w = RVal (VIter q i).

Local Opaque kernel builder_order wp.

Lemma member_lookup : forall E ks x rs V m p tv,
  Forall key_fits ks -> typed_domain ks x ->
  Forall (fun row => typed_domain ks (fst row)) rs ->
  below m V -> fetch V p = Some (typed_rows tv rs) ->
  pure (find_member E p x) V m
    (refers_to V p tv rs (index_of (locate (typed_lt ks) x rs 0) (length rs))) only_allocation.
Proof.
  intros E ks x rs V m p tv F X Keys B Read.
  unfold pure, find_member, with_order, map_find, as_map.
  apply wp_chain, wp_chain. eapply wp_load; [exact Read|reflexivity|]. apply wp_ret.
  apply wp_chain, wp_chain. eapply wp_load; [exact Read|reflexivity|]. apply wp_ret.
  apply wp_chain. eapply wp_of_option; [exact (key_coercion _ _ (native_member _ _ X))|].
  apply wp_chain. eapply wp_pure; [exact (typed_position E ks x rs 0 V m F X Keys B)| |].
  - intros n result Le ->. unfold iterator. apply wp_chain, wp_chain.
    eapply wp_anchor; [exact Read|intros a c L; exact L|].
    intros q Q R P. apply wp_ret, wp_ret. split; [reflexivity|]. split; [exact Le|].
    exists q. split; [exact Q|]. split; [exact R|]. now split.
  - intros n e Le Fail. split; [reflexivity|now split].
Qed.

Lemma search_number : forall ks x t M a,
  Forall key_fits ks -> typed_domain ks x ->
  table_holds (typed_domain ks) (typed_lt ks) M a t ->
  let i := index_of (locate (typed_lt ks) x (rows t) 0) (length (rows t)) in
  i <= length (rows t) /\ search (typed_lt ks) x t = nth_error (cells t) i.
Proof.
  intros ks x t M a F X T. pose proof (typed_strict_weak ks F) as SW.
  pose proof (table_keys _ _ _ _ _ T) as D.
  pose proof (search_locate _ _ _ x t 0 SW X D
    (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ T))) as P.
  destruct (search (typed_lt ks) x t) as [c|].
  - destruct P as [i [-> Node]]. cbn [index_of snd fst Nat.add].
    split; [|exact (eq_sym Node)].
    assert (i < length (cells t)) by (apply nth_error_Some; rewrite Node; discriminate).
    rewrite cells_length in H. lia.
  - unfold index_of. rewrite P. split; [apply Nat.le_refl|].
    symmetry. apply nth_error_None. rewrite cells_length. apply Nat.le_refl.
Qed.

Theorem typed_find : forall E ks x tv M n a q t V m p,
  Forall key_fits ks -> typed_domain ks x ->
  table_holds (typed_domain ks) (typed_lt ks) M a t ->
  below n M -> fetch M q = Some x ->
  below m V -> fetch V p = Some (typed_rows tv (rows t)) ->
  wp (table_run E (RClass C_TypedTerm) tv (tree_order ks) tb_find [RLoc (at_cell a); RLoc q])
    (fun s r => memory s = M /\ exists i,
      i <= length (rows t) /\ r = RVal (iterator_at (nth_error (cells t) i)) /\
      pure (find_member E p x) V m (refers_to V p tv (rows t) i) only_allocation)
    (fun _ _ => False) (State M n).
Proof.
  intros E ks x tv M n a q t V m p F X T B Read Bound Map.
  eapply wp_mono; [exact (table_find_search E _ tv _ (tree_order_steady ks) M n a t _ _ q x
    (typed_strict_weak ks F) T Read X B)| |auto].
  intros s r [Mem ->]. split; [exact Mem|].
  destruct (search_number ks x t M a F X T) as [Size Eq].
  eexists. split; [exact Size|]. split; [rewrite Eq; reflexivity|].
  exact (member_lookup E ks x _ V m p tv F X (table_keys _ _ _ _ _ T) Bound Map).
Qed.
