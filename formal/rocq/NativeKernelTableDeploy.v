From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
Import ListNotations.
Local Open Scope Z_scope.

(* Memory starts with the caller's existing words, including padding.
   Use actual node requests and the reserved regions in the allocator. *)
Definition table_memory t place m := materialize (describe_tree place 0 t) m.

Definition build_table E s bs t m :=
  match table_space E s bs t with
  | None => None
  | Some ps =>
    let place := layout_for t ps in Some (place, table_memory t place m)
  end.

Theorem layout_represents : forall s t place m,
  live_layout s (tree_order place t) ->
  balanced t -> Forall linear_pair (rows t) -> data_words m ->
  data_words (table_memory t place m) /\ placed_tree (table_memory t place m) place 0 t.
Proof.
  intros * (Extent & Clear & Distinct) B Types W.
  pose proof (plan_legal t place 0 B Types Extent ltac:(unfold word, radix;lia)) as All.
  split;[exact (materialize_words _ _ All W)|].
  split;[exact Extent|]. split;[exact (layout_distinct _ Distinct)|].
  apply materialize_exact;[exact All|]. rewrite plan_order. exact Distinct.
Qed.

Theorem built_image : forall E s bs t m place n,
  table_abi E -> NoDup (cells t) -> balanced t -> Forall linear_pair (rows t) ->
  data_words m -> build_table E s bs t m = Some (place,n) ->
  data_words n /\ placed_tree n place 0 t /\ clear_tree s place t /\
  StronglySorted node_separate (tree_order place t).
Proof.
  intros * Abi D B Types W Built. unfold build_table in Built.
  destruct (table_space E s bs t) as [ps|] eqn:P;[|discriminate Built].
  injection Built as <- <-.
  destruct (table_allocated E s bs t ps Abi D P) as (Order & Live & _ & Clear).
  rewrite <- Order in Live.
  destruct (layout_represents _ _ _ _ Live B Types W) as [Words Matches].
  exact (conj Words (conj Matches (conj Clear (proj2 (proj2 Live))))).
Qed.

Theorem built_tree : forall E s bs t m place n,
  table_abi E -> NoDup (cells t) -> balanced t -> Forall linear_pair (rows t) ->
  data_words m -> build_table E s bs t m = Some (place,n) ->
  linked_tree n place 0 t /\ clear_tree s place t /\
  map (read_pair_at n) (tree_order place t) = rows t.
Proof.
  intros * Abi D B Types W Built.
  destruct (built_image _ _ _ _ _ _ _ Abi D B Types W Built) as (_ & Tree & Clear & _).
  exact (conj (placed_links _ _ _ _ Tree) (conj Clear (placed_rows_exact _ _ _ _ Tree Types))).
Qed.

Theorem built_preserves : forall E s bs t m place n b a,
  table_abi E -> NoDup (cells t) -> In b (table_reserve s bs) ->
  NativeCxxRepresentation.base b <= a < NativeCxxRepresentation.base b + extent b ->
  build_table E s bs t m = Some (place,n) -> n a = m a.
Proof.
  intros * Abi D I B Built. unfold build_table in Built.
  destruct (table_space E s bs t) as [ps|] eqn:P;[|discriminate Built]. injection Built as <- <-.
  destruct (table_allocated E s bs t ps Abi D P) as (Order & _).
  unfold table_space in P. destruct (place_nodes_sound _ _ _ _ P) as [_ Placement].
  pose proof (placed_outside _ _ _ Abi Placement b I) as All.
  apply materialize_outside. rewrite plan_order, Order. apply Forall_forall.
  intros p J. pose proof (proj1 (Forall_forall _ _) All p J) as Sep.
  unfold excludes in Sep. lia.
Qed.

Theorem build_impossible : forall E s bs t m, disjoint (table_reserve s bs) ->
  (build_table E s bs t m = None <->
   ~exists ps, length ps = length (cells t) /\ physical E (table_reserve s bs) ps).
Proof.
  intros * D. rewrite <- (table_exhaustion E s bs t D).
  unfold build_table. destruct (table_space E s bs t);split;try reflexivity;discriminate.
Qed.
