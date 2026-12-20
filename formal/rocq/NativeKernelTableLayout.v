From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideSubtract
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
Import ListNotations.
Local Open Scope Z_scope.

(* The two reserved intervals are included when checking every allocation.
   Even if they overlap, both constraints must hold. *)
Definition table_reserve s bs := null_block :: occupied_stack s :: bs.
Definition table_space E s bs t :=
  place_nodes E (table_reserve s bs) (length (cells t)).

Definition live_layout s ps :=
  Forall node_extent ps /\ Forall (fun p => outside_frames s p 64) ps /\
  StronglySorted node_separate ps.

Theorem layout_live : forall E ps bs s,
  table_abi E -> In null_block bs -> In (occupied_stack s) bs ->
  placement E bs ps -> live_layout s ps.
Proof.
  intros E ps. induction ps as [|p ps IH]; intros bs s A N S P.
  - split;[constructor|split;constructor].
  - pose proof (placed_apart E ps bs p A P) as Separate.
    destruct P as [R Tail].
    destruct (IH (node_at E p :: bs) s A (or_intror N) (or_intror S) Tail) as (L & F & D).
    split;[constructor;[exact (allocated_node E bs p A N R)|exact L]|].
    split;[constructor;[exact (allocated_frame E bs s p A S R)|exact F]|].
    constructor;assumption.
Qed.

Theorem layout_distinct : forall ps, StronglySorted node_separate ps -> NoDup ps.
Proof.
  intros ps D. induction D as [|p ps D IH F];constructor;[|exact IH].
  intro I. pose proof (proj1 (Forall_forall _ _) F p I) as Bad.
  unfold node_separate in Bad. lia.
Qed.

Definition layout_for t ps := addresses (cells t) ps.

Theorem table_allocated : forall E s bs t ps,
  table_abi E -> NoDup (cells t) -> table_space E s bs t = Some ps ->
  tree_order (layout_for t ps) t = ps /\ live_layout s ps /\
  NoDup ps /\ clear_tree s (layout_for t ps) t.
Proof.
  intros * A D P. unfold table_space in P.
  destruct (place_nodes_sound _ _ _ _ P) as [L Alloc].
  pose proof (layout_live E ps (table_reserve s bs) s A (or_introl eq_refl) (or_intror (or_introl eq_refl)) Alloc) as Live.
  assert (Names : tree_order (layout_for t ps) t = ps) by (apply address_list; assumption).
  split;[exact Names|]. split;[exact Live|]. split.
  - exact (layout_distinct _ (proj2 (proj2 Live))).
  - unfold clear_tree. rewrite Names. exact (proj1 (proj2 Live)).
Qed.

Theorem table_exhaustion : forall E s bs t, disjoint (table_reserve s bs) ->
  (table_space E s bs t = None <->
   ~exists ps, length ps = length (cells t) /\ physical E (table_reserve s bs) ps).
Proof. intros. apply packing_exact. assumption. Qed.
