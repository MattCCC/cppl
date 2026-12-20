From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead NativeKernelImageStorage NativeKernelExpressionScan.
Import ListNotations.
Local Open Scope Z_scope.

Theorem terms_in_range : forall D, rows_fit D -> Forall linear_pair (enc_terms D).
Proof.
  induction D as [|[k v] D IH]; [constructor|]. intros [[K V] Tail].
  constructor;[|exact (IH Tail)]. exists (Z.of_nat k), v. split;[reflexivity|]. split.
  - cbn [in_kind]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
    exact (conj (Nat2Z.is_nonneg k) K).
  - cbn [in_kind]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. exact V.
Qed.

Definition tree_ready t :=
  NoDup (cells t) /\ balanced t /\ Forall linear_pair (rows t).

Theorem read_ready : forall M a D t, rows_fit D -> increasing D ->
  read_table M a D = Some t ->
  tree_ready t /\ nodes_in M None t /\ rows t = enc_terms D.
Proof.
  intros * Fit Order Read.
  destruct (proj1 (read_table_exact _ _ _ _ Fit Order) Read) as [[Obj Nodes Owned Keys Sorted B] Rows].
  inversion Owned as [|p ps Fresh Dp]; subst.
  split;[|exact (conj Nodes Rows)]. split;[exact Dp|].
  split;[exact B|]. rewrite Rows. exact (terms_in_range _ Fit).
Qed.

Theorem scan_ready : forall E low under im M a b R x D y N owner t,
  scan_operands E low under im M a b = Some ((R,x),(D,y)) ->
  read_table N owner D = Some t ->
  tree_ready t /\ nodes_in N None t /\ rows t = enc_terms D /\
  fits_wide x /\ fits_wide y /\ disjoint (allocations im).
Proof.
  intros * Scan Read.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [(_ & _ & _ & X) [(_ & Fit & Ord & Y) Disjoint]].
  destruct (read_ready _ _ _ _ Fit Ord Read) as (Ready & Nodes & Rows).
  exact (conj Ready (conj Nodes (conj Rows (conj X (conj Y Disjoint))))).
Qed.

Theorem table_heap_rows : forall M a D t place n up,
  rows_fit D -> increasing D -> read_table M a D = Some t -> placed_tree n place up t ->
  linked_tree n place up t /\
  map (read_pair_at n) (tree_order place t) = enc_terms D /\
  nodes_in M None t.
Proof.
  intros * Fit Order Read Tree.
  destruct (read_ready _ _ _ _ Fit Order Read) as [(_ & _ & Types) [Nodes Rows]].
  exact (conj (placed_links _ _ _ _ Tree)
    (conj (eq_trans (placed_rows_exact _ _ _ _ Tree Types) Rows) Nodes)).
Qed.
