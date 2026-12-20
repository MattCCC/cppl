From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy.
Import ListNotations.
Local Open Scope Z_scope.

Definition owner_region (a : Z) := NativeCxxRepresentation.Block a 32.

Definition root_store (m : bank) y place t := put m y (tree_root place t).

(* Place the nodes before selecting the root.  The owner is not a node.
   Reserve its whole expression even when the table is empty. *)
Definition bind_table E s bs y t m :=
  match table_space E s (owner_region y :: bs) t with
  | None => None
  | Some ps =>
    let place := layout_for t ps in
    Some (place, table_memory t place (root_store m y place t))
  end.

Theorem bind_as_build : forall E s bs y t m place n,
  bind_table E s bs y t m = Some (place,n) <->
  build_table E s (owner_region y :: bs) t (root_store m y place t) = Some (place,n).
Proof.
  intros. unfold bind_table, build_table. destruct (table_space _ _ _ _) as [ps|];[|tauto].
  split; intros H; injection H as Eq V;subst;reflexivity.
Qed.

Theorem bound_owner : forall E s bs y t m place n,
  table_abi E -> NoDup (cells t) -> bind_table E s bs y t m = Some (place,n) ->
  n y = tree_root place t /\
  forall a, y < a < y + 32 -> n a = m a.
Proof.
  intros * Abi D H. apply bind_as_build in H.
  assert (I : In (owner_region y) (table_reserve s (owner_region y :: bs)))
    by (right;right;left;reflexivity).
  pose proof (fun a B => built_preserves _ _ _ _ _ _ _ _ a Abi D I B H) as Keep.
  cbn [owner_region NativeCxxRepresentation.base extent] in Keep.
  split.
  - rewrite (Keep y ltac:(lia)). unfold root_store, put. now rewrite Z.eqb_refl.
  - intros a B. rewrite (Keep a ltac:(lia)). unfold root_store, put.
    destruct (Z.eqb_spec a y);[lia|reflexivity].
Qed.

Theorem bound_reserve : forall E s bs y t m place n b a,
  table_abi E -> NoDup (cells t) -> In b (table_reserve s bs) ->
  NativeCxxRepresentation.base b <= a < NativeCxxRepresentation.base b + extent b ->
  a <> y -> bind_table E s bs y t m = Some (place,n) -> n a = m a.
Proof.
  intros * Abi D I B Ne H. apply bind_as_build in H.
  assert (In' : In b (table_reserve s (owner_region y :: bs))).
  { destruct I as [N|[S|T]];[left|right;left|right;right;right];assumption. }
  rewrite (built_preserves _ _ _ _ _ _ _ _ _ Abi D In' B H).
  unfold root_store, put. destruct (Z.eqb_spec a y);[contradiction|reflexivity].
Qed.

Theorem bound_representation : forall E s bs y t m place n,
  table_abi E -> NoDup (cells t) -> balanced t -> Forall linear_pair (rows t) ->
  data_words m -> bind_table E s bs y t m = Some (place,n) ->
  data_words n /\ placed_tree n place 0 t /\ clear_tree s place t /\
  StronglySorted node_separate (tree_order place t).
Proof.
  intros * Abi D B Types W H. pose proof (proj1 (bind_as_build _ _ _ _ _ _ _ _) H) as Built.
  assert (Root : word (tree_root place t)).
  { unfold bind_table in H. destruct (table_space _ _ _ _) as [ps|] eqn:A;[|discriminate H].
    injection H as <- Equal. destruct (table_allocated _ _ _ _ _ Abi D A) as [Order [Live _]].
    apply planned_root. rewrite Order. exact (proj1 Live). }
  exact (built_image _ _ _ _ _ _ _ Abi D B Types (put_words _ y _ W Root) Built).
Qed.
