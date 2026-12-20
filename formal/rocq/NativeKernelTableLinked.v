From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelSysvEncoding
  NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableWords.
From CppL Require Import NativeKernelTablePlan.
Import ListNotations.
Local Open Scope Z_scope.

Theorem address_partition : forall (xs ys : list Z), NoDup (xs ++ ys) ->
  NoDup xs /\ NoDup ys /\ forall p, In p xs -> ~In p ys.
Proof.
  induction xs as [|x xs IH]; intros ys D.
  - split;[constructor|split;[exact D|intros p I;contradiction]].
  - inversion D as [|v vs Fresh Dtail]; subst.
    destruct (IH ys Dtail) as (L & R & Apart). rewrite in_app_iff in Fresh.
    split;[constructor;tauto|]. split;[exact R|].
    intros p [<-|I];[tauto|exact (Apart p I)].
Qed.

Theorem separate_children : forall place l r, Forall node_extent (tree_order place l) ->
  NoDup (tree_order place l ++ tree_order place r) ->
  l <> Leaf -> tree_root place l <> tree_root place r.
Proof.
  intros * F D N Eq. pose proof (root_present place _ N) as I.
  destruct r as [|l' a k v h r'].
  - pose proof (proj1 (Forall_forall _ _) F _ I) as [Pos _]. cbn [tree_root] in Eq. lia.
  - destruct (address_partition _ _ D) as (_ & _ & Apart).
    apply (Apart _ I). rewrite Eq. apply root_present. discriminate.
Qed.

Definition placed_tree m place up t :=
  Forall node_extent (tree_order place t) /\ NoDup (tree_order place t) /\
  Forall (node_matches m) (describe_tree place up t).

Theorem placed_links : forall t m place up,
  placed_tree m place up t -> linked_tree m place up t.
Proof.
  induction t as [|l L a k v h r R]; intros m place up (E & D & M);[exact I|].
  rewrite tree_order_branch in D, E.
  apply Forall_app in E as [El Tail]. apply Forall_cons_iff in Tail as [Here Er].
  cbn [describe_tree] in M. apply Forall_app in M as [Ml Rest].
  apply Forall_cons_iff in Rest as [At Mr].
  destruct At as (_ & _ & Left & Right & Parent & _).
  pose proof (NoDup_remove_1 _ _ _ D) as Dlr.
  destruct (address_partition _ _ Dlr) as (Dl & Dr & _).
  exact (conj Here (conj Parent (conj Left (conj Right
    (conj (separate_children place l r El Dlr)
      (conj (L m place _ (conj El (conj Dl Ml))) (R m place _ (conj Er (conj Dr Mr))))))))).
Qed.

Definition read_pair_at (m : bank) p :=
  (VInt (KU 32) (low_half (m p)), VInt (KI 128) (read_wide m p)).

Theorem matched_rows : forall ds m, Forall (node_matches m) ds ->
  map (read_pair_at m) (map slot ds) = map plan_row ds.
Proof.
  intros * Match. induction Match as [|d rest D All IH];[reflexivity|].
  cbn [map]. rewrite IH. destruct D as [K [V _]].
  unfold read_pair_at. rewrite K, V. reflexivity.
Qed.

Theorem placed_rows_exact : forall t m place up, placed_tree m place up t ->
  Forall linear_pair (rows t) ->
  map (read_pair_at m) (tree_order place t) = rows t.
Proof.
  intros * (_ & _ & M) P. rewrite <- (plan_order t place up).
  rewrite (matched_rows _ _ M). exact (plan_payload _ _ _ P).
Qed.
