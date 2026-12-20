From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable
  NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelSysvEncoding
  NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall.
Import ListNotations.
Local Open Scope Z_scope.

Theorem matching_frame : forall d m n,
  node_extent (slot d) -> same_node_words m n (slot d) ->
  node_matches m d -> node_matches n d.
Proof.
  intros * E F M. unfold node_matches, read_wide, low, high, node_left, node_right, node_parent in *.
  repeat rewrite (slot_offset (slot d) _ E) in * by lia.
  assert (Head : n (slot d) = m (slot d)).
  { pose proof (F 0 ltac:(lia) (ex_intro _ 0 eq_refl)) as Eq. now rewrite Z.add_0_r in Eq. }
  rewrite Head, (F 16 ltac:(lia) (ex_intro _ 2 eq_refl)),
    (F 24 ltac:(lia) (ex_intro _ 3 eq_refl)), (F 32 ltac:(lia) (ex_intro _ 4 eq_refl)),
    (F 40 ltac:(lia) (ex_intro _ 5 eq_refl)), (F 48 ltac:(lia) (ex_intro _ 6 eq_refl)),
    (F 56 ltac:(lia) (ex_intro _ 7 eq_refl)).
  exact M.
Qed.

Definition materialize (ds : list node_spec) (m : bank) :=
  fold_right (fun d n => install n d) m ds.

Theorem materialize_words : forall ds m,
  Forall legal_node ds -> data_words m -> data_words (materialize ds m).
Proof.
  intros * Legal W. induction Legal;[exact W|]. apply install_valid;assumption.
Qed.

Theorem materialize_exact : forall ds m, Forall legal_node ds ->
  StronglySorted node_separate (map slot ds) -> Forall (node_matches (materialize ds m)) ds.
Proof.
  intros ds m Legal. induction Legal as [|d rest D All IH]; intro Disjoint;[constructor|].
  inversion Disjoint as [|p ps Tail Apart]; subst. constructor.
  - exact (install_exact _ d D).
  - apply Forall_forall. intros u I.
    pose proof (proj1 (Forall_forall _ _) All u I) as L.
    pose proof (proj1 (Forall_forall _ _) Apart (slot u) (in_map slot _ _ I)) as S.
    exact (matching_frame _ _ _ (proj1 L) (install_separate _ _ _ S)
      (proj1 (Forall_forall _ _) (IH Tail) u I)).
Qed.

Theorem materialize_outside : forall ds m a,
  Forall (fun p => a < p \/ p+64 <= a) (map slot ds) -> materialize ds m a = m a.
Proof.
  induction ds as [|d ds IH];intros * F;[reflexivity|].
  cbn [map] in F. apply Forall_cons_iff in F as [Here Rest].
  unfold materialize. cbn [fold_right]. rewrite install_outside by exact Here.
  exact (IH _ _ Rest).
Qed.

Theorem materialize_preserves_node : forall ds m q,
  Forall (node_separate q) (map slot ds) ->
  same_node_words m (materialize ds m) q.
Proof.
  intros * S i B D. apply materialize_outside. apply Forall_forall.
  intros p I. pose proof (proj1 (Forall_forall _ _) S p I) as Sep.
  unfold node_separate in Sep. lia.
Qed.
