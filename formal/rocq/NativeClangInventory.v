(* A structural tree certificate for the extracted cursor inventory. This
   rules out orphan nodes and shared/missing children in the submitted tree;
   it cannot rule out missing cursors in the actual Clang semantic AST. *)
From Stdlib Require Import List Bool Arith Lia Arith.Wf_nat.
From CppL Require Import NativeClangFragment.
Import ListNotations ClangFragmentRefinement.
Module ClangInventoryRefinement.
Definition has_child (nodes : snapshot) (parent child : nat) :=
  match get_node nodes parent with
  | Some n => existsb (Nat.eqb child) (children n)
  | None => false
  end.
Definition parents nodes child :=
  filter (fun p => has_child nodes p child) (seq 0 (length nodes)).
Lemma parents_exact : forall nodes p c,
  In p (parents nodes c) <-> exists n, get_node nodes p = Some n /\ In c (children n).
Proof.
  intros nodes p c. unfold parents. rewrite filter_In. split.
  - intros [_ H]. unfold has_child in H. destruct (get_node nodes p) as [n|] eqn:N; [|discriminate].
    apply existsb_exists in H as [x [I E]]. apply Nat.eqb_eq in E. subst x.
    exists n. auto.
  - intros [n [N I]]. split.
    + apply in_seq. unfold get_node in N. assert (B : nth_error nodes p <> None) by congruence.
      apply nth_error_Some in B. lia.
    + unfold has_child. rewrite N. apply existsb_exists. exists c. split; [exact I|apply Nat.eqb_refl].
Qed.
Definition expected_parent_count id := if Nat.eqb id 0 then 0 else 1.
Definition tree_inventory nodes :=
  well_shaped nodes && negb (Nat.eqb (length nodes) 0) &&
  forallb (fun i => Nat.eqb (length (parents nodes i)) (expected_parent_count i)) (seq 0 (length nodes)).
Lemma inventory_shape : forall nodes, tree_inventory nodes = true -> well_shaped nodes = true.
Proof. intros nodes H. unfold tree_inventory in H. apply andb_true_iff in H as [H _]. now apply andb_true_iff in H as [H _]. Qed.
Lemma inventory_nonempty : forall nodes, tree_inventory nodes = true -> 0 < length nodes.
Proof.
  intros nodes H. unfold tree_inventory in H. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [_ H]. apply negb_true_iff in H. apply Nat.eqb_neq in H. lia.
Qed.
Lemma inventory_parent_count : forall nodes id,
  tree_inventory nodes = true -> id < length nodes ->
  length (parents nodes id) = expected_parent_count id.
Proof.
  intros nodes id H B. unfold tree_inventory in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. apply Nat.eqb_eq. apply H. apply in_seq. lia.
Qed.
Theorem inventory_nonroot_parent : forall nodes id,
  tree_inventory nodes = true -> 0 < id -> id < length nodes ->
  exists p n, p < id /\ get_node nodes p = Some n /\ In id (children n) /\ parents nodes id = [p].
Proof.
  intros nodes id H Pos B.
  pose proof (inventory_parent_count nodes id H B) as P.
  unfold expected_parent_count in P. destruct (Nat.eqb id 0) eqn:E; [apply Nat.eqb_eq in E; lia|].
  destruct (parents nodes id) as [|p ps] eqn:Parents; [discriminate|].
  destruct ps; [|discriminate].
  assert (I : In p (parents nodes id)) by (rewrite Parents; simpl; auto).
  apply parents_exact in I as [n [N I]].
  pose proof (snapshot_child_bounds nodes p n id (inventory_shape nodes H) N I) as [Less _].
  exists p,n. auto.
Qed.
Inductive from_root (nodes : snapshot) : nat -> Prop :=
| root : from_root nodes 0
| descend : forall p n child, from_root nodes p -> get_node nodes p = Some n ->
    In child (children n) -> from_root nodes child.
Theorem inventory_all_reachable : forall nodes,
  tree_inventory nodes = true -> forall id, id < length nodes -> from_root nodes id.
Proof.
  intros nodes H id. induction id as [id IH] using lt_wf_ind. intro B.
  destruct id as [|id]; [constructor|].
  assert (Pos : 0 < S id) by lia.
  destruct (inventory_nonroot_parent nodes (S id) H Pos B) as [p [n [Less [N [I _]]]]].
  eapply descend with (p:=p) (n:=n); [apply IH; lia|exact N|exact I].
Qed.
Theorem inventory_root_has_no_parent : forall nodes,
  tree_inventory nodes = true -> parents nodes 0 = [].
Proof.
  intros nodes H. pose proof (inventory_parent_count nodes 0 H (inventory_nonempty nodes H)) as E.
  destruct (parents nodes 0); [reflexivity|discriminate].
Qed.
End ClangInventoryRefinement.
