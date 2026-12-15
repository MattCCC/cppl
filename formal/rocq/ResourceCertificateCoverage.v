(* C++L 1.2.0 MSP-055: independent certificate-shape validation.

   Node and edge coverage are properties of the canonical modeled program;
   a producer cannot choose which obligations its certificate has to prove.
   The executable predicate enumerates the program's own edges, checks each
   target, checks that the proof order is exactly that enumeration, and checks
   that every program node has exactly one input proof.

   This is the coverage part of the resource checker, not its complete rule
   semantics or native source correspondence.  Its output is never a proof
   of memory safety by itself. *)
From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import Resource.
Import ListNotations.

Fixpoint enumerate_from {A : Type} (index : nat) (xs : list A) :
  list (nat * A) :=
  match xs with
  | [] => []
  | x :: tail => (index, x) :: enumerate_from (S index) tail
  end.

Definition enumerate {A : Type} (xs : list A) : list (nat * A) :=
  enumerate_from 0 xs.

Definition expected_edges (program : function) : list (nat * nat) :=
  flat_map
    (fun indexed =>
       let '(node_index, node_value) := indexed in
       map (fun indexed_edge => (node_index, fst indexed_edge))
           (enumerate (n_edges node_value)))
    (enumerate (fn_nodes program)).

Definition covered_edges (certificate : function_certificate) :
    list (nat * nat) :=
  map (fun e => (ep_node e, ep_edge e)) (fc_edges certificate).

Definition equal_edge (x y : nat * nat) : bool :=
  Nat.eqb (fst x) (fst y) && Nat.eqb (snd x) (snd y).

Fixpoint edge_list_equal (left right : list (nat * nat)) : bool :=
  match left, right with
  | [], [] => true
  | a :: xs, b :: ys => equal_edge a b && edge_list_equal xs ys
  | _, _ => false
  end.

Definition target_valid (count : nat) (e : edge) : bool :=
  (e_target e <? count)%nat.

Definition targets_valid (program : function) : bool :=
  forallb
    (fun node_value =>
       forallb (target_valid (length (fn_nodes program))) (n_edges node_value))
    (fn_nodes program).

Definition structurally_covered (certificate : function_certificate) : bool :=
  Nat.eqb (length (fc_nodes certificate))
          (length (fn_nodes (fc_program certificate))) &&
  edge_list_equal (covered_edges certificate)
                  (expected_edges (fc_program certificate)) &&
  targets_valid (fc_program certificate).

Lemma equal_edge_reflect : forall x y,
  equal_edge x y = true <-> x = y.
Proof.
  intros [xa xb] [ya yb]. unfold equal_edge; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq.
  split.
  - intros [A B]. subst. reflexivity.
  - intros H. inversion H. auto.
Qed.

Lemma edge_list_equal_exact : forall xs ys,
  edge_list_equal xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros ys;
    destruct ys as [|y ys]; simpl; try (split; intro H; discriminate).
  - split; reflexivity.
  - rewrite andb_true_iff, equal_edge_reflect, IH.
    split.
    + intros [A B]. now subst.
    + intros H. inversion H. subst. auto.
Qed.

Theorem complete_certificate_has_all_nodes : forall c,
  structurally_covered c = true ->
  length (fc_nodes c) = length (fn_nodes (fc_program c)).
Proof.
  intros c H.
  unfold structurally_covered in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [Nodes _].
  now apply Nat.eqb_eq.
Qed.

Theorem complete_certificate_has_exact_edges : forall c,
  structurally_covered c = true ->
  covered_edges c = expected_edges (fc_program c).
Proof.
  intros c H.
  unfold structurally_covered in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [_ Edges].
  now apply edge_list_equal_exact.
Qed.

Theorem complete_certificate_has_valid_targets : forall c,
  structurally_covered c = true ->
  targets_valid (fc_program c) = true.
Proof.
  intros c H.
  unfold structurally_covered in H.
  apply andb_true_iff in H as [_ Targets].
  exact Targets.
Qed.

Lemma enumerate_from_length : forall A index (xs : list A),
  length (enumerate_from index xs) = length xs.
Proof.
  intros A index xs. revert index. induction xs; intros; simpl; auto.
Qed.

Lemma enumerate_length : forall A (xs : list A),
  length (enumerate xs) = length xs.
Proof. intros. apply enumerate_from_length. Qed.

Theorem complete_certificate_edge_count : forall c,
  structurally_covered c = true ->
  length (fc_edges c) = length (expected_edges (fc_program c)).
Proof.
  intros c Covered.
  pose proof (complete_certificate_has_exact_edges c Covered) as Exact.
  unfold covered_edges in Exact.
  rewrite <- Exact.
  now rewrite length_map.
Qed.

Theorem complete_certificate_never_skips_an_edge : forall c n e,
  structurally_covered c = true ->
  In (n,e) (expected_edges (fc_program c)) ->
  In (n,e) (covered_edges c).
Proof.
  intros c n e Covered InExpected.
  rewrite (complete_certificate_has_exact_edges c Covered).
  exact InExpected.
Qed.

Theorem complete_certificate_never_adds_an_edge : forall c n e,
  structurally_covered c = true ->
  In (n,e) (covered_edges c) ->
  In (n,e) (expected_edges (fc_program c)).
Proof.
  intros c n e Covered InCovered.
  rewrite <- (complete_certificate_has_exact_edges c Covered).
  exact InCovered.
Qed.

(* The empty certificate is not allowed to name a nonempty program as covered:
   one of its two independent shape checks must fail. *)
Theorem no_missing_node_proof : forall c,
  (length (fc_nodes c) < length (fn_nodes (fc_program c)))%nat ->
  structurally_covered c = false.
Proof.
  intros c Missing.
  unfold structurally_covered.
  destruct (Nat.eqb (length (fc_nodes c)) (length (fn_nodes (fc_program c)))) eqn:E;
    [apply Nat.eqb_eq in E; lia|reflexivity].
Qed.

Theorem no_extra_node_proof : forall c,
  (length (fn_nodes (fc_program c)) < length (fc_nodes c))%nat ->
  structurally_covered c = false.
Proof.
  intros c Extra.
  unfold structurally_covered.
  destruct (Nat.eqb (length (fc_nodes c)) (length (fn_nodes (fc_program c)))) eqn:E;
    [apply Nat.eqb_eq in E; lia|reflexivity].
Qed.
