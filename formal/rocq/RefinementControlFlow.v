(* Structural control-flow translation validation. This is metadata over a
   real AST/IR graph, not an execution IR. Labels must distinguish normal,
   branch, call, return and exceptional edges in a concrete instantiation.
   Structural path validation alone never proves semantic correspondence. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import RefinementTrace RefinementTranslation.
Import ListNotations.
Module CFGRefinement.
Record edge (Node Label : Type) := {
  source_node : Node;
  edge_label : Label;
  destination_node : Node
}.
Arguments source_node {Node Label} _.
Arguments edge_label {Node Label} _.
Arguments destination_node {Node Label} _.
Section Walk.
Context {Node Label : Type}.
Variable node_eqb : Node -> Node -> bool.
Variable edge_eqb : edge Node Label -> edge Node Label -> bool.
Hypothesis node_eqb_exact : forall a b, node_eqb a b = true <-> a = b.
Hypothesis edge_eqb_exact : forall a b, edge_eqb a b = true <-> a = b.
Variable graph : list (edge Node Label).
Definition has_edge e := existsb (edge_eqb e) graph.
Lemma has_edge_exact : forall e, has_edge e = true <-> In e graph.
Proof.
  intro e. unfold has_edge. rewrite existsb_exists. split.
  - intros [f [J E]]. apply edge_eqb_exact in E. now subst f.
  - intro J. exists e. split; [exact J|apply edge_eqb_exact; reflexivity].
Qed.
Inductive walk : Node -> list (edge Node Label) -> Node -> Prop :=
| walk_empty : forall n, walk n [] n
| walk_next : forall e rest n,
    In e graph -> walk (destination_node e) rest n -> walk (source_node e) (e::rest) n.
Fixpoint check_walk start path dest :=
  match path with
  | [] => node_eqb start dest
  | e::rest => node_eqb start (source_node e) && has_edge e &&
      check_walk (destination_node e) rest dest
  end.
Theorem check_walk_exact : forall path start dest,
  check_walk start path dest = true <-> walk start path dest.
Proof.
  induction path as [|e rest IH]; intros start dest; cbn [check_walk].
  - rewrite node_eqb_exact. split; [intro E; subst; constructor|intro H; now inversion H].
  - repeat rewrite andb_true_iff. rewrite node_eqb_exact, has_edge_exact, IH.
    split.
    + intros [[E J] R]. subst start. constructor; assumption.
    + intro W. inversion W; subst. auto.
Qed.
Theorem walk_append : forall a path b,
  walk a path b -> forall rest c, walk b rest c -> walk a (path ++ rest) c.
Proof.
  intros a path b H. induction H as [n|e path n J R IH]; intros rest c T.
  - exact T.
  - cbn. constructor; [exact J|now apply IH].
Qed.
End Walk.

Section Translation.
Context {Src Target SLabel TLabel : Type}.
Variable src_graph : list (edge Src SLabel).
Variable dst_graph : list (edge Target TLabel).
Variable target_node_eqb : Target -> Target -> bool.
Variable target_edge_eqb : edge Target TLabel -> edge Target TLabel -> bool.
Hypothesis target_node_eqb_exact : forall a b, target_node_eqb a b = true <-> a = b.
Hypothesis target_edge_eqb_exact : forall a b, target_edge_eqb a b = true <-> a = b.
Variable lower_node : Src -> option Target.
Variable lower_edge : edge Src SLabel -> option (list (edge Target TLabel)).
Definition edge_valid e :=
  match lower_node (source_node e), lower_node (destination_node e), lower_edge e with
  | Some a, Some b, Some path => check_walk target_node_eqb target_edge_eqb dst_graph a path b
  | _,_,_ => false
  end.
Definition cfg_valid := forallb edge_valid src_graph.
Theorem cfg_valid_edges : cfg_valid = true -> forall e, In e src_graph ->
  exists a b path, lower_node (source_node e) = Some a /\
    lower_node (destination_node e) = Some b /\ lower_edge e = Some path /\ walk dst_graph a path b.
Proof.
  intros H e J. unfold cfg_valid in H. rewrite forallb_forall in H.
  specialize (H e J). unfold edge_valid in H.
  destruct (lower_node (source_node e)) as [a|] eqn:A; [|discriminate].
  destruct (lower_node (destination_node e)) as [b|] eqn:B; [|discriminate].
  destruct (lower_edge e) as [path|] eqn:P; [|discriminate].
  exists a,b,path. repeat split; try reflexivity.
  apply (proj1 (check_walk_exact target_node_eqb target_edge_eqb
    target_node_eqb_exact target_edge_eqb_exact dst_graph path a b)). exact H.
Qed.
Theorem cfg_missing_edge_rejected : forall e, In e src_graph -> lower_edge e = None -> cfg_valid = false.
Proof.
  intros e J N. destruct cfg_valid eqn:E; [|reflexivity].
  destruct (cfg_valid_edges E e J) as [a [b [path [_ [_ [P _]]]]]]. congruence.
Qed.

(* Path preservation extends from individual edges to an arbitrary source
   control-flow path. This includes cycles and repeated edges. It does NOT
   prove the branch condition, call effects, or the absence of target-only
   behavior. Those are independent semantic refinement obligations. *)
Theorem cfg_walk_preservation : cfg_valid = true -> forall a path b,
  walk src_graph a path b -> forall x y, lower_node a = Some x -> lower_node b = Some y ->
  exists lowered, walk dst_graph x lowered y.
Proof.
  intros V a path b W. induction W as [n|e path n J R IH]; intros x y X Y.
  - assert (x = y) by congruence. subst y. exists []. constructor.
  - destruct (cfg_valid_edges V e J) as [p [q [ep [P [Q [L EW]]]]]].
    assert (p = x) by congruence. subst p.
    destruct (IH q y Q Y) as [rest RW]. exists (ep ++ rest). eapply walk_append; eauto.
Qed.
End Translation.
End CFGRefinement.
