From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
Import ListNotations.
Local Open Scope Z_scope.

(* Numbers are local to the reconstructed heap. Cell zero holds the
   table object. A non-null pointer outside the inventory decodes to
   Some 0, distinct from both a null link and any valid node. *)
Fixpoint output_cell (ps : list Z) (p : Z) : nat :=
  match ps with
  | [] => 0%nat
  | q :: rest => if p =? q then S (length rest) else output_cell rest p
  end.

Fixpoint output_address (ps : list Z) (i : nat) : Z :=
  match ps with
  | [] => 0
  | q :: rest => if Nat.eqb i (S (length rest)) then q else output_address rest i
  end.

Definition output_id (ps : list Z) i := (0 < i <= length ps)%nat.
Definition output_link ps p := if p =? 0 then None else Some (output_cell ps p).
Definition link_address ps (up : option nat) :=
  match up with None => 0 | Some i => output_address ps i end.
Definition parent_id ps (up : option nat) :=
  match up with None => True | Some i => output_id ps i end.

Lemma cell_in_range : forall ps p, (output_cell ps p <= length ps)%nat.
Proof.
  induction ps as [|q ps IH];intros p;[reflexivity|].
  cbn [output_cell length]. destruct (p =? q);[reflexivity|]. specialize (IH p). lia.
Qed.

Lemma cell_address : forall ps p, output_cell ps p <> 0%nat ->
  output_address ps (output_cell ps p) = p.
Proof.
  induction ps as [|q ps IH];intros p;[intros H;contradiction|].
  cbn [output_cell output_address]. destruct (Z.eqb_spec p q) as [->|Ne].
  - now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb_spec (output_cell ps p) (S (length ps)));[pose proof (cell_in_range ps p);lia|].
    exact (IH p).
Qed.

Lemma address_member : forall ps i, output_id ps i -> In (output_address ps i) ps.
Proof.
  induction ps as [|q ps IH];intros i H;unfold output_id in H;cbn [length] in H;[lia|].
  cbn [output_address]. destruct (Nat.eqb_spec i (S (length ps))).
  - now left.
  - right. apply IH. unfold output_id. lia.
Qed.

Lemma address_cell : forall ps i, NoDup ps -> output_id ps i ->
  output_cell ps (output_address ps i) = i.
Proof.
  induction ps as [|q ps IH];intros i Distinct H;unfold output_id in H;cbn [length] in H;[lia|].
  inversion Distinct as [|? ? Fresh Rest];subst.
  cbn [output_address output_cell]. destruct (Nat.eqb_spec i (S (length ps))) as [->|Smaller].
  - now rewrite Z.eqb_refl.
  - assert (Id : output_id ps i) by (unfold output_id;lia).
    destruct (Z.eqb_spec (output_address ps i) q) as [Same|Ne].
    + exfalso. apply Fresh. rewrite <- Same. exact (address_member _ _ Id).
    + exact (IH i Rest Id).
Qed.

Lemma output_address_injective : forall ps i j, NoDup ps -> output_id ps i -> output_id ps j ->
  output_address ps i = output_address ps j -> i = j.
Proof.
  intros * D I J Eq. rewrite <- (address_cell _ _ D I), <- (address_cell _ _ D J). now rewrite Eq.
Qed.

Theorem decoded_link_exact : forall ps up p, NoDup ps -> ~ In 0 ps -> parent_id ps up ->
  (output_link ps p = up <-> p = link_address ps up).
Proof.
  intros ps [i|] p D Nonzero Parent;cbn [link_address parent_id] in *;unfold output_link.
  - pose proof (address_member _ _ Parent) as Member.
    destruct (Z.eqb_spec p 0) as [->|NZ].
    + split;[discriminate|intros Eq;exfalso;apply Nonzero;now rewrite Eq].
    + split.
      * intros Eq. injection Eq as <-. symmetry. apply cell_address. unfold output_id in Parent. lia.
      * intros ->. now rewrite (address_cell _ _ D Parent).
  - destruct (Z.eqb_spec p 0);split;congruence.
Qed.
