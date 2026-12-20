(* Layout offsets increase past the complete value selected by an
   earlier sibling. The argument chooses the allocation sequence or
   the sequence of scalar observations. Rows also own their node. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxRepresentation NativeKernelMemoryImage NativeKernelInteriorLayout.
Import ListNotations.
Local Open Scope nat_scope.

Definition span (blocks : bool) (l : layout) :=
  if blocks then length (needs_at l) else length (fields_at l).

Lemma span_add : forall blocks a b,
  span blocks (combine_layout a b) = span blocks a + span blocks b.
Proof. intros [] a b; cbn [span combine_layout needs_at fields_at]; rewrite length_app; reflexivity. Qed.

Lemma span_reserve : forall blocks d a,
  span blocks (reserve d a) = (if blocks then 1 else 0) + span blocks a.
Proof. destruct blocks; reflexivity. Qed.

Lemma span_empty : forall blocks, span blocks empty_layout = 0.
Proof. destruct blocks; reflexivity. Qed.

Section Index.
Variables (under : sym -> ikind) (blocks : bool).
Definition width_at v := span blocks (layout_of under v).

Lemma inside_layout : forall v w pre, located under v w pre ->
  span blocks pre + width_at w <= width_at v.
Proof.
  intros * [[a A] [b B]]. unfold width_at. destruct blocks;
    cbn [span layout_of fields_at needs_at]; [rewrite B|rewrite A]; rewrite !length_app; lia.
Qed.

Lemma pair_width : forall x y, width_at (VPair x y) = width_at x + width_at y.
Proof.
  intros. unfold width_at. destruct blocks;
    cbn [span layout_of VPair fields_at needs_at stored scalar_fields]; rewrite !length_app; cbn; lia.
Qed.

Lemma field_order : forall fs f g x y, field_get f fs = Some x -> field_get g fs = Some y ->
  f = g \/
  span blocks (member_prefix under f fs) + width_at x <= span blocks (member_prefix under g fs) \/
  span blocks (member_prefix under g fs) + width_at y <= span blocks (member_prefix under f fs).
Proof.
  induction fs as [|[tag v] fs IH]; intros f g x y L H; [discriminate|].
  cbn [field_get member_prefix] in *. destruct (Pos.eqb f tag) eqn:F, (Pos.eqb g tag) eqn:G.
  - apply Pos.eqb_eq in F,G. now left; congruence.
  - injection L as <-. right; left. rewrite span_empty, span_add. unfold width_at. lia.
  - injection H as <-. right; right. rewrite span_empty, span_add. unfold width_at. lia.
  - rewrite !span_add. destruct (IH f g x y L H); [now left|right; lia].
Qed.

Lemma element_order : forall vs i j x y, nth_error vs i = Some x -> nth_error vs j = Some y ->
  i = j \/
  span blocks (elements_prefix under i vs) + width_at x <= span blocks (elements_prefix under j vs) \/
  span blocks (elements_prefix under j vs) + width_at y <= span blocks (elements_prefix under i vs).
Proof.
  induction vs as [|v vs IH]; intros [|i] [|j] x y L H; try discriminate; try (left; reflexivity).
  - injection L as <-. right; left. cbn [elements_prefix]. rewrite span_empty, span_add. unfold width_at. lia.
  - injection H as <-. right; right. cbn [elements_prefix]. rewrite span_empty, span_add. unfold width_at. lia.
  - cbn [elements_prefix]. rewrite !span_add. specialize (IH i j x y L H). lia.
Qed.

Lemma row_order : forall k t rows i j x y a b,
  nth_error rows i = Some (x,y) -> nth_error rows j = Some (a,b) ->
  i = j \/
  span blocks (rows_prefix under k t i rows) + width_at (VPair x y) <= span blocks (rows_prefix under k t j rows) \/
  span blocks (rows_prefix under k t j rows) + width_at (VPair a b) <= span blocks (rows_prefix under k t i rows).
Proof.
  intros k t rows. induction rows as [|[v w] rows IH]; intros [|i] [|j] x y a b L H;
    try discriminate; try (left; reflexivity).
  - injection L as <- <-. right; left. cbn [rows_prefix].
    rewrite !span_reserve, !span_add, span_empty, pair_width. unfold width_at. lia.
  - injection H as <- <-. right; right. cbn [rows_prefix].
    rewrite !span_reserve, !span_add, span_empty, pair_width. unfold width_at. lia.
  - cbn [rows_prefix]. rewrite !span_reserve, !span_add. specialize (IH i j x y a b L H). lia.
Qed.

Theorem step_order : forall s t v x y, step_get s v = Some x -> step_get t v = Some y ->
  s = t \/
  span blocks (step_prefix under s v) + width_at x <= span blocks (step_prefix under t v) \/
  span blocks (step_prefix under t v) + width_at y <= span blocks (step_prefix under s v).
Proof.
  intros s t v x y L H. destruct s; destruct v; try discriminate;
    destruct t; try discriminate; try (left; reflexivity).
  - destruct (field_order _ _ _ _ _ L H) as [->|A]; [now left|now right].
  - cbn [step_get] in L,H. destruct (Nat.eqb _ _) eqn:I in L; [|discriminate].
    destruct (Nat.eqb _ _) eqn:J in H; [|discriminate]. apply Nat.eqb_eq in I,J. left. congruence.
  - destruct (element_order _ _ _ _ _ L H) as [->|A]; [now left|].
    right. cbn [step_prefix]. rewrite !span_reserve. lia.
  - destruct good; discriminate.
  - destruct good; discriminate.
  - cbn [step_get] in L,H.
    destruct (nth_error rows i) as [[a b]|] eqn:A; [|discriminate].
    destruct (nth_error rows i0) as [[c d]|] eqn:B; [|discriminate].
    injection L as <-. injection H as <-. cbn [step_prefix fst snd].
    lazymatch goal with
    | |- _ \/ _ + _ <= span _ (rows_prefix _ ?k ?t _ _) \/ _ =>
        destruct (row_order k t _ _ _ _ _ _ _ A B) as [->|O]; [now left|now right]
    end.
Qed.
End Index.
