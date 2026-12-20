(* A linear expression contains no further expression. Resolve
   aliasing by the full path, even when both sets of rows are empty.
   Distinct expressions have separate scalar and allocation ranges. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelExpressionImage
  NativeKernelImageStorage NativeKernelMemoryImage NativeKernelBorrowedWindow
  NativeKernelInteriorLayout NativeKernelSiblingOrder NativeKernelPathOrder
  NativeKernelNestedCheck.
Import ListNotations.
Local Open Scope nat_scope.

Lemma path_descend : forall p q v w, path_get p v = Some w ->
  path_get (p ++ q) v = path_get q w.
Proof.
  induction p as [|s p IH]; intros q v w Path.
  - now injection Path as ->.
  - cbn [app path_get] in *. destruct (step_get s v); [eapply IH; exact Path|discriminate].
Qed.

Lemma no_integer_expression : forall p k z D y,
  path_get p (VInt k z) <> Some (enc_expression D y).
Proof. intros [|s p]; [discriminate|destruct s; discriminate]. Qed.

Lemma no_row_expression : forall p i z D y,
  path_get p (VPair (V_index i) (V_wide z)) <> Some (enc_expression D y).
Proof.
  intros [|s p] i z D y; [discriminate|]. destruct s; try discriminate.
  cbn [path_get step_get VPair field_get].
  destruct (Pos.eqb f s_first); [apply no_integer_expression|].
  destruct (Pos.eqb f s_second); [apply no_integer_expression|discriminate].
Qed.

Lemma no_map_expression : forall p R D y,
  path_get p (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms R)) <> Some (enc_expression D y).
Proof.
  intros [|s p] R D y; [discriminate|]. destruct s; try discriminate.
  cbn [path_get step_get]. unfold enc_terms. rewrite nth_error_map.
  destruct (nth_error R i) as [[j z]|]; [apply no_row_expression|discriminate].
Qed.

Lemma expression_terminal : forall p R x D y,
  path_get p (enc_expression R x) = Some (enc_expression D y) -> p = [].
Proof.
  intros [|s p] R x D y H; [reflexivity|]. destruct s; try discriminate.
  cbn [path_get step_get enc_expression field_get] in H.
  destruct (Pos.eqb f F_terms) in H; [exact (False_rect _ (no_map_expression _ _ _ _ H))|].
  destruct (Pos.eqb f F_constant) in H; [exact (False_rect _ (no_integer_expression _ _ _ _ _ H))|discriminate].
Qed.

Lemma expression_prefix : forall V p q R x D y tail,
  fetch V p = Some (enc_expression R x) -> fetch V q = Some (enc_expression D y) ->
  root p = root q -> path p = path q ++ tail -> path p = path q.
Proof.
  intros * L H Same Longer. unfold fetch in L,H. rewrite Same in L.
  destruct (lookup (root q) V) as [c|]; [|discriminate].
  destruct (current p c), (current q c); try discriminate.
  rewrite Longer, (path_descend _ _ _ _ H) in L.
  rewrite Longer, (expression_terminal _ _ _ _ _ L), app_nil_r. reflexivity.
Qed.

Theorem expression_intervals : forall under V p q R x l D y r,
  read_nested under V p = Some ((R,x),l) -> read_nested under V q = Some ((D,y),r) ->
  same_expression p q = false -> forall blocks,
  position blocks l + width_at under blocks (enc_expression R x) <= position blocks r \/
  position blocks r + width_at under blocks (enc_expression D y) <= position blocks l.
Proof.
  intros * L H Ne blocks.
  apply read_nested_exact in L as (Get & _ & A). apply read_nested_exact in H as (Get' & _ & B).
  eapply borrowed_order; [exact Get|exact Get'|exact A|exact B|].
  intros Same. assert (Diff : path p <> path q).
  { intros Eq. pose proof (proj2 (same_expression_exact _ _) (conj Same Eq)). congruence. }
  split; intros tail Longer; apply Diff.
  - eapply expression_prefix; eassumption.
  - symmetry. eapply expression_prefix; [exact Get'|exact Get|now symmetry|exact Longer].
Qed.

Theorem row_intervals : forall under V p q R x l D y r,
  read_nested under V p = Some ((R,x),l) -> read_nested under V q = Some ((D,y),r) ->
  same_expression p q = false ->
  snd l + length R <= snd r \/ snd r + length D <= snd l.
Proof.
  intros * L H Ne.
  pose proof (expression_intervals _ _ _ _ _ _ _ _ _ _ L H Ne true) as Both.
  cbn [position width_at span layout_of needs_at] in Both.
  now rewrite !expression_needs, !repeat_length in Both.
Qed.
