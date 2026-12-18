(* SPEC: ERASE-002, ERASE-003, ERASE-011, ERASE-016 to ERASE-018.
   Read the source in syntax order. There is no plan, set of masks or
   precomputed output here. A proof occupies space, a path claim leaves
   the final token, and a runtime declaration retains its entire extent
   until its meaning is interpreted. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From CppL Require Import CompilationErasure ErasureUnit ErasureSource ErasurePreservation.
Import ListNotations CompilationErasure ErasureSource ErasurePreservation.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module ErasureLayout.

Definition silent s k :=
  match k with
  | Annotation G.Contradiction => Nat.pred (size s)
  | Annotation _ => size s
  | Runtime _ => 0
  end.
Fixpoint layout ds pos n (xs : list byte) :=
  match xs with
  | [] => []
  | x::rest =>
    (if Nat.eqb n 0 || in_spans ds pos || N.eqb x 10%N then x else 32%N) ::
      layout ds (S pos) (Nat.pred n) rest
  end.
Fixpoint read_syntax ds pos xs nodes :=
  match nodes with
  | [] => xs
  | (s,k)::rest =>
    let gap := start s - pos in
    firstn gap xs ++
    layout ds (start s) (silent s k) (firstn (size s) (skipn gap xs)) ++
    read_syntax ds (finish s) (skipn (gap + size s) xs) rest
  end.

Lemma silent_bound : forall s k, silent s k <= size s.
Proof. intros s [[]|d]; cbn [silent]; lia. Qed.

Lemma head_coverage : forall s k rest i,
  in_spans (annotations ((s,k)::rest)) i =
    ((start s <=? i) && (i <? start s + silent s k) || in_spans (annotations rest) i).
Proof.
  intros s [[]|d] rest i; try reflexivity.
  cbn [annotations silent]. rewrite Nat.add_0_r.
  destruct (start s <=? i) eqn:E; [|reflexivity].
  apply Nat.leb_le in E. rewrite (proj2 (Nat.ltb_ge _ _) E). reflexivity.
Qed.

Lemma preceding : forall nodes pos i, ordered_from pos (map fst nodes) = true ->
  i < pos -> in_spans (annotations nodes) i = false.
Proof.
  induction nodes as [|[s k] rest IH]; intros pos i E L; [reflexivity|].
  cbn [map fst ordered_from] in E. apply andb_true_iff in E as [A B].
  apply Nat.leb_le in A. rewrite head_coverage,(proj2 (Nat.leb_gt _ _)) by lia.
  apply (IH _ _ B). unfold finish. lia.
Qed.

Lemma layout_zero : forall ds xs pos, layout ds pos 0 xs = xs.
Proof.
  intros ds xs. induction xs as [|x xs IH]; intro pos; [reflexivity|].
  cbn [layout Nat.pred Nat.eqb orb]. now rewrite IH.
Qed.

Lemma layout_interval : forall es ds xs pos n,
  (forall i, i < length xs -> in_spans es (pos+i) = (i <? n)) ->
  erase_segment es ds pos xs = layout ds pos n xs.
Proof.
  intros es ds xs. induction xs as [|x xs IH]; intros pos n H; [reflexivity|].
  cbn [erase_segment layout]. f_equal.
  - specialize (H 0 ltac:(cbn; lia)). rewrite Nat.add_0_r in H.
    unfold erase_byte. rewrite H. destruct n, (in_spans ds pos), (N.eqb x 10%N); reflexivity.
  - apply IH. intros i I. specialize (H (S i) ltac:(cbn; lia)).
    replace (S pos + i) with (pos + S i) by lia. rewrite H. destruct n; reflexivity.
Qed.

Lemma beyond : forall s k rest ds xs pos, finish s <= pos ->
  erase_segment (annotations ((s,k)::rest)) ds pos xs =
  erase_segment (annotations rest) ds pos xs.
Proof.
  intros s k rest ds xs. induction xs as [|x xs IH]; intros pos H; [reflexivity|].
  cbn [erase_segment]. rewrite IH by lia. unfold erase_byte. rewrite head_coverage.
  assert (F : (pos <? start s + silent s k) = false).
  { apply Nat.ltb_ge. pose proof (silent_bound s k). unfold finish in H. lia. }
  now rewrite F,andb_false_r.
Qed.

(* This is what justifies a set of deletion intervals as an implementation
   of the source reader, even when two annotations are adjacent. *)
Theorem syntax_layout : forall nodes ds pos xs,
  ordered_from pos (map fst nodes) = true ->
  read_syntax ds pos xs nodes = erase_segment (annotations nodes) ds pos xs.
Proof.
  induction nodes as [|[s k] rest IH]; intros ds pos xs Order.
  - symmetry. rewrite (layout_interval _ _ _ _ 0); [apply layout_zero|].
    intros i _. destruct i; reflexivity.
  - cbn [map fst ordered_from] in Order. apply andb_true_iff in Order as [A B].
    apply Nat.leb_le in A. cbn [read_syntax].
    set (gap := start s - pos).
    assert (At : pos + gap = start s) by (unfold gap; lia).
    rewrite <- (firstn_skipn gap (erase_segment _ _ _ _)) at 1.
    rewrite mask_prefix,mask_suffix,At. f_equal.
    + rewrite (layout_interval _ _ _ _ 0); [symmetry; apply layout_zero|].
      intros i I. rewrite length_firstn in I. rewrite (proj2 (Nat.ltb_ge i 0)) by lia.
      rewrite head_coverage, (proj2 (Nat.leb_gt _ _)) by lia.
      apply (preceding rest _ _ B). unfold finish. lia.
    + rewrite <- (firstn_skipn (size s) (erase_segment _ _ _ _)) at 1.
      rewrite mask_prefix,mask_suffix. f_equal.
      * symmetry. apply layout_interval. intros i I. rewrite length_firstn in I.
        rewrite head_coverage,(preceding rest _ _ B) by (unfold finish; lia).
        rewrite orb_false_r,(proj2 (Nat.leb_le _ _)) by lia.
        cbn [andb]. destruct (i <? silent s k) eqn:E.
        -- apply Nat.ltb_lt in E. apply Nat.ltb_lt. lia.
        -- apply Nat.ltb_ge in E. apply Nat.ltb_ge. lia.
      * rewrite skipn_skipn. rewrite beyond by (unfold finish; lia).
        replace (size s + gap) with (gap + size s) by lia. now apply IH.
Qed.
Definition ordered_syntax u := ordered_from 0 (map fst (syntax u)) = true.

Lemma read_program_order : forall path d u,
  read_program path d = Some u -> ordered_syntax u.
Proof.
  intros path d u H. unfold read_program,RefinementWire.RefinementWire.bind in H.
  repeat match type of H with
  | (match ?x with _ => _ end) = Some _ => destruct x eqn:?; try discriminate
  end.
  inversion H; subst. unfold ordered_syntax. cbn [syntax].
  match goal with
  | E : (_ && _) = true |- _ => apply andb_true_iff in E as [A _]; exact A
  end.
Qed.
End ErasureLayout.
