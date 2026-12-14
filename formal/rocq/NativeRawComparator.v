(* The native Term variants carry vectors even for projection and element.
   Compare them before decoding, as compare_lists actually does. This models
   field values (not C++ variant storage or possibly invalid type tags). *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize CheckedSubstitution NativeRawSubstitution NativeComparatorLaws.
Import ListNotations.
Definition raw_rank (t : raw_term) : nat :=
  match t with RawVar _ => 0 | RawLit _ _ _ => 1 | RawCall _ _ => 2
  | RawPrim _ _ _ _ => 3 | RawProj _ _ _ => 4 | RawElem _ _ => 5
  | RawFLit _ _ => 6 | RawFPrim _ _ _ => 7 end%nat.
Fixpoint raw_tcmp (a b : raw_term) {struct a} : comparison :=
  let fix go (xs ys : list raw_term) {struct xs} : comparison :=
    match xs,ys with [] , [] => Eq | [],_ => Lt | _,[] => Gt
    | x::rest,y::tail => lex (raw_tcmp x y) (go rest tail) end in
  match a,b with
  | RawVar i, RawVar j => Nat.compare i j
  | RawLit w s v, RawLit w' s' v' => lex (Nat.compare w w') (lex (bcmp s s') (Z.compare v v'))
  | RawCall d ts, RawCall d' ts' => lex (Nat.compare d d') (go ts ts')
  | RawPrim o w s ts, RawPrim o' w' s' ts' => lex (Nat.compare (op_rank o) (op_rank o'))
      (lex (Nat.compare w w') (lex (bcmp s s') (go ts ts')))
  | RawProj D i ts, RawProj D' i' ts' => lex (type_order_cmp D D') (lex (Nat.compare i i') (go ts ts'))
  | RawElem D ts, RawElem D' ts' => lex (type_order_cmp D D') (go ts ts')
  | RawFLit F bits, RawFLit F' bits' => lex (Nat.compare (fmt_rank F) (fmt_rank F')) (Z.compare bits bits')
  | RawFPrim o T ts, RawFPrim o' T' ts' => lex (Nat.compare (fop_rank o) (fop_rank o'))
      (lex (type_order_cmp T T') (go ts ts'))
  | _,_ => Nat.compare (raw_rank a) (raw_rank b)
  end.
Lemma raw_encode_rank : forall t, raw_rank (encode_term t) = rank t.
Proof. destruct t; reflexivity. Qed.
Lemma lex_right_eq : forall c, lex c Eq = c.
Proof. destruct c; reflexivity. Qed.
Lemma raw_vector_cmp_encode : forall xs ys,
  Forall (fun t => forall u, raw_tcmp (encode_term t) (encode_term u) = tcmp t u) xs ->
  vector_cmp raw_tcmp (map encode_term xs) (map encode_term ys) = vector_cmp tcmp xs ys.
Proof.
  intros xs ys H. revert ys. induction H as [|x xs X Xs IH]; intros [|y ys];
    cbn [vector_cmp map]; try reflexivity. now rewrite X,IH.
Qed.
Theorem raw_compare_encoded : forall a b, raw_tcmp (encode_term a) (encode_term b) = tcmp a b.
Proof.
  induction a as [i|w s v|d ts H|o w s ts H|D i u Hu|D u v Hu Hv|F bits|o T ts H] using term_ind';
    destruct b; cbn [encode_term raw_tcmp tcmp rank raw_rank]; try reflexivity.
  - f_equal. apply raw_vector_cmp_encode. exact H.
  - repeat f_equal. apply raw_vector_cmp_encode. exact H.
  - rewrite Hu, lex_right_eq. reflexivity.
  - rewrite Hu,Hv, lex_right_eq. reflexivity.
  - repeat f_equal. apply raw_vector_cmp_encode. exact H.
Qed.

(* Decoding is a partial inverse in both directions. An accepted projection
   has exactly one child; an accepted element exactly two. This avoids an
   assumed well-formed-vector correspondence when using raw comparisons. *)
Section RawInduction.
Variable P : raw_term -> Prop.
Hypothesis HVar : forall i, P (RawVar i).
Hypothesis HLit : forall w s v, P (RawLit w s v).
Hypothesis HCall : forall d ts, Forall P ts -> P (RawCall d ts).
Hypothesis HPrim : forall o w s ts, Forall P ts -> P (RawPrim o w s ts).
Hypothesis HProj : forall D i ts, Forall P ts -> P (RawProj D i ts).
Hypothesis HElem : forall D ts, Forall P ts -> P (RawElem D ts).
Hypothesis HFLit : forall F b, P (RawFLit F b).
Hypothesis HFPrim : forall o T ts, Forall P ts -> P (RawFPrim o T ts).
Fixpoint raw_term_ind' (t : raw_term) : P t :=
  let fix go (ts : list raw_term) : Forall P ts :=
    match ts with [] => @Forall_nil raw_term P
    | x::rest => @Forall_cons raw_term P x rest (raw_term_ind' x) (go rest) end in
  match t with
  | RawVar i => HVar i | RawLit w s v => HLit w s v
  | RawCall d ts => HCall d ts (go ts)
  | RawPrim o w s ts => HPrim o w s ts (go ts)
  | RawProj D i ts => HProj D i ts (go ts)
  | RawElem D ts => HElem D ts (go ts)
  | RawFLit F b => HFLit F b | RawFPrim o T ts => HFPrim o T ts (go ts)
  end.
End RawInduction.
Lemma raw_decode_rows_inverse : forall ts us,
  Forall (fun t => forall u, decode_term t = Some u -> encode_term u = t) ts ->
  collect (map decode_term ts) = Some us -> map encode_term us = ts.
Proof.
  intros ts us H. revert us. induction H as [|t ts T Ts IH]; intros us E; cbn [map collect] in E.
  - inversion E. reflexivity.
  - destruct (decode_term t) as [u|] eqn:D; [|discriminate].
    destruct (collect (map decode_term ts)) as [vs|] eqn:C; [|discriminate].
    inversion E; subst us. cbn [map]. rewrite (T u eq_refl), (IH vs eq_refl). reflexivity.
Qed.
Theorem raw_decode_inverse : forall r t, decode_term r = Some t -> encode_term t = r.
Proof.
  apply (raw_term_ind' (fun r => forall t, decode_term r = Some t -> encode_term t = r)).
  - intros i t E. inversion E. reflexivity.
  - intros w s z t E. inversion E. reflexivity.
  - intros d ts H t E. cbn [decode_term lift1] in E.
    destruct (collect (map decode_term ts)) as [us|] eqn:C; [|discriminate].
    inversion E; subst t. cbn [encode_term]. f_equal. eapply raw_decode_rows_inverse; eauto.
  - intros o w s ts H t E. cbn [decode_term lift1] in E.
    destruct (collect (map decode_term ts)) as [us|] eqn:C; [|discriminate].
    inversion E; subst t. cbn [encode_term]. f_equal. eapply raw_decode_rows_inverse; eauto.
  - intros D i ts H t E. destruct ts as [|u [|v rest]];
      cbn [decode_term lift1] in E; try discriminate.
    pose proof (Forall_inv H) as U.
    destruct (decode_term u) as [x|] eqn:C; [|discriminate].
    inversion E; subst t. cbn [encode_term]. assert (R : encode_term x = u) by (apply U; auto).
    now rewrite R.
  - intros D ts H t E. destruct ts as [|u [|v [|w rest]]];
      cbn [decode_term lift2] in E; try discriminate.
    pose proof (Forall_inv H) as U. pose proof (Forall_inv (Forall_inv_tail H)) as V.
    destruct (decode_term u) as [x|] eqn:C, (decode_term v) as [y|] eqn:F; try discriminate.
    inversion E; subst t. cbn [encode_term].
    assert (R : encode_term x = u) by (apply U; auto).
    assert (S : encode_term y = v) by (apply V; auto). now rewrite R,S.
  - intros F b t E. inversion E. reflexivity.
  - intros o T ts H t E. cbn [decode_term lift1] in E.
    destruct (collect (map decode_term ts)) as [us|] eqn:C; [|discriminate].
    inversion E; subst t. cbn [encode_term]. f_equal. eapply raw_decode_rows_inverse; eauto.
Qed.
Theorem raw_compare_decoded : forall x y a b,
  decode_term x = Some a -> decode_term y = Some b -> raw_tcmp x y = tcmp a b.
Proof.
  intros x y a b A B. rewrite <- (raw_decode_inverse x a A), <- (raw_decode_inverse y b B).
  apply raw_compare_encoded.
Qed.
Theorem raw_compare_eq_decoded : forall x y a b,
  decode_term x = Some a -> decode_term y = Some b -> (raw_tcmp x y = Eq <-> x=y).
Proof.
  intros x y a b A B. rewrite (raw_compare_decoded x y a b A B), term_comparison_eq.
  split.
  - intros ->. pose proof (raw_decode_inverse x b A). pose proof (raw_decode_inverse y b B). congruence.
  - intros ->. congruence.
Qed.
Example malformed_projection_vector_not_collapsed :
  raw_tcmp (RawProj (TInt 8 true) 0 [RawVar 0]) (RawProj (TInt 8 true) 0 [RawVar 0;RawVar 1]) = Lt.
Proof. reflexivity. Qed.
