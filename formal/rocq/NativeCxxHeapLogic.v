(* Reasoning about NativeCxxHeap: cells, storage and the primitives of raw
   storage in weakest preconditions. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap.
Import ListNotations.
Local Open Scope exec_scope.

(* Every address once. *)
Definition unique (M : heap) : Prop := NoDup (map fst M).

Lemma lookup_cons_ne : forall a b c M, a <> b -> lookup a ((b, c) :: M) = lookup a M.
Proof. intros a b c M H. cbn. destruct (Nat.eqb_spec a b); [contradiction | reflexivity]. Qed.
Lemma lookup_cons_eq : forall a c M, lookup a ((a, c) :: M) = Some c.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma lookup_update_same : forall a c M d, lookup a M = Some d -> lookup a (update a c M) = Some c.
Proof.
  intros a c M. induction M as [|[b e] M IH]; intros d H; cbn in *; [discriminate|].
  destruct (Nat.eqb_spec a b) as [<-|N]; cbn; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec a b); [contradiction|]. eauto.
Qed.
Lemma lookup_update_other : forall a b c M, b <> a -> lookup b (update a c M) = lookup b M.
Proof.
  intros a b c M H. induction M as [|[d e] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a d) as [<-|N]; cbn.
  - destruct (Nat.eqb_spec b a); [contradiction | reflexivity].
  - destruct (Nat.eqb_spec b d); [reflexivity | exact IH].
Qed.
Lemma update_cons_ne : forall a b c d M, a <> b -> update a c ((b, d) :: M) = (b, d) :: update a c M.
Proof. intros. cbn. destruct (Nat.eqb_spec a b); [contradiction | reflexivity]. Qed.
Lemma update_app_old : forall a c M L d, lookup a M = Some d -> update a c (M ++ L) = update a c M ++ L.
Proof.
  intros a c M L. induction M as [|[b e] M IH]; intros d H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); cbn; [reflexivity|]. f_equal. eauto.
Qed.
Lemma lookup_app_old : forall a M L c, lookup a M = Some c -> lookup a (M ++ L) = Some c.
Proof.
  intros a M L. induction M as [|[b e] M IH]; intros c H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); [exact H | eauto].
Qed.
Lemma lookup_app_new : forall a M L, lookup a M = None -> lookup a (M ++ L) = lookup a L.
Proof.
  intros a M L. induction M as [|[b e] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a b); [discriminate | eauto].
Qed.
Lemma below_lookup : forall n M, below n M -> lookup n M = None.
Proof. intros n M B. destruct (lookup n M) eqn:E; [|reflexivity]. apply B in E. lia. Qed.
Lemma lookup_below : forall n M a c, below n M -> lookup a M = Some c -> a < n.
Proof. intros n M a c B H. exact (B a c H). Qed.
Lemma update_absent : forall a c M, lookup a M = None -> update a c M = M.
Proof.
  intros a c M. induction M as [|[b e] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a b); [discriminate|]. f_equal. eauto.
Qed.
Lemma below_update : forall n M a c, below n M -> below n (update a c M).
Proof.
  intros n M a c B b d H. destruct (lookup a M) eqn:E.
  - destruct (Nat.eq_dec b a) as [->|N]; [exact (B _ _ E)|].
    rewrite lookup_update_other in H by exact N. exact (B _ _ H).
  - rewrite update_absent in H by exact E. exact (B _ _ H).
Qed.
Lemma below_app : forall n M a c, below n M -> a < n -> below n (M ++ [(a, c)]).
Proof.
  intros n M a c B L b d H. destruct (lookup b M) eqn:E.
  - rewrite (lookup_app_old _ _ _ _ E) in H. injection H as <-. exact (B _ _ E).
  - rewrite lookup_app_new in H by exact E. cbn in H. destruct (Nat.eqb_spec b a); [lia | discriminate].
Qed.

Lemma remove_cell_lookup : forall a M c, lookup a M = Some c -> exists M', remove_cell a M = Some M'.
Proof.
  intros a M. induction M as [|[b e] M IH]; intros c H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); [exists M; reflexivity|]. destruct (IH c H) as [M' E]. rewrite E. exists ((b, e) :: M'). reflexivity.
Qed.
Lemma remove_cell_other : forall a b M M', remove_cell a M = Some M' -> b <> a -> lookup b M' = lookup b M.
Proof.
  intros a b M. induction M as [|[d e] M IH]; intros M' H N; cbn in *; [discriminate|].
  destruct (Nat.eqb_spec a d) as [<-|D].
  - injection H as <-. destruct (Nat.eqb_spec b a); [contradiction | reflexivity].
  - destruct (remove_cell a M) as [m|] eqn:R; [|discriminate]. injection H as <-. cbn.
    destruct (Nat.eqb b d); [reflexivity | eauto].
Qed.
Lemma remove_cell_gone : forall a M M', unique M -> remove_cell a M = Some M' -> lookup a M' = None.
Proof.
  intros a M. induction M as [|[d e] M IH]; intros M' U H; cbn in *; [discriminate|].
  inversion U as [|x l Nin U' Ex]; subst.
  destruct (Nat.eqb_spec a d) as [<-|D].
  - injection H as <-. destruct (lookup a M) eqn:L; [|reflexivity].
    exfalso. apply Nin. clear - L. induction M as [|[b f] M IH]; cbn in *; [discriminate|].
    destruct (Nat.eqb_spec a b) as [<-|]; [left; reflexivity | right; auto].
  - destruct (remove_cell a M) as [m|] eqn:R; [|discriminate]. injection H as <-. cbn.
    destruct (Nat.eqb_spec a d); [contradiction|]. eauto.
Qed.
Lemma remove_cell_cons_ne : forall a b c M, a <> b ->
  remove_cell a ((b, c) :: M) = option_map (cons (b, c)) (remove_cell a M).
Proof. intros. cbn. destruct (Nat.eqb_spec a b); [contradiction | reflexivity]. Qed.

(* Places in cells. *)
Lemma fetch_cell : forall M a g v, lookup a M = Some (Cell g v) -> fetch M (at_cell a) = Some v.
Proof. intros. unfold fetch. cbn. rewrite H. reflexivity. Qed.
Lemma fetch_field : forall M a g c fs f, lookup a M = Some (Cell g (VObj c fs)) ->
  fetch M (member (at_cell a) f) = field_get f fs.
Proof. intros. unfold fetch, member. cbn. rewrite H. cbn. destruct (field_get f fs); reflexivity. Qed.
Lemma fetch_slot : forall M b g t xs i, lookup b M = Some (Cell g (VVec t xs)) ->
  fetch M (slot b i) = nth_error xs i.
Proof. intros. unfold fetch, slot. cbn. rewrite H. cbn. destruct (nth_error xs i); reflexivity. Qed.
Lemma assign_cell : forall M a g v w, lookup a M = Some (Cell g v) ->
  assign false M (at_cell a) w = Some (update a (Cell g w) M).
Proof. intros. unfold assign. cbn. rewrite H. reflexivity. Qed.
Lemma assign_field : forall M a g c fs f w fs', lookup a M = Some (Cell g (VObj c fs)) ->
  field_set f w fs = Some fs' -> assign false M (member (at_cell a) f) w = Some (update a (Cell g (VObj c fs')) M).
Proof.
  intros M a g c fs f w fs' H F. unfold assign, member. cbn. rewrite H. cbn.
  destruct (field_get f fs) eqn:G.
  - cbn. rewrite F. reflexivity.
  - exfalso. clear - G F. revert fs' F. induction fs as [|[h x] fs IH]; intros fs' F; cbn in *; [discriminate|].
    destruct (Pos.eqb f h); [discriminate|]. destruct (field_set f w fs) eqn:E; [|discriminate]. eauto.
Qed.
Lemma assign_slot : forall M b g t xs i x xs', lookup b M = Some (Cell g (VVec t xs)) ->
  list_set i x xs = Some xs' -> assign false M (slot b i) x = Some (update b (Cell g (VVec t xs')) M).
Proof.
  intros M b g t xs i x xs' H L. unfold assign, slot. cbn. rewrite H. cbn.
  destruct (nth_error xs i) eqn:N.
  - cbn. rewrite L. reflexivity.
  - exfalso. clear - N L. revert i xs' N L. induction xs as [|y xs IH]; intros [|i] xs' N L; cbn in *; try discriminate.
    destruct (list_set i x xs) eqn:E; [|discriminate]. eauto.
Qed.

(* Lists of slots. *)
Lemma list_set_length : forall A i (x : A) l l', list_set i x l = Some l' -> List.length l' = List.length l.
Proof.
  intros A i x l. revert i. induction l as [|y l IH]; intros [|i] l' H; cbn in *; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (list_set i x l) eqn:E; [|discriminate]. injection H as <-. cbn. f_equal. eauto.
Qed.
Lemma list_set_app : forall A (l : list A) x y r, list_set (List.length l) x (l ++ y :: r) = Some (l ++ x :: r).
Proof. intros A l. induction l as [|z l IH]; intros; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma nth_error_app_at : forall A (l : list A) y r, nth_error (l ++ y :: r) (List.length l) = Some y.
Proof. intros. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

(* Control and primitives. *)
Lemma wp_located : forall A p (k : place -> exec A) Q E s, wp (k p) Q E s -> wp (located (RLoc p) k) Q E s.
Proof. intros. exact H. Qed.
Lemma wp_new_cell : forall v (Q : state -> nat -> Prop) E M n,
  Q (State (M ++ [(n, Cell 0 v)]) (S n)) n -> wp (new_cell v) Q E (State M n).
Proof. intros v Q E M n H. apply (wp_now _ _ (State (M ++ [(n, Cell 0 v)]) (S n)) n); [reflexivity | exact H]. Qed.
Lemma wp_free_cell : forall a M M' (Q : state -> unit -> Prop) E n,
  remove_cell a M = Some M' -> Q (State M' n) tt -> wp (free_cell a) Q E (State M n).
Proof. intros a M M' Q E n H H0. apply (wp_now _ _ (State M' n) tt); [intros d; unfold free_cell; cbn [memory next]; rewrite H; reflexivity | exact H0]. Qed.
Lemma wp_block_length : forall M b g t xs (Q : state -> nat -> Prop) E n,
  lookup b M = Some (Cell g (VVec t xs)) -> Q (State M n) (List.length xs) -> wp (block_length b) Q E (State M n).
Proof.
  intros. unfold block_length. apply wp_chain. eapply wp_peek; [cbn; eapply fetch_cell; eauto|]. apply wp_ret; exact H0.
Qed.
Lemma wp_offset : forall M b g t xs i z (Q : state -> value -> Prop) E n,
  lookup b M = Some (Cell g (VVec t xs)) -> (0 <= Z.of_nat i + z <= Z.of_nat (List.length xs))%Z ->
  Q (State M n) (VPtr (Some (slot b (Z.to_nat (Z.of_nat i + z))))) ->
  wp (offset (VPtr (Some (slot b i))) z) Q E (State M n).
Proof.
  intros. unfold offset, slot. apply wp_chain. eapply wp_block_length; [eauto|]. cbv zeta.
  replace ((0 <=? Z.of_nat i + z)%Z && (Z.of_nat i + z <=? Z.of_nat (List.length xs))%Z) with true; [apply wp_ret; exact H1|].
  symmetry. apply andb_true_intro. rewrite Z.leb_le, Z.leb_le. lia.
Qed.
Lemma wp_pointed_slot : forall M b g t xs i (Q : state -> place -> Prop) E n,
  lookup b M = Some (Cell g (VVec t xs)) -> i < List.length xs ->
  Q (State M n) (slot b i) -> wp (pointed (VPtr (Some (slot b i)))) Q E (State M n).
Proof.
  intros. unfold pointed, slot. apply wp_chain. eapply wp_block_length; [eauto|].
  replace (Nat.ltb i (List.length xs)) with true by (symmetry; apply Nat.ltb_lt; exact H0). apply wp_ret; exact H1.
Qed.
Lemma wp_pointed_place : forall q (Q : state -> place -> Prop) E s,
  match path q with [PIdx _] => version q <> None | _ => True end ->
  Q s q -> wp (pointed (VPtr (Some q))) Q E s.
Proof.
  intros [a v p] Q E s H K. unfold pointed. cbn in H.
  destruct v; [destruct p as [|[] [|]]; apply wp_ret; exact K|].
  destruct p as [|[] [|]]; try (apply wp_ret; exact K). contradiction.
Qed.

(* Copies of elements. *)
Definition copied (x : value) (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop)
    (M : heap) (n : nat) : Prop :=
  match copying x with
  | CopyOk => if owns_storage x then Q (State M (S n)) x /\ (forall e, only_allocation e -> E (State M (S n)) e)
              else Q (State M n) x
  | CopyEmptyBox => E (State M (S n)) InvalidBoxFailure /\ (forall e, only_allocation e -> E (State M (S n)) e)
  | CopyMoved => False
  end.
Lemma wp_copy_any : forall refuse x Q E M n, copied x Q E M n -> wp (copy refuse x) Q E (State M n).
Proof.
  intros refuse x Q E M n H. unfold copy, copied in *. destruct (copying x); try contradiction.
  - destruct (owns_storage x); [|apply wp_ret; exact H]. destruct H. apply wp_chain, wp_acquire; [apply wp_ret|]; assumption.
  - destruct H. apply wp_chain, wp_acquire; [apply wp_raise|]; assumption.
Qed.
(* An element value of type t: converting it changes nothing. *)
Definition settled (layout : sym -> option (list (sym * rty * option value))) (t : rty) (x : value) : Prop :=
  t <> RSpan /\ (proper x = true /\ node_of x = None) /\ match x with VInit _ => False | _ => coerce layout conversion_depth t x = Some x end.
(* Elements and keys own no node of a tree themselves, so nothing runs where
   one of them is destroyed. *)
Lemma settled_plain : forall layout t x, settled layout t x -> node_of x = None.
Proof. intros layout t x H. apply H. Qed.
Lemma wp_deleting_plain : forall v (Q : state -> unit -> Prop) E s, node_of v = None -> Q s tt -> wp (deleting v) Q E s.
Proof. intros v Q E s H K. apply (wp_now _ _ s tt); [intros [|d]; unfold deleting; cbn; rewrite H; reflexivity | exact K]. Qed.
(* Where m throws, what was built before is destroyed first. *)
Lemma wp_unwinding : forall A last (m : exec A) Q E s,
  wp m Q (fun t e => wp last (fun u _ => E u e) (fun _ _ => False) t) s -> wp (unwinding last m) Q E s.
Proof.
  intros A last m Q E s [o [[n R] H]]. destruct o as [t x|t e| |]; try contradiction.
  - exists (Returned t x). split; [|exact H]. exists n. intros d L. unfold unwinding. rewrite R by lia. reflexivity.
  - destruct H as [[u [] | u e' | | ] [[n' R'] H]]; try contradiction.
    exists (Raised u e). split; [|exact H]. exists (Nat.max n n'). intros d L. unfold unwinding. rewrite R, R' by lia. reflexivity.
Qed.
Lemma initialize_settled : forall refuse layout t x, settled layout t x -> initialize refuse layout t x = ret x.
Proof.
  intros refuse layout t x [_ [_ H]]. destruct x; try contradiction;
    unfold initialize; destruct t; try (rewrite H; reflexivity).
Qed.
Lemma into_plain : forall refuse layout t r, t <> RSpan ->
  into refuse layout t r = (v <- obtain refuse r ; initialize refuse layout t v).
Proof. intros refuse layout t r H. destruct t; try reflexivity. contradiction. Qed.
Lemma copied_mono : forall x (Q Q' : state -> value -> Prop) E M n,
  (forall s, Q s x -> Q' s x) -> copied x Q E M n -> copied x Q' E M n.
Proof.
  intros x Q Q' E M n H C. unfold copied in *. destruct (copying x); auto.
  destruct (owns_storage x); [destruct C; split|]; auto.
Qed.
Lemma wp_into_copy : forall refuse layout t q x Q E M n,
  fetch M q = Some x -> settled layout t x -> copied x Q E M n ->
  wp (into refuse layout t (RLoc q)) Q E (State M n).
Proof.
  intros refuse layout t q x Q E M n F [Ts [[Px Nx] Cx]] C. rewrite into_plain by exact Ts. apply wp_chain.
  unfold obtain. apply wp_chain. eapply wp_load; [exact F | exact Px |].
  apply wp_copy_any. eapply copied_mono; [|exact C]. intros s H.
  rewrite initialize_settled by (repeat split; assumption). (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H]).
Qed.
Lemma wp_into_value : forall refuse layout t x (Q : state -> value -> Prop) E s,
  settled layout t x -> Q s x -> wp (into refuse layout t (RVal x)) Q E s.
Proof.
  intros refuse layout t x Q E s S H. destruct S as [Ts [[Px Nx] Cx]]. rewrite into_plain by exact Ts.
  apply wp_chain_ret. rewrite initialize_settled by (repeat split; assumption). (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H]).
Qed.
Lemma wp_into_move : forall refuse layout t q x (Q : state -> value -> Prop) E M n,
  fetch M q = Some x -> settled layout t x ->
  (if is_scalar x then Q (State M n) x else exists M', assign false M q (moved_from x) = Some M' /\ Q (State M' n) x) ->
  wp (into refuse layout t (RMove q)) Q E (State M n).
Proof.
  intros refuse layout t q x Q E M n F [Ts [[Px Nx] Cx]] H. rewrite into_plain by exact Ts. apply wp_chain.
  unfold obtain. apply wp_chain. eapply wp_load; [exact F | exact Px |].
  destruct (is_scalar x).
  - apply wp_ret. rewrite initialize_settled by (repeat split; assumption). (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H]).
  - destruct H as [M' [A HQ]]. apply wp_chain. eapply wp_store; [exact A|].
    apply wp_ret. rewrite initialize_settled by (repeat split; assumption). (first [exact HQ | apply wp_ret; exact HQ | apply wp_raise; exact HQ]).
Qed.

(* Sizes. *)
Definition word (n : nat) : Prop := (Z.of_nat n < 2 ^ 64)%Z.
Lemma in_kind_size : forall n, word n -> in_kind (KU 64) (Z.of_nat n) = true.
Proof. intros n H. apply in_range. cbn [lowest highest]. unfold word in H. lia. Qed.
Lemma word_le : forall m n, word n -> m <= n -> word m.
Proof. unfold word. intros. lia. Qed.
Lemma both_sizes : both (KU 64) (KU 64) = Some (KU 64).
Proof. reflexivity. Qed.
Lemma both_size_int : both (KU 64) (KI 32) = Some (KU 64).
Proof. reflexivity. Qed.
Lemma wp_compare_sizes : forall refuse op a b r (Q : state -> value -> Prop) E s,
  word a -> word b -> comparison_result op (Z.of_nat a) (Z.of_nat b) = Some r -> Q s (VBool r) ->
  wp (binary refuse op (VSize a) (VSize b)) Q E s.
Proof.
  intros. eapply wp_compare_ints; [exact both_sizes | apply in_kind_size; auto | apply in_kind_size; auto | eauto | auto].
Qed.
Lemma wp_compare_size_int : forall refuse op a z r (Q : state -> value -> Prop) E s,
  word a -> (0 <= z < 2 ^ 31)%Z -> comparison_result op (Z.of_nat a) z = Some r -> Q s (VBool r) ->
  wp (binary refuse op (VSize a) (VInt (KI 32) z)) Q E s.
Proof.
  intros. eapply wp_compare_ints; [exact both_size_int | apply in_kind_size; auto | apply in_range; cbn; lia | eauto | auto].
Qed.
Lemma wp_htruth_bool : forall b (Q : state -> bool -> Prop) E s, Q s b -> wp (htruth (RVal (VBool b))) Q E s.
Proof. intros. unfold htruth, read. apply wp_chain_ret. rewrite truthy_bool. (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H]). Qed.
Lemma wp_read_value : forall v (Q : state -> value -> Prop) E s, Q s v -> wp (read (RVal v)) Q E s.
Proof. intros. (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H | (cbv [read]; apply wp_ret; exact H)]). Qed.
Lemma wp_read_field : forall M a g c fs f v (Q : state -> value -> Prop) E n,
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some v -> proper v = true ->
  Q (State M n) v -> wp (read (RLoc (member (at_cell a) f))) Q E (State M n).
Proof. intros. eapply wp_load; [cbn; erewrite fetch_field; eauto | auto | auto]. Qed.
Lemma wp_read_place : forall M q v (Q : state -> value -> Prop) E n,
  fetch M q = Some v -> proper v = true -> Q (State M n) v -> wp (read (RLoc q)) Q E (State M n).
Proof. intros. eapply wp_load; eauto. Qed.

Lemma size_succ : forall k, VSize (S k) = VInt (KU 64) (Z.of_nat k + 1).
Proof. intros. unfold VSize. f_equal. lia. Qed.
Lemma size_pred : forall k, VSize k = VInt (KU 64) (Z.of_nat (S k) - 1).
Proof. intros. unfold VSize. f_equal. lia. Qed.
(* ++ and -- of a size member. *)
Lemma wp_increment : forall refuse layout M a g c fs f k fs' (Q : state -> rv -> Prop) E n,
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some (VSize k) -> word (S k) ->
  field_set f (VSize (S k)) fs = Some fs' ->
  Q (State (update a (Cell g (VObj c fs')) M) n) (RLoc (member (at_cell a) f)) ->
  wp (compound refuse layout BAdd (member (at_cell a) f) (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof.
  intros refuse layout M a g c fs f k fs' Q E n L G W Hs H. unfold compound, read. apply wp_chain_ret.
  apply wp_chain. eapply wp_load; [cbn; erewrite fetch_field; eauto | reflexivity |].
  apply wp_chain. eapply wp_arith_ints.
  - eapply arith_exact; [exact both_size_int | apply in_kind_size; eapply word_le; eauto
      | apply in_range; cbn; lia | reflexivity | | discriminate].
    replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia. apply in_kind_size. exact W.
  - exact I.
  - apply wp_chain. eapply wp_store_int; [cbn; erewrite fetch_field; eauto | right; eexists; reflexivity | |].
    + apply convert_in_kind. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia. apply in_kind_size. exact W.
    + eapply wp_store; [eapply assign_field; [exact L|] |].
      * rewrite <- size_succ. exact Hs.
      * cbv beta. apply wp_ret. exact H.
Qed.
Lemma wp_decrement : forall refuse layout M a g c fs f k fs' (Q : state -> rv -> Prop) E n,
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some (VSize (S k)) -> word (S k) ->
  field_set f (VSize k) fs = Some fs' ->
  Q (State (update a (Cell g (VObj c fs')) M) n) (RLoc (member (at_cell a) f)) ->
  wp (compound refuse layout BSub (member (at_cell a) f) (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof.
  intros refuse layout M a g c fs f k fs' Q E n L G W Hs H. unfold compound, read. apply wp_chain_ret.
  apply wp_chain. eapply wp_load; [cbn; erewrite fetch_field; eauto | reflexivity |].
  apply wp_chain. eapply wp_arith_ints.
  - eapply arith_exact; [exact both_size_int | apply in_kind_size; exact W
      | apply in_range; cbn; lia | reflexivity | | discriminate].
    replace (Z.of_nat (S k) - 1)%Z with (Z.of_nat k) by lia. apply in_kind_size. eapply word_le; eauto.
  - exact I.
  - apply wp_chain. eapply wp_store_int; [cbn; erewrite fetch_field; eauto | right; eexists; reflexivity | |].
    + apply convert_in_kind. replace (Z.of_nat (S k) - 1)%Z with (Z.of_nat k) by lia.
      apply in_kind_size. eapply word_le; eauto.
    + eapply wp_store; [eapply assign_field; [exact L|] |].
      * rewrite <- size_pred. exact Hs.
      * cbv beta. apply wp_ret. exact H.
Qed.
Lemma wp_increment_at : forall refuse layout M q k M' (Q : state -> rv -> Prop) E n,
  fetch M q = Some (VSize k) -> word (S k) -> assign false M q (VSize (S k)) = Some M' ->
  Q (State M' n) (RLoc q) -> wp (compound refuse layout BAdd q (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof.
  intros refuse layout M q k M' Q E n F W A H. unfold compound, read. apply wp_chain_ret.
  apply wp_chain. eapply wp_load; [cbn; exact F | reflexivity |].
  apply wp_chain. eapply wp_arith_ints.
  - eapply arith_exact; [exact both_size_int | apply in_kind_size; eapply word_le; eauto
      | apply in_range; cbn; lia | reflexivity | | discriminate].
    replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia. apply in_kind_size. exact W.
  - exact I.
  - apply wp_chain. eapply wp_store_int; [cbn; exact F | right; eexists; reflexivity | |].
    + apply convert_in_kind. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia. apply in_kind_size. exact W.
    + eapply wp_store; [rewrite <- size_succ; exact A |]. cbv beta. apply wp_ret. exact H.
Qed.
Lemma wp_decrement_at : forall refuse layout M q k M' (Q : state -> rv -> Prop) E n,
  fetch M q = Some (VSize (S k)) -> word (S k) -> assign false M q (VSize k) = Some M' ->
  Q (State M' n) (RLoc q) -> wp (compound refuse layout BSub q (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof.
  intros refuse layout M q k M' Q E n F W A H. unfold compound, read. apply wp_chain_ret.
  apply wp_chain. eapply wp_load; [cbn; exact F | reflexivity |].
  apply wp_chain. eapply wp_arith_ints.
  - eapply arith_exact; [exact both_size_int | apply in_kind_size; exact W
      | apply in_range; cbn; lia | reflexivity | | discriminate].
    replace (Z.of_nat (S k) - 1)%Z with (Z.of_nat k) by lia. apply in_kind_size. eapply word_le; eauto.
  - exact I.
  - apply wp_chain. eapply wp_store_int; [cbn; exact F | right; eexists; reflexivity | |].
    + apply convert_in_kind. replace (Z.of_nat (S k) - 1)%Z with (Z.of_nat k) by lia.
      apply in_kind_size. eapply word_le; eauto.
    + eapply wp_store; [rewrite <- size_pred; exact A |]. cbv beta. apply wp_ret. exact H.
Qed.
Lemma index_size : forall k, index_value (VSize k) = Some k.
Proof. intros. unfold index_value, VSize. rewrite (proj2 (Z.leb_le 0 (Z.of_nat k))) by lia. rewrite Nat2Z.id. reflexivity. Qed.
Lemma update_update : forall a c d M, update a c (update a d M) = update a c M.
Proof.
  intros a c d M. induction M as [|[b e] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a b); cbn; [rewrite (proj2 (Nat.eqb_eq a b)) by assumption; reflexivity|].
  rewrite (proj2 (Nat.eqb_neq a b)) by assumption. f_equal. exact IH.
Qed.
Lemma update_swap : forall a b c d M, a <> b -> update a c (update b d M) = update b d (update a c M).
Proof.
  intros a b c d M N. induction M as [|[x e] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec b x) as [<-|Bx]; destruct (Nat.eqb_spec a b) as [|Ab]; try contradiction; cbn.
  - rewrite (proj2 (Nat.eqb_neq a b)) by assumption. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a x); cbn.
    + rewrite (proj2 (Nat.eqb_neq b x)) by assumption. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq b x)) by assumption. f_equal. exact IH.
Qed.
Lemma update_cons_eq : forall a c d M, update a c ((a, d) :: M) = (a, c) :: M.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma update_app_new : forall a c d M, lookup a M = None -> update a c (M ++ [(a, d)]) = M ++ [(a, c)].
Proof.
  intros a c d M. induction M as [|[b e] M IH]; intros H; cbn in *; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb a b); [discriminate|]. f_equal. exact (IH H).
Qed.
Lemma remove_cell_app_new : forall a c M, lookup a M = None -> remove_cell a (M ++ [(a, c)]) = Some M.
Proof.
  intros a c M. induction M as [|[b e] M IH]; intros H; cbn in *; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb a b); [discriminate|]. rewrite (IH H). reflexivity.
Qed.
Lemma lookup_update_none : forall a b c M, lookup b M = None -> lookup b (update a c M) = None.
Proof.
  intros a b c M. induction M as [|[x e] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a x); cbn; destruct (Nat.eqb b x); try discriminate; auto.
Qed.
(* Storing a pointer or a size where one is. *)
Lemma wp_store_pointer : forall layout M q o v (Q : state -> unit -> Prop) E n M',
  fetch M q = Some (VPtr o) -> assign false M q (VPtr v) = Some M' -> Q (State M' n) tt ->
  wp (store_converted layout q (VPtr v)) Q E (State M n).
Proof.
  intros. unfold store_converted. apply wp_chain. eapply wp_peek; [exact H|].
  apply wp_chain_ret. eapply wp_store; eauto.
Qed.
Lemma wp_store_size : forall layout M q k l z (Q : state -> unit -> Prop) E n M',
  fetch M q = Some (VSize k) -> in_kind (KU 64) z = true ->
  assign false M q (VInt (KU 64) z) = Some M' -> Q (State M' n) tt ->
  wp (store_converted layout q (VInt l z)) Q E (State M n).
Proof.
  intros. eapply wp_store_int; [exact H | right; eexists; reflexivity | apply convert_in_kind; exact H0 |].
  eapply wp_store; eauto.
Qed.

(* Locals, storage and the objects in it. *)
Lemma wp_local_plain : forall A v (k : place -> exec A) Q E M n,
  (forall o, v <> VUniq o) ->
  wp (k (at_cell n)) (popping n Q) (popping n E) (State ((n, Cell 0 v) :: M) (S n)) ->
  wp (local v k) Q E (State M n).
Proof.
  intros A v k Q E M n U H. unfold local.
  destruct v; try (exfalso; eapply U; reflexivity); apply wp_cell; exact H.
Qed.
(* What the allocator granted is held: k slots are within the library's limit. *)
Lemma wp_storage : forall refuse width t k (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) M n,
  (held refuse (Slots t width (Z.of_nat k)) ->
   Q (State (M ++ [(S n, Cell 0 (VVec t (List.repeat vacant k)))]) (S (S n))) (VPtr (Some (slot (S n) 0)))) ->
  (forall e, only_allocation e -> E (State M (S n)) e) ->
  wp (storage refuse width t (VSize k)) Q E (State M n).
Proof.
  intros refuse width t k Q E M n HQ HE. unfold storage, VSize.
  apply wp_chain. apply wp_acquire_held; [|exact HE]. intros H. cbv beta. apply wp_chain. apply wp_new_cell. cbn [memory next].
  rewrite Nat2Z.id. apply wp_ret. exact (HQ (Forall_inv H)).
Qed.
Lemma forallb_vacant : forall k, forallb is_vacant (List.repeat vacant k) = true.
Proof. induction k as [|k IH]; cbn; auto. Qed.
Lemma wp_deallocate : forall M b g t k M' (Q : state -> unit -> Prop) E n,
  lookup b M = Some (Cell g (VVec t (List.repeat vacant k))) -> remove_cell b M = Some M' -> Q (State M' n) tt ->
  wp (deallocate (VPtr (Some (slot b 0))) (VSize k)) Q E (State M n).
Proof.
  intros M b g t k M' Q E n L R H. unfold deallocate, slot, VSize. apply wp_chain.
  eapply wp_peek; [cbn [memory]; eapply fetch_cell; eauto |].
  cbv beta iota. rewrite repeat_length, Z.eqb_refl, forallb_vacant. cbn [andb]. eapply wp_free_cell; eauto.
Qed.
(* New contents for a cell, its generation kept. *)
Fixpoint put (a : nat) (v : value) (M : heap) : heap :=
  match M with
  | [] => []
  | (b, c) :: M => if Nat.eqb a b then (b, Cell (generation c) v) :: M else (b, c) :: put a v M
  end.
Lemma lookup_put_same : forall a v M g w, lookup a M = Some (Cell g w) -> lookup a (put a v M) = Some (Cell g v).
Proof.
  intros a v M. induction M as [|[b c] M IH]; intros g w H; cbn in *; [discriminate|].
  destruct (Nat.eqb_spec a b) as [<-|N]; cbn; [rewrite Nat.eqb_refl; injection H as ->; reflexivity|].
  rewrite (proj2 (Nat.eqb_neq a b) N). eauto.
Qed.
Lemma lookup_put_other : forall a b v M, b <> a -> lookup b (put a v M) = lookup b M.
Proof.
  intros a b v M N. induction M as [|[x c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a x) as [<-|D]; cbn; [rewrite (proj2 (Nat.eqb_neq b a) N); reflexivity|].
  destruct (Nat.eqb b x); [reflexivity | exact IH].
Qed.
Lemma lookup_put_none : forall a b v M, lookup b M = None -> lookup b (put a v M) = None.
Proof.
  intros a b v M. induction M as [|[x c] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a x); cbn; destruct (Nat.eqb b x); try discriminate; auto.
Qed.
Lemma update_put : forall a g v w M, lookup a M = Some (Cell g w) -> update a (Cell g v) M = put a v M.
Proof.
  intros a g v w M. induction M as [|[b c] M IH]; intros H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); [injection H as ->; reflexivity | f_equal; eauto].
Qed.
Lemma put_put : forall a v w M, put a v (put a w M) = put a v M.
Proof.
  intros a v w M. induction M as [|[b c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a b); cbn; [rewrite (proj2 (Nat.eqb_eq a b)) by assumption; reflexivity|].
  rewrite (proj2 (Nat.eqb_neq a b)) by assumption. f_equal. exact IH.
Qed.
Lemma put_swap : forall a b v w M, a <> b -> put a v (put b w M) = put b w (put a v M).
Proof.
  intros a b v w M N. induction M as [|[x c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec b x) as [<-|Bx]; destruct (Nat.eqb_spec a b) as [|Ab]; try contradiction; cbn.
  - rewrite (proj2 (Nat.eqb_neq a b)) by assumption. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a x); cbn.
    + rewrite (proj2 (Nat.eqb_neq b x)) by assumption. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq b x)) by assumption. f_equal. exact IH.
Qed.
Lemma put_cons_ne : forall a b c v M, a <> b -> put a v ((b, c) :: M) = (b, c) :: put a v M.
Proof. intros. cbn. rewrite (proj2 (Nat.eqb_neq a b)) by assumption. reflexivity. Qed.
Lemma put_absent : forall a v M, lookup a M = None -> put a v M = M.
Proof.
  intros a v M. induction M as [|[b c] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a b); cbn; [discriminate | f_equal; auto].
Qed.
Lemma put_app_old : forall a v M L c, lookup a M = Some c -> put a v (M ++ L) = put a v M ++ L.
Proof.
  intros a v M L. induction M as [|[b e] M IH]; intros c H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); cbn; [reflexivity | f_equal; eauto].
Qed.
Lemma put_app_new : forall a v g w M, lookup a M = None -> put a v (M ++ [(a, Cell g w)]) = M ++ [(a, Cell g v)].
Proof.
  intros a v g w M. induction M as [|[b e] M IH]; intros H; cbn in *; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb a b); cbn; [discriminate | f_equal; auto].
Qed.
Lemma remove_cell_put : forall a b v M, a <> b -> remove_cell b (put a v M) = option_map (put a v) (remove_cell b M).
Proof.
  intros a b v M N. induction M as [|[x c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a x) as [<-|Ax]; cbn.
  - rewrite (proj2 (Nat.eqb_neq b a)) by auto. destruct (remove_cell b M); cbn; [|reflexivity].
    rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb b x); [reflexivity|]. rewrite IH. destruct (remove_cell b M); cbn; [|reflexivity].
    rewrite (proj2 (Nat.eqb_neq a x)) by assumption. reflexivity.
Qed.
Lemma assign_field_put : forall M a g c fs f w fs', lookup a M = Some (Cell g (VObj c fs)) ->
  field_set f w fs = Some fs' -> assign false M (member (at_cell a) f) w = Some (put a (VObj c fs') M).
Proof. intros. erewrite assign_field by eauto. erewrite update_put by eauto. reflexivity. Qed.
Lemma assign_slot_put : forall M b g t xs i x xs', lookup b M = Some (Cell g (VVec t xs)) ->
  list_set i x xs = Some xs' -> assign false M (slot b i) x = Some (put b (VVec t xs') M).
Proof. intros. erewrite assign_slot by eauto. erewrite update_put by eauto. reflexivity. Qed.
Lemma put_same : forall a g v M, lookup a M = Some (Cell g v) -> put a v M = M.
Proof.
  intros a g v M. induction M as [|[b c] M IH]; intros H; cbn in *; [reflexivity|].
  destruct (Nat.eqb a b); [injection H as ->; reflexivity | f_equal; auto].
Qed.
Lemma wp_increment_put : forall refuse layout M a g c fs f k fs' (Q : state -> rv -> Prop) E n,
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some (VSize k) -> word (S k) ->
  field_set f (VSize (S k)) fs = Some fs' ->
  Q (State (put a (VObj c fs') M) n) (RLoc (member (at_cell a) f)) ->
  wp (compound refuse layout BAdd (member (at_cell a) f) (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof. intros. eapply wp_increment; eauto. rewrite (update_put _ _ _ _ _ H). assumption. Qed.
Lemma wp_decrement_put : forall refuse layout M a g c fs f k fs' (Q : state -> rv -> Prop) E n,
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some (VSize (S k)) -> word (S k) ->
  field_set f (VSize k) fs = Some fs' ->
  Q (State (put a (VObj c fs') M) n) (RLoc (member (at_cell a) f)) ->
  wp (compound refuse layout BSub (member (at_cell a) f) (RVal (VInt (KI 32) 1))) Q E (State M n).
Proof. intros. eapply wp_decrement; eauto. rewrite (update_put _ _ _ _ _ H). assumption. Qed.
Lemma wp_destroy_slot : forall M b g t xs i x xs' (Q : state -> unit -> Prop) E n,
  lookup b M = Some (Cell g (VVec t xs)) -> nth_error xs i = Some x -> is_vacant x = false ->
  list_set i vacant xs = Some xs' -> Q (State (put b (VVec t xs') M) n) tt ->
  wp (destroy_at (VPtr (Some (slot b i)))) Q E (State M n).
Proof.
  intros M b g t xs i x xs' Q E n L X V S H. unfold destroy_at. apply wp_chain.
  eapply wp_pointed_slot; [eauto | apply nth_error_Some; congruence |].
  apply wp_chain. eapply wp_peek; [cbn [memory]; erewrite fetch_slot; eauto |]. cbv beta. rewrite V.
  eapply wp_store; [eapply assign_slot_put; eauto | exact H].
Qed.
Lemma wp_construct_slot : forall refuse layout M b g t ys i r (Q : state -> value -> Prop) E n,
  lookup b M = Some (Cell g (VVec t ys)) -> i < List.length ys ->
  wp (into refuse layout t r) (fun s x => exists g' zs zs', lookup b (memory s) = Some (Cell g' (VVec t zs)) /\
       nth_error zs i = Some vacant /\ list_set i x zs = Some zs' /\
       Q (State (put b (VVec t zs') (memory s)) (next s)) (VPtr (Some (slot b i)))) E (State M n) ->
  wp (construct_at layout refuse (VPtr (Some (slot b i))) r) Q E (State M n).
Proof.
  intros refuse layout M b g t ys i r Q E n L I H. unfold construct_at. apply wp_chain.
  eapply wp_pointed_slot; [eauto | exact I |]. apply wp_chain.
  eapply wp_peek; [cbn [memory slot root]; eapply fetch_cell; eauto |].
  cbv beta iota. apply wp_chain. eapply wp_mono; [exact H | | auto]. intros [M1 n1] x [g' [zs [zs' [L1 [Z1 [S1 Q1]]]]]].
  apply wp_chain. eapply wp_peek; [cbn [memory]; erewrite fetch_slot; eauto |]. cbn [is_vacant vacant].
  apply wp_chain. eapply wp_store; [eapply assign_slot_put; eauto |]. apply wp_ret. exact Q1.
Qed.

(* A cell taken out of the store. *)
Fixpoint drop (a : nat) (M : heap) : heap :=
  match M with
  | [] => []
  | (b, c) :: M => if Nat.eqb a b then M else (b, c) :: drop a M
  end.
Lemma remove_cell_drop : forall a M c, lookup a M = Some c -> remove_cell a M = Some (drop a M).
Proof.
  intros a M. induction M as [|[b e] M IH]; intros c H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); [reflexivity|]. rewrite (IH c H). reflexivity.
Qed.
Lemma lookup_drop_other : forall a b M, b <> a -> lookup b (drop a M) = lookup b M.
Proof.
  intros a b M N. induction M as [|[x c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a x) as [<-|D]; cbn; [rewrite (proj2 (Nat.eqb_neq b a) N); reflexivity|].
  destruct (Nat.eqb b x); [reflexivity | exact IH].
Qed.
Lemma drop_put : forall a b v M, a <> b -> drop b (put a v M) = put a v (drop b M).
Proof.
  intros a b v M N. induction M as [|[x c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a x) as [<-|Ax]; cbn.
  - rewrite (proj2 (Nat.eqb_neq b a)) by auto. cbn. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb b x); [reflexivity|]. cbn. rewrite (proj2 (Nat.eqb_neq a x)) by assumption. f_equal. exact IH.
Qed.
Lemma drop_cons_ne : forall a b c M, a <> b -> drop a ((b, c) :: M) = (b, c) :: drop a M.
Proof. intros. cbn. rewrite (proj2 (Nat.eqb_neq a b)) by assumption. reflexivity. Qed.
Lemma drop_app_new : forall a c M, lookup a M = None -> drop a (M ++ [(a, c)]) = M.
Proof.
  intros a c M. induction M as [|[b e] M IH]; intros H; cbn in *; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb a b); [discriminate | f_equal; auto].
Qed.
Lemma drop_app_old : forall a M L c, lookup a M = Some c -> drop a (M ++ L) = drop a M ++ L.
Proof.
  intros a M L. induction M as [|[b e] M IH]; intros c H; cbn in *; [discriminate|].
  destruct (Nat.eqb a b); cbn; [reflexivity | f_equal; eauto].
Qed.
Lemma wp_free_drop : forall a M c (Q : state -> unit -> Prop) E n,
  lookup a M = Some c -> Q (State (drop a M) n) tt -> wp (free_cell a) Q E (State M n).
Proof. intros. eapply wp_free_cell; [eapply remove_cell_drop; eauto | exact H0]. Qed.
Lemma wp_deallocate_drop : forall M b g t k (Q : state -> unit -> Prop) E n,
  lookup b M = Some (Cell g (VVec t (List.repeat vacant k))) -> Q (State (drop b M) n) tt ->
  wp (deallocate (VPtr (Some (slot b 0))) (VSize k)) Q E (State M n).
Proof. intros. eapply wp_deallocate; [eauto | eapply remove_cell_drop; eauto | exact H0]. Qed.
Lemma wp_pointer_test : forall refuse o (Q : state -> value -> Prop) E s,
  Q s (VBool match o with Some _ => true | None => false end) -> wp (binary refuse BNe (VPtr o) (VPtr None)) Q E s.
Proof. intros refuse [p|] Q E s H; (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H | (cbv [read]; apply wp_ret; exact H)]). Qed.
Lemma settled_occupied : forall layout t x, settled layout t x -> is_vacant x = false.
Proof. intros layout t x [_ [[P _] _]]. destruct x; try reflexivity. cbn in P. discriminate. Qed.
Lemma drop_put_same : forall a v M, drop a (put a v M) = drop a M.
Proof.
  intros a v M. induction M as [|[b c] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec a b) as [<-|N]; cbn; [rewrite Nat.eqb_refl; reflexivity|].
  rewrite (proj2 (Nat.eqb_neq a b) N). f_equal. exact IH.
Qed.

(* Objects below the locals of later calls and above storage allocated later. *)
Lemma lookup_frame : forall a N M L c, lookup a N = None -> lookup a M = Some c -> lookup a (N ++ M ++ L) = Some c.
Proof. intros. rewrite lookup_app_new by assumption. apply lookup_app_old. assumption. Qed.
Lemma update_frame : forall a c N M L d, lookup a N = None -> lookup a M = Some d ->
  update a c (N ++ M ++ L) = N ++ update a c M ++ L.
Proof.
  intros a c N M L d HN HM. induction N as [|[b e] N IH]; cbn in *.
  - eapply update_app_old; eauto.
  - destruct (Nat.eqb a b); [discriminate|]. f_equal. exact (IH HN).
Qed.
Lemma fetch_frame : forall N M L q x, fetch M q = Some x -> lookup (root q) N = None -> fetch (N ++ M ++ L) q = Some x.
Proof.
  unfold fetch. intros N M L q x F HN. destruct (lookup (root q) M) eqn:E; [|discriminate].
  rewrite (lookup_frame _ _ _ _ _ HN E). exact F.
Qed.
Lemma assign_frame : forall N M L q w M1, assign false M q w = Some M1 -> lookup (root q) N = None ->
  assign false (N ++ M ++ L) q w = Some (N ++ M1 ++ L).
Proof.
  unfold assign. intros N M L q w M1 A HN. destruct (lookup (root q) M) eqn:E; [|discriminate].
  rewrite (lookup_frame _ _ _ _ _ HN E). destruct (current q c); [|discriminate].
  destruct (path_set (path q) w (contents c)); [|discriminate]. injection A as <-.
  erewrite update_frame by eauto. reflexivity.
Qed.
Lemma assign_other : forall M q w M1 c, assign false M q w = Some M1 -> c <> root q -> lookup c M1 = lookup c M.
Proof.
  unfold assign. intros M q w M1 c A N. destruct (lookup (root q) M); [|discriminate].
  destruct (current q c0); [|discriminate]. destruct (path_set (path q) w (contents c0)); [|discriminate].
  injection A as <-. apply lookup_update_other. exact N.
Qed.
Lemma below_assign : forall n M q w M1, below n M -> assign false M q w = Some M1 -> below n M1.
Proof.
  unfold assign. intros n M q w M1 B A. destruct (lookup (root q) M); [|discriminate].
  destruct (current q c); [|discriminate]. destruct (path_set (path q) w (contents c)); [|discriminate].
  injection A as <-. apply below_update. exact B.
Qed.

(* Copying or moving an element out of a place. *)
Definition taken (r : rv) (x : value) (M M1 : heap) : Prop :=
  match r with
  | RLoc q => fetch M q = Some x /\ copying x <> CopyMoved /\ M1 = M
  | RMove q => fetch M q = Some x /\ (if is_scalar x then M1 = M else assign false M q (moved_from x) = Some M1)
  | RVal _ => False
  end.
Definition throws (r : rv) (x : value) (e : exception_kind) : Prop :=
  match r with
  | RLoc _ => only_allocation e \/ copying x = CopyEmptyBox /\ e = InvalidBoxFailure
  | _ => only_allocation e
  end.
Definition source (r : rv) : nat := match r with RLoc q | RMove q => root q | RVal _ => O end.

Lemma taken_frame : forall r x M M1 N L, taken r x M M1 -> lookup (source r) N = None ->
  taken r x (N ++ M ++ L) (N ++ M1 ++ L).
Proof.
  intros [v|q|q] x M M1 N L T HN; cbn in *; [contradiction | |].
  - destruct T as [F [C ->]]. repeat split; auto. apply fetch_frame; auto.
  - destruct T as [F A]. split; [apply fetch_frame; auto|]. destruct (is_scalar x); [subst; reflexivity|].
    apply assign_frame; auto.
Qed.
Lemma taken_other : forall r x M M1 c, taken r x M M1 -> c <> source r -> lookup c M1 = lookup c M.
Proof.
  intros [v|q|q] x M M1 c T N; cbn in *; [contradiction | destruct T as [_ [_ ->]]; reflexivity |].
  destruct T as [_ A]. destruct (is_scalar x); [subst; reflexivity|]. eapply assign_other; eauto.
Qed.
Lemma taken_below : forall r x M M1 n, taken r x M M1 -> below n M -> below n M1.
Proof.
  intros [v|q|q] x M M1 n T B; cbn in *; [contradiction | destruct T as [_ [_ ->]]; exact B |].
  destruct T as [_ A]. destruct (is_scalar x); [subst; exact B|]. eapply below_assign; eauto.
Qed.
Lemma wp_into_taken : forall refuse layout t r x M M1 (Q : state -> value -> Prop) E n,
  taken r x M M1 -> settled layout t x ->
  (forall m, n <= m <= S n -> Q (State M1 m) x) -> (forall m e, n <= m <= S n -> throws r x e -> E (State M m) e) ->
  wp (into refuse layout t r) Q E (State M n).
Proof.
  intros refuse layout t [v|q|q] x M M1 Q E n T S HQ HE; cbn in T; [contradiction | |].
  - destruct T as [F [C ->]]. eapply wp_into_copy; [exact F | exact S |]. unfold copied.
    destruct (copying x) eqn:Cx; [| split; [apply HE; [lia | right; auto] | intros e A; apply HE; [lia | left; exact A]] | contradiction].
    destruct (owns_storage x); [split; [apply HQ; lia | intros e A; apply HE; [lia | left; exact A]] | apply HQ; lia].
  - destruct T as [F A]. eapply wp_into_move; [exact F | exact S |]. destruct (is_scalar x).
    + subst. apply HQ. lia.
    + exists M1. split; [exact A | apply HQ; lia].
Qed.

(* Initialization and assignment of scalars through the heap rules. *)
Lemma wp_hinto_value : forall layout refuse t v (Q : state -> value -> Prop) E s,
  wp (initialize refuse layout t v) Q E s -> wp (hinto layout refuse t (RVal v)) Q E s.
Proof. intros. unfold hinto, hobtain, obtain. apply wp_chain_ret. exact H. Qed.
Lemma wp_hinto_int : forall layout refuse M q z (Q : state -> value -> Prop) E n,
  fetch M q = Some (VInt (KU 64) z) -> in_kind (KU 64) z = true -> Q (State M n) (VInt (KU 64) z) ->
  wp (hinto layout refuse (RInt (KU 64)) (RLoc q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain, obtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |].
  apply wp_copy_any. unfold copied. cbn. unfold initialize. cbn. rewrite convert_in_kind by exact H0. (first [exact H1 | apply wp_ret; exact H1 | apply wp_raise; exact H1 | (cbv [read]; apply wp_ret; exact H1)]).
Qed.
Lemma wp_hinto_pointer : forall layout refuse M q o (Q : state -> value -> Prop) E n,
  fetch M q = Some (VPtr o) -> Q (State M n) (VPtr o) -> wp (hinto layout refuse RPtr (RLoc q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain, obtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |].
  apply wp_copy_any. unfold copied. cbn. (first [exact H0 | apply wp_ret; exact H0 | apply wp_raise; exact H0 | (cbv [read]; apply wp_ret; exact H0)]).
Qed.
Lemma wp_hassign_pointer : forall layout refuse M p q v o M' (Q : state -> rv -> Prop) E n,
  fetch M q = Some (VPtr v) -> fetch M p = Some (VPtr o) -> assign false M p (VPtr v) = Some M' ->
  Q (State M' n) (RLoc p) -> wp (hassign layout refuse p (RLoc q)) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |].
  apply wp_copy_any. unfold copied. cbn. apply wp_chain. eapply wp_peek; [exact H0 |]. cbv beta iota.
  apply wp_chain. eapply wp_store_pointer; [exact H0 | exact H1 |]. apply wp_ret. exact H2.
Qed.
Lemma wp_hassign_size : forall layout refuse M p q k k0 M' (Q : state -> rv -> Prop) E n,
  fetch M q = Some (VSize k) -> fetch M p = Some (VSize k0) -> word k -> assign false M p (VSize k) = Some M' ->
  Q (State M' n) (RLoc p) -> wp (hassign layout refuse p (RLoc q)) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |].
  apply wp_copy_any. unfold copied. cbn. apply wp_chain. eapply wp_peek; [exact H0 |]. cbv beta iota.
  apply wp_chain. eapply wp_store_size; [exact H0 | apply in_kind_size; exact H1 | exact H2 |]. apply wp_ret. exact H3.
Qed.
Lemma assign_cell_here : forall a g v w M, assign false ((a, Cell g v) :: M) (at_cell a) w = Some ((a, Cell g w) :: M).
Proof. intros. unfold at_cell. rewrite assign_here with (v' := w) by reflexivity. reflexivity. Qed.
