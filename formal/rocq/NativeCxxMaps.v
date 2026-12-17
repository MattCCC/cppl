(* std::map as NativeCxxMachine keeps it, rows in the order of a comparison of
   the program: the changes of its rows, and where a search for a key ends, for
   any order the comparison computes. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames.
Import ListNotations.
Local Open Scope exec_scope.

(* An element put in, replaced and taken out. *)
Definition replace_at {A} (j : nat) (a : A) (l : list A) : list A := firstn j l ++ a :: skipn (S j) l.
Lemma list_set_replace : forall A j (a : A) l, j < length l -> list_set j a l = Some (replace_at j a l).
Proof. induction j; intros a [|x l] H; cbn [length] in *; try lia; [reflexivity|]. cbn [list_set]. rewrite IHj by lia. reflexivity. Qed.
Lemma nth_insert_at : forall A j (a : A) l, j <= length l -> nth_error (insert_at j a l) j = Some a.
Proof. intros. unfold insert_at. rewrite nth_error_app2; rewrite length_firstn; [|lia]. replace (j - Nat.min j (length l)) with 0 by lia. reflexivity. Qed.
Lemma nth_replace_at : forall A j (a : A) l, j < length l -> nth_error (replace_at j a l) j = Some a.
Proof. intros. unfold replace_at. rewrite nth_error_app2; rewrite length_firstn; [|lia]. replace (j - Nat.min j (length l)) with 0 by lia. reflexivity. Qed.
Lemma map_insert_at : forall A B (f : A -> B) j a l, map f (insert_at j a l) = insert_at j (f a) (map f l).
Proof. intros. unfold insert_at. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma map_replace_at : forall A B (f : A -> B) j a l, map f (replace_at j a l) = replace_at j (f a) (map f l).
Proof. intros. unfold replace_at. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma map_remove_at : forall A B (f : A -> B) j l, map f (remove_at j l) = remove_at j (map f l).
Proof. intros. unfold remove_at. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma length_insert_at : forall A j (a : A) l, j <= length l -> length (insert_at j a l) = S (length l).
Proof. intros. unfold insert_at. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.
Lemma length_replace_at : forall A j (a : A) l, j < length l -> length (replace_at j a l) = length l.
Proof. intros. unfold replace_at. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.
Lemma length_remove_at : forall A j (l : list A), j < length l -> S (length (remove_at j l)) = length l.
Proof. intros. unfold remove_at. rewrite length_app, length_firstn, length_skipn. lia. Qed.
Lemma replace_insert_at : forall A j (a b : A) l, j <= length l -> replace_at j b (insert_at j a l) = insert_at j b l.
Proof.
  induction j as [|j IH]; intros a b l H; [reflexivity|]. destruct l as [|x l]; cbn [length] in H; [lia|].
  unfold replace_at, insert_at in *. cbn [firstn app skipn] in *. f_equal. apply IH. lia.
Qed.
Lemma remove_replace_at : forall A j (a : A) l, j < length l -> remove_at j (replace_at j a l) = remove_at j l.
Proof.
  induction j as [|j IH]; intros a [|x l] H; cbn [length] in H; try lia; [reflexivity|].
  unfold replace_at, remove_at in *. cbn [firstn app skipn] in *. f_equal. apply IH. lia.
Qed.
Lemma in_insert_at : forall A j (a x : A) l, In x (insert_at j a l) <-> x = a \/ In x l.
Proof.
  intros A j a x l. unfold insert_at. rewrite in_app_iff. cbn [In]. split.
  - intros [H|[H|H]]; [right; rewrite <- (firstn_skipn j l); apply in_or_app; left; exact H | left; symmetry; exact H
                      | right; rewrite <- (firstn_skipn j l); apply in_or_app; right; exact H].
  - intros [->|H]; [right; left; reflexivity|]. rewrite <- (firstn_skipn j l) in H. apply in_app_or in H as [H|H]; [left | right; right]; exact H.
Qed.
Lemma in_remove_at : forall A j (x : A) l, In x (remove_at j l) -> In x l.
Proof.
  intros A j x l H. unfold remove_at in H. apply in_app_or in H as [H|H];
    [rewrite <- (firstn_skipn j l) | rewrite <- (firstn_skipn (S j) l)]; apply in_or_app; [left | right]; exact H.
Qed.
Lemma in_replace_at : forall A j (a x : A) l, In x (replace_at j a l) -> x = a \/ In x l.
Proof.
  intros A j a x l H. unfold replace_at in H. apply in_app_or in H as [H|[H|H]];
    [right; rewrite <- (firstn_skipn j l) | left; symmetry; exact H | right; rewrite <- (firstn_skipn (S j) l)]; apply in_or_app;
    [left | right]; exact H.
Qed.

Lemma firstn_snoc : forall A (l : list A) i x, nth_error l i = Some x -> firstn (S i) l = firstn i l ++ [x].
Proof.
  induction l as [|a l IH]; intros [|i] x H; cbn [nth_error firstn app] in *; try discriminate; [congruence|].
  f_equal. apply IH, H.
Qed.

Section Search.
Variables (K : Type) (enc : K -> value) (fits : K -> Prop) (lt : K -> K -> bool).

Definition compares_by (less : precedes) : Prop := forall a b M n, below n M -> fits a -> fits b ->
  pure (less (enc a) (enc b)) M n (fun x => x = lt a b) only_allocation.

(* The number of rows before the key, and whether the row there has it. *)
Fixpoint seat (k : K) (ks : list K) : nat * bool :=
  match ks with
  | [] => (0, false)
  | k' :: ks => if lt k' k then (S (fst (seat k ks)), snd (seat k ks)) else (0, negb (lt k k'))
  end.
Lemma seat_bound : forall k ks, fst (seat k ks) <= length ks.
Proof. intros k ks. induction ks as [|k' ks IH]; cbn [seat fst length]; [lia|]. destruct (lt k' k); cbn [fst]; lia. Qed.

Lemma wp_position : forall less rows ks k i (Q : state -> nat * bool -> Prop) E M n,
  compares_by less -> below n M -> map fst rows = map enc ks -> Forall fits ks -> fits k ->
  (forall n', n <= n' -> Q (State M n') (i + fst (seat k ks), snd (seat k ks))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (position less (enc k) rows i) Q E (State M n).
Proof.
  intros less rows. induction rows as [|[k0 v0] rows IH]; intros [|k1 ks] k i Q E M n C B Hm F Fk HQ HE;
    cbn [map fst] in Hm; try discriminate Hm.
  - cbn [position]. apply wp_ret. specialize (HQ n (le_n n)). cbn [seat fst snd] in HQ. rewrite Nat.add_0_r in HQ. exact HQ.
  - injection Hm as -> Hm. apply Forall_cons_iff in F as [F1 F].
    cbn [position seat] in *. apply wp_chain. eapply wp_pure; [exact (C k1 k M n B F1 Fk) | |].
    2: { intros n' e L X. apply HE; assumption. }
    intros n' x L ->. cbv beta. destruct (lt k1 k).
    + apply (IH ks k (S i) Q E M n'); [exact C | eapply below_later; eauto | exact Hm | exact F | exact Fk | |].
      * intros n'' L'. specialize (HQ n'' ltac:(lia)). cbn [fst snd] in HQ. rewrite Nat.add_succ_r in HQ. exact HQ.
      * intros n'' x' L' X. apply HE; [lia | exact X].
    + apply wp_chain. eapply wp_pure; [exact (C k k1 M n' (below_later _ _ _ B L) Fk F1) | |].
      2: { intros n'' e L' X. apply HE; [lia | exact X]. }
      intros n'' y L' ->. cbv beta. apply wp_ret. specialize (HQ n'' ltac:(lia)). cbn [fst snd] in HQ.
      rewrite Nat.add_0_r in HQ. exact HQ.
Qed.
End Search.
